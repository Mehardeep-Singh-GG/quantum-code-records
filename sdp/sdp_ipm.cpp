// Self-Contained Block-Diagonal Primal-Dual Mehrotra Predictor-Corrector SDP Solver
// With Nesterov-Todd (NT) Scaling via Apple Accelerate BLAS/LAPACK
//
// Solves:
//   (P)  min_{x in R^m}  c^T x
//        s.t. X^{(l)} = sum_{r=1}^m x_r F^{(l)}_r - F^{(l)}_0 >= 0   (l = 0..L-1)
//
//   (D)  max_{Y^{(l)} >= 0}  sum_{l=0}^{L-1} <F^{(l)}_0, Y^{(l)}>
//        s.t. sum_{l=0}^{L-1} <F^{(l)}_r, Y^{(l)}> = c_r             (r = 1..m)
//
// Compile:
//   /usr/bin/clang++ -std=c++20 -O3 -pthread -DACCELERATE_NEW_LAPACK -framework Accelerate sdp_ipm.cpp -o sdp_ipm

#include <Accelerate/Accelerate.h>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

struct SparseEntry {
    int row;
    int col;
    double val;
};

struct BlockVarMatrix {
    int var_idx; // 1..m
    std::vector<SparseEntry> entries; // upper triangle: row <= col
};

struct DenseMat {
    int n = 0;
    std::vector<double> a; // column-major: a[i + j*n]

    DenseMat() = default;
    explicit DenseMat(int n_, double diag_val = 0.0) : n(n_), a(n_ * n_, 0.0) {
        if (diag_val != 0.0) {
            for (int i = 0; i < n; ++i) a[i + i * n] = diag_val;
        }
    }

    inline double& operator()(int i, int j) { return a[i + j * n]; }
    inline double operator()(int i, int j) const { return a[i + j * n]; }

    void zero() { std::fill(a.begin(), a.end(), 0.0); }
    void symmetrize() {
        for (int j = 0; j < n; ++j) {
            for (int i = j + 1; i < n; ++i) {
                double avg = 0.5 * (a[i + j * n] + a[j + i * n]);
                a[i + j * n] = avg;
                a[j + i * n] = avg;
            }
        }
    }
};

static double frob_inner(const DenseMat& A, const DenseMat& B) {
    double s = 0.0;
    int N = A.n * A.n;
    for (int k = 0; k < N; ++k) s += A.a[k] * B.a[k];
    return s;
}

static double frob_norm_sq(const DenseMat& A) {
    return frob_inner(A, A);
}

static double sparse_inner(const std::vector<SparseEntry>& entries, const DenseMat& Y) {
    double s = 0.0;
    int n = Y.n;
    for (const auto& e : entries) {
        if (e.row == e.col) {
            s += e.val * Y.a[e.row + e.col * n];
        } else {
            s += 2.0 * e.val * Y.a[e.row + e.col * n];
        }
    }
    return s;
}

static void add_scaled_sparse(DenseMat& dst, double alpha, const std::vector<SparseEntry>& entries) {
    int n = dst.n;
    for (const auto& e : entries) {
        if (e.row == e.col) {
            dst.a[e.row + e.row * n] += alpha * e.val;
        } else {
            double v = alpha * e.val;
            dst.a[e.row + e.col * n] += v;
            dst.a[e.col + e.row * n] += v;
        }
    }
}

// Compute B = C * F * C^T where F is symmetric sparse (upper triangle stored) and C is d x d dense.
static void compute_CFCt_sparse(const DenseMat& C, const std::vector<SparseEntry>& entries, DenseMat& B) {
    int d = C.n;
    B.zero();
    for (const auto& e : entries) {
        int p = e.row;
        int q = e.col;
        double v = e.val;
        const double* cp = &C.a[p * d];
        const double* cq = &C.a[q * d];
        if (p == q) {
            // B += v * cp * cp^T
            for (int j = 0; j < d; ++j) {
                double v_cpj = v * cp[j];
                double* bj = &B.a[j * d];
                for (int i = 0; i <= j; ++i) {
                    bj[i] += v_cpj * cp[i];
                }
            }
        } else {
            // B += v * (cp * cq^T + cq * cp^T)
            for (int j = 0; j < d; ++j) {
                double v_cqj = v * cq[j];
                double v_cpj = v * cp[j];
                double* bj = &B.a[j * d];
                for (int i = 0; i <= j; ++i) {
                    bj[i] += cp[i] * v_cqj + cq[i] * v_cpj;
                }
            }
        }
    }
    for (int j = 0; j < d; ++j) {
        for (int i = j + 1; i < d; ++i) {
            B.a[i + j * d] = B.a[j + i * d];
        }
    }
}

// Compute B = C * A * C^T where A, C are d x d dense.
static void compute_CACt_dense(const DenseMat& C, const DenseMat& A, DenseMat& B, DenseMat& tmp) {
    int d = C.n;
    if (d == 1) {
        B.a[0] = C.a[0] * A.a[0] * C.a[0];
        return;
    }
    // tmp = C * A
    cblas_dgemm(CblasColMajor, CblasNoTrans, CblasNoTrans,
                d, d, d, 1.0, C.a.data(), d, A.a.data(), d, 0.0, tmp.a.data(), d);
    // B = tmp * C^T
    cblas_dgemm(CblasColMajor, CblasNoTrans, CblasTrans,
                d, d, d, 1.0, tmp.a.data(), d, C.a.data(), d, 0.0, B.a.data(), d);
    B.symmetrize();
}

// Compute B = C^T * A * C where A, C are d x d dense.
static void compute_CtAC_dense(const DenseMat& C, const DenseMat& A, DenseMat& B, DenseMat& tmp) {
    int d = C.n;
    if (d == 1) {
        B.a[0] = C.a[0] * A.a[0] * C.a[0];
        return;
    }
    // tmp = C^T * A
    cblas_dgemm(CblasColMajor, CblasTrans, CblasNoTrans,
                d, d, d, 1.0, C.a.data(), d, A.a.data(), d, 0.0, tmp.a.data(), d);
    // B = tmp * C
    cblas_dgemm(CblasColMajor, CblasNoTrans, CblasNoTrans,
                d, d, d, 1.0, tmp.a.data(), d, C.a.data(), d, 0.0, B.a.data(), d);
    B.symmetrize();
}

// Symmetric eigendecomposition A = U * diag(w) * U^T using dsyevd_
static bool sym_eig(const DenseMat& A, DenseMat& U, std::vector<double>& w) {
    int d = A.n;
    U = A;
    w.resize(d);
    if (d == 1) {
        w[0] = A.a[0];
        U.a[0] = 1.0;
        return true;
    }
    char jobz = 'V';
    char uplo = 'U';
    __LAPACK_int n = d;
    __LAPACK_int lda = d;
    __LAPACK_int lwork = -1;
    __LAPACK_int liwork = -1;
    __LAPACK_int info = 0;
    double work_query = 0.0;
    __LAPACK_int iwork_query = 0;

    dsyevd_(&jobz, &uplo, &n, U.a.data(), &lda, w.data(),
            &work_query, &lwork, &iwork_query, &liwork, &info);
    if (info != 0) return false;
    lwork = static_cast<__LAPACK_int>(work_query) + 16;
    liwork = iwork_query + 16;
    std::vector<double> work(lwork);
    std::vector<__LAPACK_int> iwork(liwork);
    dsyevd_(&jobz, &uplo, &n, U.a.data(), &lda, w.data(),
            work.data(), &lwork, iwork.data(), &liwork, &info);
    return (info == 0);
}

// Minimum eigenvalue of symmetric matrix A
static double sym_min_eig(DenseMat A) {
    int d = A.n;
    if (d == 1) return A.a[0];
    char jobz = 'N';
    char uplo = 'U';
    __LAPACK_int n = d;
    __LAPACK_int lda = d;
    std::vector<double> w(d);
    __LAPACK_int lwork = std::max(1, 3 * d + 16);
    std::vector<double> work(lwork);
    __LAPACK_int info = 0;
    dsyev_(&jobz, &uplo, &n, A.a.data(), &lda, w.data(), work.data(), &lwork, &info);
    if (info != 0) return -1e30;
    return w[0];
}

// Lower Cholesky A = L * L^T; zeros upper triangle of L.
// Falls back to eigendecomposition square-root if A is nearly singular.
static bool cholesky_lower_or_sqrt(const DenseMat& A, DenseMat& L) {
    int d = A.n;
    if (d == 1) {
        if (A.a[0] <= 0.0) return false;
        L = DenseMat(1);
        L.a[0] = std::sqrt(A.a[0]);
        return true;
    }
    L = A;
    char uplo = 'L';
    __LAPACK_int n = d;
    __LAPACK_int lda = d;
    __LAPACK_int info = 0;
    dpotrf_(&uplo, &n, L.a.data(), &lda, &info);
    if (info == 0) {
        for (int j = 1; j < d; ++j) {
            for (int i = 0; i < j; ++i) {
                L.a[i + j * d] = 0.0;
            }
        }
        return true;
    }
    // Fallback via symmetric eigendecomposition
    DenseMat U;
    std::vector<double> w;
    if (!sym_eig(A, U, w)) return false;
    L = DenseMat(d, 0.0);
    for (int j = 0; j < d; ++j) {
        double s = std::sqrt(std::max(w[j], 1e-30));
        for (int i = 0; i < d; ++i) {
            L.a[i + j * d] = U.a[i + j * d] * s;
        }
    }
    return true;
}

// Solve symmetric positive definite linear system H * dx = rhs with mild Tikhonov regularization fallback.
struct SpdFactor {
    int m = 0;
    bool valid = false;
    std::vector<double> L_or_U;
};

static bool factor_spd_system(const std::vector<double>& H, int m, SpdFactor& fac) {
    fac.m = m;
    fac.valid = false;
    if (m == 0) {
        fac.valid = true;
        return true;
    }
    double diag_max = 1.0;
    for (int i = 0; i < m; ++i) diag_max = std::max(diag_max, std::abs(H[i + i * m]));

    const double regs[] = {0.0, 1e-14, 1e-12, 1e-10, 1e-8};
    for (double reg : regs) {
        fac.L_or_U = H;
        if (reg > 0.0) {
            double shift = reg * diag_max;
            for (int i = 0; i < m; ++i) fac.L_or_U[i + i * m] += shift;
        }
        char uplo = 'U';
        __LAPACK_int n = m;
        __LAPACK_int lda = m;
        __LAPACK_int info = 0;
        dpotrf_(&uplo, &n, fac.L_or_U.data(), &lda, &info);
        if (info == 0) {
            fac.valid = true;
            return true;
        }
    }
    return false;
}

static bool solve_with_spd_factor(const std::vector<double>& H, const SpdFactor& fac, const std::vector<double>& rhs, std::vector<double>& dx) {
    int m = fac.m;
    dx = rhs;
    if (m == 0) return true;
    if (!fac.valid) return false;
    char uplo = 'U';
    __LAPACK_int n = m;
    __LAPACK_int nrhs = 1;
    __LAPACK_int lda = m;
    __LAPACK_int ldb = m;
    __LAPACK_int info = 0;
    dpotrs_(&uplo, &n, &nrhs, const_cast<double*>(fac.L_or_U.data()), &lda, dx.data(), &ldb, &info);
    if (info != 0) return false;
    // One step of iterative refinement against unregularized H
    std::vector<double> res = rhs;
    cblas_dgemv(CblasColMajor, CblasNoTrans, m, m, -1.0, H.data(), m, dx.data(), 1, 1.0, res.data(), 1);
    dpotrs_(&uplo, &n, &nrhs, const_cast<double*>(fac.L_or_U.data()), &lda, res.data(), &ldb, &info);
    if (info == 0) {
        for (int i = 0; i < m; ++i) dx[i] += res[i];
    }
    return true;
}

static double max_step_to_boundary(const std::vector<double>& lam, const DenseMat& dX_tilde) {
    int d = dX_tilde.n;
    DenseMat S(d);
    for (int j = 0; j < d; ++j) {
        double inv_sj = 1.0 / std::sqrt(std::max(lam[j], 1e-300));
        for (int i = 0; i < d; ++i) {
            double inv_si = 1.0 / std::sqrt(std::max(lam[i], 1e-300));
            S.a[i + j * d] = dX_tilde.a[i + j * d] * inv_si * inv_sj;
        }
    }
    S.symmetrize();
    double min_e = sym_min_eig(S);
    if (min_e >= -1e-16) return 1e30;
    return -1.0 / min_e;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "Usage: " << argv[0] << " <input.sdpa> <output.json> [max_iter=120] [tol=1e-12]\n";
        return 1;
    }
    std::string in_path = argv[1];
    std::string out_path = argv[2];
    int max_iter = (argc >= 4) ? std::atoi(argv[3]) : 120;
    double tol = (argc >= 5) ? std::atof(argv[4]) : 1e-12;

    std::ios::sync_with_stdio(false);
    std::ifstream fin(in_path);
    fin.tie(nullptr);
    if (!fin) {
        std::cerr << "Error opening input file: " << in_path << "\n";
        return 1;
    }

    int m = 0, L = 0;
    fin >> m >> L;
    std::vector<double> c(m, 0.0);
    for (int i = 0; i < m; ++i) fin >> c[i];

    std::vector<int> block_dims(L, 0);
    int D_tot = 0;
    for (int l = 0; l < L; ++l) {
        fin >> block_dims[l];
        D_tot += block_dims[l];
    }

    long long nnz = 0;
    fin >> nnz;

    std::vector<std::vector<SparseEntry>> F0_sparse(L);
    // Per block, map active var_idx -> index in block_vars[l]
    std::vector<std::vector<BlockVarMatrix>> block_vars(L);
    std::vector<std::vector<int>> var_to_local(L, std::vector<int>(m + 1, -1));

    for (long long k = 0; k < nnz; ++k) {
        int mat_idx, blk_idx, r, col;
        double val;
        fin >> mat_idx >> blk_idx >> r >> col >> val;
        if (std::abs(val) == 0.0) continue;
        if (r > col) std::swap(r, col);
        if (mat_idx == 0) {
            F0_sparse[blk_idx].push_back({r, col, val});
        } else {
            int loc = var_to_local[blk_idx][mat_idx];
            if (loc < 0) {
                loc = static_cast<int>(block_vars[blk_idx].size());
                var_to_local[blk_idx][mat_idx] = loc;
                block_vars[blk_idx].push_back({mat_idx, {}});
            }
            block_vars[blk_idx][loc].entries.push_back({r, col, val});
        }
    }
    fin.close();
    std::vector<std::vector<int>>().swap(var_to_local);

    // Build dense F0 per block and compute scaling norms
    std::vector<DenseMat> F0(L);
    double norm_F0_sq = 0.0;
    for (int l = 0; l < L; ++l) {
        F0[l] = DenseMat(block_dims[l], 0.0);
        add_scaled_sparse(F0[l], 1.0, F0_sparse[l]);
        norm_F0_sq += frob_norm_sq(F0[l]);
    }
    double norm_F0 = std::sqrt(norm_F0_sq);
    double norm_c_sq = 0.0;
    for (double v : c) norm_c_sq += v * v;
    double norm_c = std::sqrt(norm_c_sq);

    // Initialize x = 0, X^{(l)} = init_scale_P * I, Y^{(l)} = init_scale_D * I
    double init_scale_P = std::clamp(norm_F0 / std::sqrt(std::max(1, D_tot)), 1.0, 100.0);
    double init_scale_D = std::clamp(std::max(1.0, norm_c) / std::max(1, D_tot), 1e-2, 10.0);
    std::vector<double> x(m, 0.0);
    std::vector<DenseMat> X(L), Y(L);
    for (int l = 0; l < L; ++l) {
        X[l] = DenseMat(block_dims[l], init_scale_P);
        Y[l] = DenseMat(block_dims[l], init_scale_D);
    }

    // Workspace per block (zero O(L * m * d^2) B_scaled memory bloat!)
    std::vector<DenseMat> RP(L), RP_tilde(L), C_nt(L), tmp_mat(L);
    std::vector<std::vector<double>> lam_nt(L);
    for (int l = 0; l < L; ++l) {
        int d = block_dims[l];
        RP[l] = DenseMat(d);
        RP_tilde[l] = DenseMat(d);
        C_nt[l] = DenseMat(d);
        tmp_mat[l] = DenseMat(d);
        lam_nt[l].resize(d);
    }

    std::vector<double> rD(m, 0.0);
    std::vector<double> H(size_t(m) * size_t(m), 0.0);
    std::vector<double> rhs(m, 0.0);
    std::vector<double> V_buf;
    std::vector<double> Gram_buf;
    SpdFactor H_fac;

    std::string status = "MAX_ITER";
    int iter = 0;
    double pobj = 0.0, dobj = 0.0, rel_gap = 1.0, rel_pinf = 1.0, rel_dinf = 1.0;

    for (iter = 0; iter < max_iter; ++iter) {
        // 1. Compute objectives and residuals
        // R_P^{(l)} = X^{(l)} + F0^{(l)} - sum_r x_r F_r^{(l)}
        pobj = 0.0;
        for (int r = 0; r < m; ++r) pobj += c[r] * x[r];
        dobj = 0.0;
        for (int l = 0; l < L; ++l) dobj += frob_inner(F0[l], Y[l]);

        double pinf_sq = 0.0;
        for (int l = 0; l < L; ++l) {
            RP[l] = X[l];
            int N = block_dims[l] * block_dims[l];
            for (int k = 0; k < N; ++k) RP[l].a[k] += F0[l].a[k];
            for (const auto& bv : block_vars[l]) {
                add_scaled_sparse(RP[l], -x[bv.var_idx - 1], bv.entries);
            }
            pinf_sq += frob_norm_sq(RP[l]);
        }
        rel_pinf = std::sqrt(pinf_sq) / (1.0 + norm_F0);

        // r_D[r] = c[r] - sum_l <F_r^{(l)}, Y^{(l)}>
        rD = c;
        for (int l = 0; l < L; ++l) {
            for (const auto& bv : block_vars[l]) {
                rD[bv.var_idx - 1] -= sparse_inner(bv.entries, Y[l]);
            }
        }
        double dinf_sq = 0.0;
        for (double v : rD) dinf_sq += v * v;
        rel_dinf = std::sqrt(dinf_sq) / (1.0 + norm_c);

        double mu_sum = 0.0;
        for (int l = 0; l < L; ++l) mu_sum += frob_inner(X[l], Y[l]);
        double mu = mu_sum / std::max(1, D_tot);
        rel_gap = std::abs(pobj - dobj) / (1.0 + std::abs(pobj) + std::abs(dobj));

        if (rel_pinf < tol && rel_dinf < tol && (rel_gap < tol || mu < tol * 1e-1)) {
            status = "OPTIMAL";
            break;
        }

        // 2. Compute NT scaling C_l = Lambda_l^{-1/2} U_l^T L_{Y,l}^T for each block
        //    and build Schur complement matrix H + Predictor RHS simultaneously
        std::fill(H.begin(), H.end(), 0.0);
        for (int r = 0; r < m; ++r) rhs[r] = -rD[r];
        bool nt_ok = true;
        const double sqrt2 = std::sqrt(2.0);
        for (int l = 0; l < L; ++l) {
            int d = block_dims[l];
            DenseMat LY(d);
            if (!cholesky_lower_or_sqrt(Y[l], LY)) {
                nt_ok = false;
                break;
            }
            // M = LY^T * X[l] * LY
            DenseMat M(d);
            compute_CtAC_dense(LY, X[l], M, tmp_mat[l]);
            DenseMat U(d);
            std::vector<double> eig_M;
            if (!sym_eig(M, U, eig_M)) {
                nt_ok = false;
                break;
            }
            for (int i = 0; i < d; ++i) {
                lam_nt[l][i] = std::sqrt(std::max(eig_M[i], 1e-30));
            }
            // C_nt[l] = Lambda^{-1/2} * U^T * LY^T
            if (d == 1) {
                C_nt[l].a[0] = (1.0 / std::sqrt(lam_nt[l][0])) * U.a[0] * LY.a[0];
            } else {
                // tmp = U^T * LY^T
                cblas_dgemm(CblasColMajor, CblasTrans, CblasTrans,
                            d, d, d, 1.0, U.a.data(), d, LY.a.data(), d, 0.0, C_nt[l].a.data(), d);
                for (int j = 0; j < d; ++j) {
                    for (int i = 0; i < d; ++i) {
                        C_nt[l].a[i + j * d] /= std::sqrt(lam_nt[l][i]);
                    }
                }
            }

            // RP_tilde[l] = C_nt[l] * RP[l] * C_nt[l]^T
            compute_CACt_dense(C_nt[l], RP[l], RP_tilde[l], tmp_mat[l]);

            int n_act = static_cast<int>(block_vars[l].size());
            if (n_act == 0) continue;

            // Predictor K_plus_RP = RP_tilde[l] - lam_nt[l] * I -> pull back Q_aff = C_nt^T * K_plus_RP * C_nt
            DenseMat K_plus_RP = RP_tilde[l];
            for (int i = 0; i < d; ++i) K_plus_RP.a[i + i * d] -= lam_nt[l][i];
            DenseMat Q_aff(d);
            compute_CtAC_dense(C_nt[l], K_plus_RP, Q_aff, tmp_mat[l]);

            int svec_len = d * (d + 1) / 2;
            V_buf.resize(size_t(svec_len) * size_t(n_act));
            DenseMat B_loc(d);

            for (int idx = 0; idx < n_act; ++idx) {
                const auto& bv = block_vars[l][idx];
                rhs[bv.var_idx - 1] += sparse_inner(bv.entries, Q_aff);
                compute_CFCt_sparse(C_nt[l], bv.entries, B_loc);
                double* col_ptr = &V_buf[size_t(idx) * size_t(svec_len)];
                int pos = 0;
                for (int j = 0; j < d; ++j) {
                    for (int i = 0; i < j; ++i) {
                        col_ptr[pos++] = sqrt2 * B_loc.a[i + j * d];
                    }
                    col_ptr[pos++] = B_loc.a[j + j * d];
                }
            }

            // Gram = V^T * V (n_act x n_act) via dsyrk
            Gram_buf.assign(size_t(n_act) * size_t(n_act), 0.0);
            cblas_dsyrk(CblasColMajor, CblasUpper, CblasTrans,
                        n_act, svec_len, 1.0, V_buf.data(), svec_len, 0.0, Gram_buf.data(), n_act);

            for (int b = 0; b < n_act; ++b) {
                size_t vb = size_t(block_vars[l][b].var_idx - 1);
                for (int a_idx = 0; a_idx <= b; ++a_idx) {
                    size_t va = size_t(block_vars[l][a_idx].var_idx - 1);
                    double g = Gram_buf[size_t(a_idx) + size_t(b) * size_t(n_act)];
                    if (va == vb) {
                        H[va + va * size_t(m)] += g;
                    } else {
                        H[va + vb * size_t(m)] += g;
                        H[vb + va * size_t(m)] += g;
                    }
                }
            }
        }
        if (!nt_ok) {
            status = "NUMERICAL_STOP";
            break;
        }

        // 3. Factor H ONCE per iteration, then solve Affine-Scaling Predictor Step
        if (!factor_spd_system(H, m, H_fac)) {
            status = "SCHUR_FAIL";
            break;
        }
        std::vector<double> dx_aff(m, 0.0);
        if (!solve_with_spd_factor(H, H_fac, rhs, dx_aff)) {
            status = "SCHUR_FAIL";
            break;
        }

        std::vector<DenseMat> dX_tilde_aff(L), dY_tilde_aff(L);
        double alpha_P_aff_max = 1.0, alpha_D_aff_max = 1.0;
        for (int l = 0; l < L; ++l) {
            int d = block_dims[l];
            int N = d * d;
            DenseMat dX_aff_raw(d, 0.0);
            for (int k = 0; k < N; ++k) dX_aff_raw.a[k] = -RP[l].a[k];
            for (const auto& bv : block_vars[l]) {
                add_scaled_sparse(dX_aff_raw, dx_aff[bv.var_idx - 1], bv.entries);
            }
            dX_aff_raw.symmetrize();

            dX_tilde_aff[l] = DenseMat(d, 0.0);
            compute_CACt_dense(C_nt[l], dX_aff_raw, dX_tilde_aff[l], tmp_mat[l]);

            dY_tilde_aff[l] = DenseMat(d, 0.0);
            for (int k = 0; k < N; ++k) dY_tilde_aff[l].a[k] = -dX_tilde_aff[l].a[k];
            for (int i = 0; i < d; ++i) dY_tilde_aff[l].a[i + i * d] -= lam_nt[l][i];

            alpha_P_aff_max = std::min(alpha_P_aff_max, max_step_to_boundary(lam_nt[l], dX_tilde_aff[l]));
            alpha_D_aff_max = std::min(alpha_D_aff_max, max_step_to_boundary(lam_nt[l], dY_tilde_aff[l]));
        }

        double alpha_P_aff = std::min(1.0, 0.99 * alpha_P_aff_max);
        double alpha_D_aff = std::min(1.0, 0.99 * alpha_D_aff_max);

        // Compute mu_aff in NT-scaled space: <Lambda + aP * dX_tilde, Lambda + aD * dY_tilde> / D_tot
        double mu_aff_sum = 0.0;
        for (int l = 0; l < L; ++l) {
            int d = block_dims[l];
            for (int j = 0; j < d; ++j) {
                for (int i = 0; i < d; ++i) {
                    double x_ij = ((i == j) ? lam_nt[l][i] : 0.0) + alpha_P_aff * dX_tilde_aff[l].a[i + j * d];
                    double y_ij = ((i == j) ? lam_nt[l][i] : 0.0) + alpha_D_aff * dY_tilde_aff[l].a[i + j * d];
                    mu_aff_sum += x_ij * y_ij;
                }
            }
        }
        double mu_aff = mu_aff_sum / std::max(1, D_tot);
        double ratio = std::clamp(mu_aff / std::max(mu, 1e-300), 0.0, 1.0);
        double sigma = ratio * ratio * ratio;
        if (std::max(rel_pinf, rel_dinf) > 1e-4) {
            sigma = std::max(sigma, 0.1);
        }

        // 4. Mehrotra Corrector Step
        // R_C = sigma * mu * I - Lambda^2 - 0.5 * (dX_tilde_aff * dY_tilde_aff + dY_tilde_aff * dX_tilde_aff)
        // K_{ij} = 2 * (R_C)_{ij} / (lam_i + lam_j)
        std::vector<DenseMat> K_cor(L);
        for (int r = 0; r < m; ++r) rhs[r] = -rD[r];

        for (int l = 0; l < L; ++l) {
            int d = block_dims[l];
            DenseMat prod(d, 0.0);
            if (d == 1) {
                prod.a[0] = dX_tilde_aff[l].a[0] * dY_tilde_aff[l].a[0];
            } else {
                cblas_dgemm(CblasColMajor, CblasNoTrans, CblasNoTrans,
                            d, d, d, 1.0, dX_tilde_aff[l].a.data(), d, dY_tilde_aff[l].a.data(), d, 0.0, prod.a.data(), d);
                prod.symmetrize();
            }

            K_cor[l] = DenseMat(d, 0.0);
            for (int j = 0; j < d; ++j) {
                for (int i = 0; i < d; ++i) {
                    double rc_ij = -prod.a[i + j * d];
                    if (i == j) {
                        rc_ij += sigma * mu - lam_nt[l][i] * lam_nt[l][i];
                    }
                    K_cor[l].a[i + j * d] = (2.0 * rc_ij) / (lam_nt[l][i] + lam_nt[l][j]);
                }
            }

            DenseMat K_plus_RP(d);
            int N = d * d;
            for (int k = 0; k < N; ++k) K_plus_RP.a[k] = K_cor[l].a[k] + RP_tilde[l].a[k];
            DenseMat Q_cor(d);
            compute_CtAC_dense(C_nt[l], K_plus_RP, Q_cor, tmp_mat[l]);

            for (const auto& bv : block_vars[l]) {
                rhs[bv.var_idx - 1] += sparse_inner(bv.entries, Q_cor);
            }
        }

        std::vector<double> dx(m, 0.0);
        if (!solve_with_spd_factor(H, H_fac, rhs, dx)) {
            status = "SCHUR_FAIL";
            break;
        }

        std::vector<DenseMat> dX(L), dY(L);
        double alpha_P_max = 1.0, alpha_D_max = 1.0;
        for (int l = 0; l < L; ++l) {
            int d = block_dims[l];
            int N = d * d;

            // Unscaled dX[l] = sum_r dx_r F_r^{(l)} - RP[l]
            dX[l] = DenseMat(d, 0.0);
            for (int k = 0; k < N; ++k) dX[l].a[k] = -RP[l].a[k];
            for (const auto& bv : block_vars[l]) {
                add_scaled_sparse(dX[l], dx[bv.var_idx - 1], bv.entries);
            }
            dX[l].symmetrize();

            // Scaled dX_tilde and dY_tilde
            DenseMat dX_tilde(d);
            compute_CACt_dense(C_nt[l], dX[l], dX_tilde, tmp_mat[l]);
            DenseMat dY_tilde(d);
            for (int k = 0; k < N; ++k) dY_tilde.a[k] = K_cor[l].a[k] - dX_tilde.a[k];
            dY_tilde.symmetrize();

            // Unscaled dY[l] = C_nt[l]^T * dY_tilde * C_nt[l]
            dY[l] = DenseMat(d);
            compute_CtAC_dense(C_nt[l], dY_tilde, dY[l], tmp_mat[l]);

            alpha_P_max = std::min(alpha_P_max, max_step_to_boundary(lam_nt[l], dX_tilde));
            alpha_D_max = std::min(alpha_D_max, max_step_to_boundary(lam_nt[l], dY_tilde));
        }

        double step_gamma = (std::max(rel_pinf, rel_dinf) < 1e-6) ? 0.99 : 0.98;
        double alpha_P = std::min(1.0, step_gamma * alpha_P_max);
        double alpha_D = std::min(1.0, step_gamma * alpha_D_max);

        for (int r = 0; r < m; ++r) x[r] += alpha_P * dx[r];
        for (int l = 0; l < L; ++l) {
            int N = block_dims[l] * block_dims[l];
            for (int k = 0; k < N; ++k) {
                X[l].a[k] += alpha_P * dX[l].a[k];
                Y[l].a[k] += alpha_D * dY[l].a[k];
            }
            X[l].symmetrize();
            Y[l].symmetrize();
        }
    }

    // Write full-precision JSON output
    std::ofstream fout(out_path);
    fout << std::setprecision(17);
    fout << "{\n";
    fout << "  \"status\": \"" << status << "\",\n";
    fout << "  \"iterations\": " << iter << ",\n";
    fout << "  \"pobj\": " << pobj << ",\n";
    fout << "  \"dobj\": " << dobj << ",\n";
    fout << "  \"rel_gap\": " << rel_gap << ",\n";
    fout << "  \"rel_pinf\": " << rel_pinf << ",\n";
    fout << "  \"rel_dinf\": " << rel_dinf << ",\n";
    fout << "  \"x\": [";
    for (int i = 0; i < m; ++i) {
        if (i > 0) fout << ", ";
        fout << x[i];
    }
    fout << "],\n";

    auto write_blocks = [&](const char* name, const std::vector<DenseMat>& mats, bool trailing_comma) {
        fout << "  \"" << name << "\": [\n";
        for (int l = 0; l < L; ++l) {
            int d = mats[l].n;
            fout << "    [";
            for (int i = 0; i < d; ++i) {
                if (i > 0) fout << ", ";
                fout << "[";
                for (int j = 0; j < d; ++j) {
                    if (j > 0) fout << ", ";
                    fout << mats[l](i, j);
                }
                fout << "]";
            }
            fout << "]" << (l + 1 < L ? "," : "") << "\n";
        }
        fout << "  ]" << (trailing_comma ? "," : "") << "\n";
    };

    write_blocks("X", X, true);
    write_blocks("Y", Y, false);
    fout << "}\n";
    fout.close();

    return 0;
}
