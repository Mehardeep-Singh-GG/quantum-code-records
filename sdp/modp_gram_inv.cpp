// Exact Mersenne-prime F_P (P = 2^61 - 1) Gram builder + matrix inverse:
// Reads sparse weighted matrix (row_pos, col_r, val_mod_P) and row weights w_mod_P,
// forms G = A^T W A (mod P) of size m x m, and computes G^{-1} (mod P) via Gauss-Jordan.
// Compile:
//   /usr/bin/clang++ -std=c++20 -O3 -Wall -Wextra -Werror modp_gram_inv.cpp -o modp_gram_inv

#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>

static constexpr uint64_t MOD_P = (1ULL << 61) - 1ULL;

static inline uint64_t add_mod(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    if (s >= MOD_P) s -= MOD_P;
    return s;
}

static inline uint64_t sub_mod(uint64_t a, uint64_t b) {
    return (a >= b) ? (a - b) : (a + MOD_P - b);
}

static inline uint64_t mul_mod(uint64_t a, uint64_t b) {
    __uint128_t prod = static_cast<__uint128_t>(a) * static_cast<__uint128_t>(b);
    uint64_t lo = static_cast<uint64_t>(prod) & MOD_P;
    uint64_t hi = static_cast<uint64_t>(prod >> 61);
    uint64_t s = lo + hi;
    if (s >= MOD_P) s -= MOD_P;
    return s;
}

static uint64_t pow_mod(uint64_t base, uint64_t exp) {
    uint64_t res = 1;
    base %= MOD_P;
    while (exp > 0) {
        if (exp & 1ULL) res = mul_mod(res, base);
        base = mul_mod(base, base);
        exp >>= 1;
    }
    return res;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "Usage: " << argv[0] << " <in.bin> <out_inv.bin>\n";
        return 1;
    }
    std::FILE* fp = std::fopen(argv[1], "rb");
    if (!fp) {
        std::cerr << "Cannot open " << argv[1] << "\n";
        return 1;
    }
    uint32_t m = 0, num_rows = 0;
    if (std::fread(&m, sizeof(uint32_t), 1, fp) != 1 ||
        std::fread(&num_rows, sizeof(uint32_t), 1, fp) != 1) {
        std::fclose(fp);
        return 1;
    }

    std::vector<uint64_t> G(size_t(m) * size_t(m), 0);
    std::vector<uint32_t> col_buf;
    std::vector<uint64_t> val_buf;

    for (uint32_t r = 0; r < num_rows; ++r) {
        uint64_t w_mod = 0;
        uint32_t len = 0;
        if (std::fread(&w_mod, sizeof(uint64_t), 1, fp) != 1 ||
            std::fread(&len, sizeof(uint32_t), 1, fp) != 1) {
            std::fclose(fp);
            return 1;
        }
        col_buf.resize(len);
        val_buf.resize(len);
        if (len > 0) {
            if (std::fread(col_buf.data(), sizeof(uint32_t), len, fp) != len ||
                std::fread(val_buf.data(), sizeof(uint64_t), len, fp) != len) {
                std::fclose(fp);
                return 1;
            }
        }
        for (uint32_t a = 0; a < len; ++a) {
            uint32_t ca = col_buf[a];
            uint64_t wva = mul_mod(w_mod, val_buf[a]);
            G[size_t(ca) * m + ca] = add_mod(G[size_t(ca) * m + ca], mul_mod(wva, val_buf[a]));
            for (uint32_t b = a + 1; b < len; ++b) {
                uint32_t cb = col_buf[b];
                uint64_t p = mul_mod(wva, val_buf[b]);
                G[size_t(ca) * m + cb] = add_mod(G[size_t(ca) * m + cb], p);
                G[size_t(cb) * m + ca] = add_mod(G[size_t(cb) * m + ca], p);
            }
        }
    }
    std::fclose(fp);

    // Invert G mod P in place via Gauss-Jordan (using augmented [G | I])
    std::vector<uint64_t> invG(size_t(m) * size_t(m), 0);
    for (uint32_t i = 0; i < m; ++i) invG[size_t(i) * m + i] = 1;

    for (uint32_t col = 0; col < m; ++col) {
        uint32_t piv = col;
        while (piv < m && G[size_t(piv) * m + col] == 0) ++piv;
        if (piv == m) {
            std::cerr << "G is singular mod P at col " << col << "\n";
            return 2;
        }
        if (piv != col) {
            for (uint32_t j = 0; j < m; ++j) {
                std::swap(G[size_t(col) * m + j], G[size_t(piv) * m + j]);
                std::swap(invG[size_t(col) * m + j], invG[size_t(piv) * m + j]);
            }
        }
        uint64_t inv_p = pow_mod(G[size_t(col) * m + col], MOD_P - 2);
        for (uint32_t j = col; j < m; ++j) G[size_t(col) * m + j] = mul_mod(G[size_t(col) * m + j], inv_p);
        for (uint32_t j = 0; j < m; ++j) invG[size_t(col) * m + j] = mul_mod(invG[size_t(col) * m + j], inv_p);

        uint64_t* prow_G = &G[size_t(col) * m];
        uint64_t* prow_I = &invG[size_t(col) * m];
        for (uint32_t r = 0; r < m; ++r) {
            if (r == col) continue;
            uint64_t fac = G[size_t(r) * m + col];
            if (fac == 0) continue;
            G[size_t(r) * m + col] = 0;
            uint64_t* rrow_G = &G[size_t(r) * m];
            uint64_t* rrow_I = &invG[size_t(r) * m];
            for (uint32_t j = col + 1; j < m; ++j) {
                rrow_G[j] = sub_mod(rrow_G[j], mul_mod(fac, prow_G[j]));
            }
            for (uint32_t j = 0; j < m; ++j) {
                rrow_I[j] = sub_mod(rrow_I[j], mul_mod(fac, prow_I[j]));
            }
        }
    }

    std::FILE* fout = std::fopen(argv[2], "wb");
    if (!fout) return 1;
    std::fwrite(&m, sizeof(uint32_t), 1, fout);
    std::fwrite(invG.data(), sizeof(uint64_t), invG.size(), fout);
    std::fclose(fout);
    return 0;
}
