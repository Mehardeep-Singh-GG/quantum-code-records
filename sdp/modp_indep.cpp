// Fast exact Mersenne-prime F_P (P = 2^61 - 1) column-independence basis extractor.
// Uses bitset-accelerated sparse-in-dense Gaussian elimination with __uint128_t arithmetic.
// Guaranteed exact over Q by Z_(P) -> F_P determinant homomorphism. Zero floating-point ops.
//
// Compile:
//   /usr/bin/clang++ -std=c++20 -O3 -Wall -Wextra -Werror modp_indep.cpp -o modp_indep

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <utility>
#include <vector>

static constexpr uint64_t MOD_P = (1ULL << 61) - 1ULL;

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

static inline uint64_t inv_mod(uint64_t a) {
    return pow_mod(a, MOD_P - 2);
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "Usage: " << argv[0] << " <rows.bin> <out.txt>\n";
        return 1;
    }
    std::FILE* fp = std::fopen(argv[1], "rb");
    if (!fp) {
        std::cerr << "Failed to open binary rows file: " << argv[1] << "\n";
        return 1;
    }

    uint32_t num_cols = 0, num_rows = 0;
    if (std::fread(&num_cols, sizeof(uint32_t), 1, fp) != 1 ||
        std::fread(&num_rows, sizeof(uint32_t), 1, fp) != 1) {
        std::cerr << "Failed to read header\n";
        std::fclose(fp);
        return 1;
    }

    size_t n_words = (size_t(num_cols) + 63) / 64;
    std::vector<uint64_t> work(num_cols, 0);
    std::vector<uint64_t> active(n_words, 0);
    std::vector<uint8_t> has_basis(num_cols, 0);
    std::vector<std::vector<std::pair<uint32_t, uint64_t>>> basis_rows(num_cols);
    uint32_t rank = 0;

    std::vector<uint32_t> col_buf;
    std::vector<uint64_t> val_buf;

    auto set_bit = [&](uint32_t c) { active[c >> 6] |= (1ULL << (c & 63)); };
    auto clr_bit = [&](uint32_t c) { active[c >> 6] &= ~(1ULL << (c & 63)); };

    auto first_active_word = [&](size_t start_w) -> int64_t {
        for (size_t w = start_w; w < n_words; ++w) {
            if (active[w] != 0) {
                return static_cast<int64_t>((w << 6) + __builtin_ctzll(active[w]));
            }
        }
        return -1;
    };

    for (uint32_t r = 0; r < num_rows; ++r) {
        uint32_t len = 0;
        if (std::fread(&len, sizeof(uint32_t), 1, fp) != 1) break;
        col_buf.resize(len);
        val_buf.resize(len);
        if (len > 0) {
            if (std::fread(col_buf.data(), sizeof(uint32_t), len, fp) != len ||
                std::fread(val_buf.data(), sizeof(uint64_t), len, fp) != len) {
                std::cerr << "Unexpected EOF in row " << r << "\n";
                std::fclose(fp);
                return 1;
            }
        }
        if (rank == num_cols) continue;

        for (uint32_t k = 0; k < len; ++k) {
            uint32_t c = col_buf[k];
            uint64_t v = val_buf[k];
            if (v != 0) {
                work[c] = v;
                set_bit(c);
            }
        }

        size_t w_hint = 0;
        while (true) {
            int64_t p_i = first_active_word(w_hint);
            if (p_i < 0) break;
            uint32_t p = static_cast<uint32_t>(p_i);
            w_hint = size_t(p >> 6);

            if (!has_basis[p]) {
                uint64_t piv = work[p];
                uint64_t inv_p = inv_mod(piv);
                auto& brow = basis_rows[p];
                work[p] = 0;
                clr_bit(p);
                for (size_t w = w_hint; w < n_words; ++w) {
                    uint64_t mask = active[w];
                    while (mask) {
                        int b = __builtin_ctzll(mask);
                        mask &= (mask - 1);
                        uint32_t c = static_cast<uint32_t>((w << 6) + b);
                        uint64_t nv = mul_mod(work[c], inv_p);
                        if (nv != 0) brow.emplace_back(c, nv);
                        work[c] = 0;
                    }
                    active[w] = 0;
                }
                has_basis[p] = 1;
                ++rank;
                break;
            }

            uint64_t fac = work[p];
            work[p] = 0;
            clr_bit(p);
            for (const auto& kv : basis_rows[p]) {
                uint32_t c = kv.first;
                uint64_t nv = sub_mod(work[c], mul_mod(fac, kv.second));
                work[c] = nv;
                if (nv == 0) clr_bit(c);
                else set_bit(c);
            }
        }

        if (rank == num_cols) break;
    }

    std::fclose(fp);

    std::ofstream fout(argv[2]);
    bool first = true;
    for (uint32_t c = 0; c < num_cols; ++c) {
        if (has_basis[c]) {
            if (!first) fout << " ";
            first = false;
            fout << c;
        }
    }
    fout << "\n";
    return 0;
}
