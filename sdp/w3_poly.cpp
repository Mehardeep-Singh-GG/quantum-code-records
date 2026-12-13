// C++20 256-bit Polynomial Multiplier & Var-Projector over Z[omega] (omega^2 + omega + 1 = 0)
// Used by terwilliger_builder.py::_poly_mul_qw & _add_w3_blocks_d4 via ctypes with Python fallback.
// Compile:
//   /usr/bin/clang++ -std=c++20 -O3 -shared -fPIC -mcpu=apple-m4 -Wall -Wextra -Werror w3_poly.cpp -o libw3poly.dylib

#include <cstdint>
#include <vector>

namespace {

struct I256 {
    uint64_t w[4];

    static inline I256 zero() { return I256{{0, 0, 0, 0}}; }
    inline bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    inline bool is_neg() const { return (w[3] >> 63) != 0; }

    static inline I256 from_parts(uint64_t w0, uint64_t w1, uint64_t w2, int64_t w3) {
        return I256{{w0, w1, w2, static_cast<uint64_t>(w3)}};
    }

    inline void to_parts(uint64_t& w0, uint64_t& w1, uint64_t& w2, int64_t& w3) const {
        w0 = w[0];
        w1 = w[1];
        w2 = w[2];
        w3 = static_cast<int64_t>(w[3]);
    }
};

static inline I256 i256_add(const I256& a, const I256& b) {
    I256 r;
    unsigned __int128 c = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 s = static_cast<unsigned __int128>(a.w[i]) + b.w[i] + c;
        r.w[i] = static_cast<uint64_t>(s);
        c = s >> 64;
    }
    return r;
}

static inline I256 i256_neg(const I256& a) {
    I256 r;
    unsigned __int128 c = 1;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 s = static_cast<unsigned __int128>(~a.w[i]) + c;
        r.w[i] = static_cast<uint64_t>(s);
        c = s >> 64;
    }
    return r;
}

static inline I256 i256_sub(const I256& a, const I256& b) {
    return i256_add(a, i256_neg(b));
}

static inline I256 i256_abs_sign(const I256& a, bool& neg) {
    neg = a.is_neg();
    return neg ? i256_neg(a) : a;
}

static inline I256 i256_mul(const I256& a, const I256& b) {
    if (a.is_zero() || b.is_zero()) return I256::zero();
    bool sa, sb;
    I256 ua = i256_abs_sign(a, sa);
    I256 ub = i256_abs_sign(b, sb);
    I256 r = I256::zero();
    for (int i = 0; i < 4; ++i) {
        if (ua.w[i] == 0) continue;
        unsigned __int128 carry = 0;
        for (int j = 0; i + j < 4; ++j) {
            unsigned __int128 p =
                static_cast<unsigned __int128>(ua.w[i]) * ub.w[j] + r.w[i + j] + carry;
            r.w[i + j] = static_cast<uint64_t>(p);
            carry = p >> 64;
        }
    }
    return (sa ^ sb) ? i256_neg(r) : r;
}

static inline int32_t i256_abs_bits(const I256& a) {
    bool neg;
    I256 ua = i256_abs_sign(a, neg);
    for (int i = 3; i >= 0; --i) {
        if (ua.w[i] != 0) {
            return i * 64 + (64 - __builtin_clzll(ua.w[i]));
        }
    }
    return 0;
}

struct Slot {
    uint64_t key;
    I256 r0;
    I256 r1;
    uint8_t used;
};

static inline uint64_t hash_u64(uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

static std::vector<Slot> g_ht;
static std::vector<uint64_t> g_out_k;
static std::vector<uint64_t> g_out_r0_w0, g_out_r0_w1, g_out_r0_w2;
static std::vector<int64_t> g_out_r0_w3;
static std::vector<uint64_t> g_out_r1_w0, g_out_r1_w1, g_out_r1_w2;
static std::vector<int64_t> g_out_r1_w3;
static int32_t g_last_max_bits = 0;

static std::vector<int32_t> g_vmap_slots;
static std::vector<uint64_t> g_vmap_keys;
static std::vector<int32_t> g_vmap_vids;
static size_t g_vmap_mask = 0;

static std::vector<I256> g_vacc_re;
static std::vector<I256> g_vacc_im;
static std::vector<int32_t> g_vacc_touched;
static std::vector<int32_t> g_pout_vid;
static std::vector<uint64_t> g_pout_re_w0, g_pout_re_w1, g_pout_re_w2;
static std::vector<int64_t> g_pout_re_w3;
static std::vector<uint64_t> g_pout_im_w0, g_pout_im_w1, g_pout_im_w2;
static std::vector<int64_t> g_pout_im_w3;

static void rehash_ht(size_t new_cap) {
    std::vector<Slot> next(new_cap, Slot{0, I256::zero(), I256::zero(), 0});
    size_t mask = new_cap - 1;
    for (const auto& s : g_ht) {
        if (!s.used) continue;
        size_t idx = hash_u64(s.key) & mask;
        while (next[idx].used) idx = (idx + 1) & mask;
        next[idx] = s;
    }
    g_ht.swap(next);
}

}  // namespace

extern "C" {

int32_t w3_poly_mul_qw_i256(
    int32_t nA,
    const uint64_t* kA,
    const uint64_t* a0w0, const uint64_t* a0w1, const uint64_t* a0w2, const int64_t* a0w3,
    const uint64_t* a1w0, const uint64_t* a1w1, const uint64_t* a1w2, const int64_t* a1w3,
    int32_t nB,
    const uint64_t* kB,
    const uint64_t* b0w0, const uint64_t* b0w1, const uint64_t* b0w2, const int64_t* b0w3,
    const uint64_t* b1w0, const uint64_t* b1w1, const uint64_t* b1w2, const int64_t* b1w3
) {
    if (nA <= 0 || nB <= 0) {
        g_last_max_bits = 0;
        return 0;
    }
    size_t cap = 4096;
    size_t want = static_cast<size_t>(nA + nB) * 8ULL;
    if (want < 1024) want = 1024;
    while (cap < want) cap <<= 1;
    g_ht.assign(cap, Slot{0, I256::zero(), I256::zero(), 0});
    size_t mask = cap - 1;
    size_t used_cnt = 0;

    for (int32_t i = 0; i < nA; ++i) {
        uint64_t ka = kA[i];
        I256 a0 = I256::from_parts(a0w0[i], a0w1[i], a0w2[i], a0w3[i]);
        I256 a1 = I256::from_parts(a1w0[i], a1w1[i], a1w2[i], a1w3[i]);
        if (a0.is_zero() && a1.is_zero()) continue;
        for (int32_t j = 0; j < nB; ++j) {
            I256 b0 = I256::from_parts(b0w0[j], b0w1[j], b0w2[j], b0w3[j]);
            I256 b1 = I256::from_parts(b1w0[j], b1w1[j], b1w2[j], b1w3[j]);
            I256 p0 = i256_sub(i256_mul(a0, b0), i256_mul(a1, b1));
            I256 p1 = i256_sub(i256_add(i256_mul(a0, b1), i256_mul(a1, b0)), i256_mul(a1, b1));
            if (p0.is_zero() && p1.is_zero()) continue;
            uint64_t key = ka + kB[j];
            if ((used_cnt + 1) * 2 >= cap) {
                rehash_ht(cap << 1);
                cap <<= 1;
                mask = cap - 1;
            }
            size_t idx = hash_u64(key) & mask;
            while (g_ht[idx].used) {
                if (g_ht[idx].key == key) {
                    g_ht[idx].r0 = i256_add(g_ht[idx].r0, p0);
                    g_ht[idx].r1 = i256_add(g_ht[idx].r1, p1);
                    goto next_j;
                }
                idx = (idx + 1) & mask;
            }
            g_ht[idx] = Slot{key, p0, p1, 1};
            ++used_cnt;
        next_j:;
        }
    }

    g_out_k.clear();
    g_out_r0_w0.clear(); g_out_r0_w1.clear(); g_out_r0_w2.clear(); g_out_r0_w3.clear();
    g_out_r1_w0.clear(); g_out_r1_w1.clear(); g_out_r1_w2.clear(); g_out_r1_w3.clear();
    int32_t max_bits = 0;
    for (const auto& s : g_ht) {
        if (!s.used || (s.r0.is_zero() && s.r1.is_zero())) continue;
        int32_t b0 = i256_abs_bits(s.r0);
        int32_t b1 = i256_abs_bits(s.r1);
        if (b0 > max_bits) max_bits = b0;
        if (b1 > max_bits) max_bits = b1;
        uint64_t x0, x1, x2;
        int64_t x3;
        s.r0.to_parts(x0, x1, x2, x3);
        g_out_k.push_back(s.key);
        g_out_r0_w0.push_back(x0); g_out_r0_w1.push_back(x1); g_out_r0_w2.push_back(x2); g_out_r0_w3.push_back(x3);
        s.r1.to_parts(x0, x1, x2, x3);
        g_out_r1_w0.push_back(x0); g_out_r1_w1.push_back(x1); g_out_r1_w2.push_back(x2); g_out_r1_w3.push_back(x3);
    }
    g_last_max_bits = max_bits;
    return static_cast<int32_t>(g_out_k.size());
}

int32_t w3_poly_last_max_bits() {
    return g_last_max_bits;
}

void w3_poly_copy_out_i256(
    uint64_t* kOut,
    uint64_t* r0w0, uint64_t* r0w1, uint64_t* r0w2, int64_t* r0w3,
    uint64_t* r1w0, uint64_t* r1w1, uint64_t* r1w2, int64_t* r1w3
) {
    size_t n = g_out_k.size();
    for (size_t i = 0; i < n; ++i) {
        kOut[i] = g_out_k[i];
        r0w0[i] = g_out_r0_w0[i]; r0w1[i] = g_out_r0_w1[i]; r0w2[i] = g_out_r0_w2[i]; r0w3[i] = g_out_r0_w3[i];
        r1w0[i] = g_out_r1_w0[i]; r1w1[i] = g_out_r1_w1[i]; r1w2[i] = g_out_r1_w2[i]; r1w3[i] = g_out_r1_w3[i];
    }
}

void w3_varmap_init(int32_t n_entries, const uint64_t* keys, const int32_t* vids, int32_t num_vars) {
    size_t cap = 1024;
    while (cap < static_cast<size_t>(n_entries) * 4ULL) cap <<= 1;
    g_vmap_slots.assign(cap, -1);
    g_vmap_mask = cap - 1;
    g_vmap_keys.assign(keys, keys + n_entries);
    g_vmap_vids.assign(vids, vids + n_entries);
    for (int32_t i = 0; i < n_entries; ++i) {
        size_t idx = hash_u64(keys[i]) & g_vmap_mask;
        while (g_vmap_slots[idx] != -1) idx = (idx + 1) & g_vmap_mask;
        g_vmap_slots[idx] = i;
    }
    g_vacc_re.assign(num_vars, I256::zero());
    g_vacc_im.assign(num_vars, I256::zero());
}

int32_t w3_poly_mul_project_d4_i256(
    int32_t nA,
    const uint64_t* kA,
    const uint64_t* a0w0, const uint64_t* a0w1, const uint64_t* a0w2, const int64_t* a0w3,
    const uint64_t* a1w0, const uint64_t* a1w1, const uint64_t* a1w2, const int64_t* a1w3,
    int32_t nB,
    const uint64_t* kB,
    const uint64_t* b0w0, const uint64_t* b0w1, const uint64_t* b0w2, const int64_t* b0w3,
    const uint64_t* b1w0, const uint64_t* b1w1, const uint64_t* b1w2, const int64_t* b1w3
) {
    if (nA <= 0 || nB <= 0 || g_vmap_slots.empty()) return 0;
    g_vacc_touched.clear();
    for (int32_t i = 0; i < nA; ++i) {
        uint64_t ka = kA[i];
        I256 a0 = I256::from_parts(a0w0[i], a0w1[i], a0w2[i], a0w3[i]);
        I256 a1 = I256::from_parts(a1w0[i], a1w1[i], a1w2[i], a1w3[i]);
        if (a0.is_zero() && a1.is_zero()) continue;
        for (int32_t j = 0; j < nB; ++j) {
            uint64_t key = ka + kB[j];
            size_t idx = hash_u64(key) & g_vmap_mask;
            int32_t slot = -1;
            while (g_vmap_slots[idx] != -1) {
                int32_t entry_i = g_vmap_slots[idx];
                if (g_vmap_keys[entry_i] == key) {
                    slot = g_vmap_vids[entry_i];
                    break;
                }
                idx = (idx + 1) & g_vmap_mask;
            }
            if (slot < 0) continue;
            I256 b0 = I256::from_parts(b0w0[j], b0w1[j], b0w2[j], b0w3[j]);
            I256 b1 = I256::from_parts(b1w0[j], b1w1[j], b1w2[j], b1w3[j]);
            I256 p0 = i256_sub(i256_mul(a0, b0), i256_mul(a1, b1));
            I256 p1 = i256_sub(i256_add(i256_mul(a0, b1), i256_mul(a1, b0)), i256_mul(a1, b1));
            if (p0.is_zero() && p1.is_zero()) continue;
            if (g_vacc_re[slot].is_zero() && g_vacc_im[slot].is_zero()) {
                g_vacc_touched.push_back(slot);
            }
            g_vacc_re[slot] = i256_add(g_vacc_re[slot], p0);
            g_vacc_im[slot] = i256_add(g_vacc_im[slot], p1);
        }
    }

    g_pout_vid.clear();
    g_pout_re_w0.clear(); g_pout_re_w1.clear(); g_pout_re_w2.clear(); g_pout_re_w3.clear();
    g_pout_im_w0.clear(); g_pout_im_w1.clear(); g_pout_im_w2.clear(); g_pout_im_w3.clear();
    for (int32_t vid : g_vacc_touched) {
        I256 re = g_vacc_re[vid];
        I256 im = g_vacc_im[vid];
        g_vacc_re[vid] = I256::zero();
        g_vacc_im[vid] = I256::zero();
        if (re.is_zero() && im.is_zero()) continue;
        uint64_t x0, x1, x2;
        int64_t x3;
        g_pout_vid.push_back(vid);
        re.to_parts(x0, x1, x2, x3);
        g_pout_re_w0.push_back(x0); g_pout_re_w1.push_back(x1); g_pout_re_w2.push_back(x2); g_pout_re_w3.push_back(x3);
        im.to_parts(x0, x1, x2, x3);
        g_pout_im_w0.push_back(x0); g_pout_im_w1.push_back(x1); g_pout_im_w2.push_back(x2); g_pout_im_w3.push_back(x3);
    }
    return static_cast<int32_t>(g_pout_vid.size());
}

void w3_poly_project_copy_out_i256(
    int32_t* vids,
    uint64_t* rew0, uint64_t* rew1, uint64_t* rew2, int64_t* rew3,
    uint64_t* imw0, uint64_t* imw1, uint64_t* imw2, int64_t* imw3
) {
    size_t n = g_pout_vid.size();
    for (size_t i = 0; i < n; ++i) {
        vids[i] = g_pout_vid[i];
        rew0[i] = g_pout_re_w0[i]; rew1[i] = g_pout_re_w1[i]; rew2[i] = g_pout_re_w2[i]; rew3[i] = g_pout_re_w3[i];
        imw0[i] = g_pout_im_w0[i]; imw1[i] = g_pout_im_w1[i]; imw2[i] = g_pout_im_w2[i]; imw3[i] = g_pout_im_w3[i];
    }
}

}  // extern "C"
