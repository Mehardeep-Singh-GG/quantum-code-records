// Independent Clean-Room C++20 Verifier for Type A Certificates (hsd_mds_fq2).
// Zero shared code with compute/mds/.
// Compile: /usr/bin/clang++ -O3 -std=c++20 cleanroom_verify_mds.cpp -o cleanroom_verify_mds

#include <algorithm>
#include <chrono>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

struct JsonVal {
    enum Kind { JNull, JBool, JNum, JStr, JArr, JObj } kind = JNull;
    bool bval = false;
    long long nval = 0;
    std::string sval;
    std::vector<JsonVal> arr;
    std::vector<std::pair<std::string, JsonVal>> obj;

    const JsonVal* get(const std::string& key) const {
        if (kind != JObj) return nullptr;
        for (const auto& kv : obj) {
            if (kv.first == key) return &kv.second;
        }
        return nullptr;
    }
};

class JsonParser {
public:
    explicit JsonParser(const std::string& src) : s_(src), pos_(0) {}

    JsonVal parse() {
        skip_ws();
        JsonVal v = parse_val();
        skip_ws();
        return v;
    }

private:
    const std::string& s_;
    size_t pos_;

    void skip_ws() {
        while (pos_ < s_.size() && std::isspace(static_cast<unsigned char>(s_[pos_]))) {
            ++pos_;
        }
    }

    char peek() {
        skip_ws();
        if (pos_ >= s_.size()) throw std::runtime_error("Unexpected EOF in JSON");
        return s_[pos_];
    }

    char getc_ws() {
        char c = peek();
        ++pos_;
        return c;
    }

    std::string parse_str() {
        if (s_[pos_] != '"') throw std::runtime_error("Expected '\"'");
        ++pos_;
        std::string out;
        while (pos_ < s_.size()) {
            char c = s_[pos_++];
            if (c == '"') return out;
            if (c == '\\') {
                if (pos_ >= s_.size()) throw std::runtime_error("Bad escape");
                char e = s_[pos_++];
                if (e == '"' || e == '\\' || e == '/') out.push_back(e);
                else if (e == 'n') out.push_back('\n');
                else if (e == 't') out.push_back('\t');
                else if (e == 'r') out.push_back('\r');
                else out.push_back(e);
            } else {
                out.push_back(c);
            }
        }
        throw std::runtime_error("Unterminated string");
    }

    JsonVal parse_val() {
        char c = peek();
        if (c == '"') {
            JsonVal v;
            v.kind = JsonVal::JStr;
            v.sval = parse_str();
            return v;
        }
        if (c == '{') {
            ++pos_;
            JsonVal v;
            v.kind = JsonVal::JObj;
            if (peek() == '}') {
                ++pos_;
                return v;
            }
            while (true) {
                skip_ws();
                std::string key = parse_str();
                if (getc_ws() != ':') throw std::runtime_error("Expected ':'");
                JsonVal val = parse_val();
                v.obj.emplace_back(std::move(key), std::move(val));
                char next = getc_ws();
                if (next == '}') break;
                if (next != ',') throw std::runtime_error("Expected ',' or '}'");
            }
            return v;
        }
        if (c == '[') {
            ++pos_;
            JsonVal v;
            v.kind = JsonVal::JArr;
            if (peek() == ']') {
                ++pos_;
                return v;
            }
            while (true) {
                v.arr.push_back(parse_val());
                char next = getc_ws();
                if (next == ']') break;
                if (next != ',') throw std::runtime_error("Expected ',' or ']'");
            }
            return v;
        }
        if (c == 't' && s_.compare(pos_, 4, "true") == 0) {
            pos_ += 4;
            JsonVal v;
            v.kind = JsonVal::JBool;
            v.bval = true;
            return v;
        }
        if (c == 'f' && s_.compare(pos_, 5, "false") == 0) {
            pos_ += 5;
            JsonVal v;
            v.kind = JsonVal::JBool;
            v.bval = false;
            return v;
        }
        if (c == 'n' && s_.compare(pos_, 4, "null") == 0) {
            pos_ += 4;
            return JsonVal{};
        }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) {
            size_t start = pos_;
            if (s_[pos_] == '-') ++pos_;
            while (pos_ < s_.size() && (std::isdigit(static_cast<unsigned char>(s_[pos_])) || s_[pos_] == '.' || s_[pos_] == 'e' || s_[pos_] == 'E' || s_[pos_] == '+' || s_[pos_] == '-')) {
                if ((s_[pos_] == '+' || s_[pos_] == '-') && pos_ > start && s_[pos_ - 1] != 'e' && s_[pos_ - 1] != 'E') break;
                ++pos_;
            }
            std::string num_str = s_.substr(start, pos_ - start);
            JsonVal v;
            v.kind = JsonVal::JNum;
            v.nval = std::stoll(num_str);
            return v;
        }
        throw std::runtime_error("Unexpected character in JSON");
    }
};

struct Fq2 {
    int p = 0;
    int e = 0;
    int deg = 0;
    int q = 1;
    int q2 = 1;
    std::vector<int> mod_poly; // length deg + 1, monic
    // Compact representation when q2 <= 4096: encode elements in [0, q2-1] with LUTs
    bool use_lut = false;
    std::vector<int> add_lut;
    std::vector<int> sub_lut;
    std::vector<int> mul_lut;
    std::vector<int> inv_lut;
    std::vector<int> conj_lut;

    std::vector<int> decode(int id) const {
        std::vector<int> c(deg);
        for (int i = 0; i < deg; ++i) {
            c[i] = id % p;
            id /= p;
        }
        return c;
    }

    int encode(const std::vector<int>& c) const {
        int id = 0;
        int mult = 1;
        for (int i = 0; i < deg; ++i) {
            int v = ((c[i] % p) + p) % p;
            id += v * mult;
            mult *= p;
        }
        return id;
    }

    std::vector<int> poly_mul_raw(const std::vector<int>& a, const std::vector<int>& b) const {
        std::vector<int> prod(2 * deg - 1, 0);
        for (int i = 0; i < deg; ++i) {
            if (!a[i]) continue;
            for (int j = 0; j < deg; ++j) {
                prod[i + j] += a[i] * b[j];
            }
        }
        for (int k = 2 * deg - 2; k >= deg; --k) {
            int ck = ((prod[k] % p) + p) % p;
            if (ck) {
                for (int i = 0; i < deg; ++i) {
                    prod[k - deg + i] -= ck * mod_poly[i];
                }
            }
            prod[k] = 0;
        }
        std::vector<int> res(deg);
        for (int i = 0; i < deg; ++i) res[i] = ((prod[i] % p) + p) % p;
        return res;
    }

    int poly_pow_id(int base_id, long long exp) const {
        std::vector<int> res(deg, 0);
        res[0] = 1;
        std::vector<int> base = decode(base_id);
        while (exp > 0) {
            if (exp & 1LL) res = poly_mul_raw(res, base);
            base = poly_mul_raw(base, base);
            exp >>= 1;
        }
        return encode(res);
    }

    static bool is_prime(int n) {
        if (n < 2) return false;
        for (int d = 2; d * d <= n; ++d) {
            if (n % d == 0) return false;
        }
        return true;
    }

    // Independently check irreducibility of P(t) over F_p via Rabin's test
    void check_irreducible() const {
        if (!is_prime(p)) throw std::runtime_error("p is not prime");
        if (static_cast<int>(mod_poly.size()) != deg + 1 || mod_poly[deg] % p != 1) {
            throw std::runtime_error("P(t) must be monic of degree 2e");
        }
        // Polynomial ring ops mod P(t) directly on arbitrary degree polys < 2*deg
        auto poly_mod = [&](std::vector<int> a) {
            for (int k = static_cast<int>(a.size()) - 1; k >= deg; --k) {
                int ck = ((a[k] % p) + p) % p;
                if (ck) {
                    for (int i = 0; i <= deg; ++i) {
                        a[k - deg + i] = ((a[k - deg + i] - ck * mod_poly[i]) % p + p) % p;
                    }
                }
            }
            a.resize(deg);
            return a;
        };
        auto poly_gcd = [&](std::vector<int> a, std::vector<int> b) {
            auto trim = [&](std::vector<int>& v) {
                for (int& x : v) x = ((x % p) + p) % p;
                while (!v.empty() && v.back() == 0) v.pop_back();
            };
            trim(a);
            trim(b);
            while (!b.empty()) {
                // Compute a mod b
                int db = static_cast<int>(b.size()) - 1;
                int lb = b[db];
                int inv_lb = 1;
                for (int x = 1; x < p; ++x) if ((lb * x) % p == 1) { inv_lb = x; break; }
                while (static_cast<int>(a.size()) >= static_cast<int>(b.size())) {
                    int da = static_cast<int>(a.size()) - 1;
                    int factor = (a[da] * inv_lb) % p;
                    for (int i = 0; i <= db; ++i) {
                        a[da - db + i] = ((a[da - db + i] - factor * b[i]) % p + p) % p;
                    }
                    trim(a);
                }
                std::swap(a, b);
            }
            return a;
        };

        // Check x^{p^deg} == x mod P(t) and gcd(x^{p^k} - x, P) == 1 for prime divisors of deg
        std::vector<int> x_poly(deg, 0);
        x_poly[1] = 1;
        int t_id = encode(x_poly);
        int cur = t_id;
        for (int m = 1; m <= deg; ++m) {
            cur = poly_pow_id(cur, p);
            if (m < deg && deg % m == 0) {
                // Check gcd(t^{p^m} - t, P(t)) == 1 when deg/m is prime (sufficient to check all proper divisors)
                std::vector<int> diff = decode(cur);
                diff[1] = (diff[1] - 1 + p) % p;
                auto g = poly_gcd(mod_poly, diff);
                if (g.size() > 1) {
                    throw std::runtime_error("P(t) is NOT irreducible over F_p (has factor of degree <= m)");
                }
            }
        }
        if (cur != t_id) {
            throw std::runtime_error("P(t) failed x^{p^{2e}} == x mod P(t)");
        }
        (void)poly_mod;
    }

    void init(int p_in, int e_in, const std::vector<int>& poly) {
        p = p_in;
        e = e_in;
        deg = 2 * e;
        q = 1;
        for (int i = 0; i < e; ++i) q *= p;
        q2 = q * q;
        mod_poly.resize(deg + 1);
        for (int i = 0; i <= deg; ++i) mod_poly[i] = ((poly[i] % p) + p) % p;
        check_irreducible();
        if (q2 > 4096) throw std::runtime_error("Field size > 4096 not supported in LUT mode");
        use_lut = true;
        add_lut.assign(q2 * q2, 0);
        sub_lut.assign(q2 * q2, 0);
        mul_lut.assign(q2 * q2, 0);
        inv_lut.assign(q2, 0);
        conj_lut.assign(q2, 0);

        std::vector<std::vector<int>> elems(q2);
        for (int i = 0; i < q2; ++i) elems[i] = decode(i);

        for (int i = 0; i < q2; ++i) {
            for (int j = 0; j < q2; ++j) {
                std::vector<int> sa(deg), ss(deg);
                for (int r = 0; r < deg; ++r) {
                    sa[r] = (elems[i][r] + elems[j][r]) % p;
                    ss[r] = (elems[i][r] - elems[j][r] + p) % p;
                }
                add_lut[i * q2 + j] = encode(sa);
                sub_lut[i * q2 + j] = encode(ss);
                mul_lut[i * q2 + j] = encode(poly_mul_raw(elems[i], elems[j]));
            }
        }
        for (int i = 0; i < q2; ++i) {
            conj_lut[i] = poly_pow_id(i, q);
            if (i != 0) inv_lut[i] = poly_pow_id(i, q2 - 2);
        }
        // Verify Frobenius involution & multiplicative inverse
        for (int i = 1; i < q2; ++i) {
            if (conj_lut[conj_lut[i]] != i) throw std::runtime_error("Frobenius involution check failed");
            if (mul_lut[i * q2 + inv_lut[i]] != 1) throw std::runtime_error("Inverse check failed");
        }
    }

    inline int add(int a, int b) const { return add_lut[a * q2 + b]; }
    inline int sub(int a, int b) const { return sub_lut[a * q2 + b]; }
    inline int mul(int a, int b) const { return mul_lut[a * q2 + b]; }
    inline int inv(int a) const { return inv_lut[a]; }
    inline int conj(int a) const { return conj_lut[a]; }
};

bool det_nonzero(const Fq2& F, std::vector<std::vector<int>>& M, int m) {
    for (int col = 0; col < m; ++col) {
        int piv = -1;
        for (int row = col; row < m; ++row) {
            if (M[row][col] != 0) {
                piv = row;
                break;
            }
        }
        if (piv == -1) return false;
        if (piv != col) std::swap(M[col], M[piv]);
        int inv_p = F.inv(M[col][col]);
        for (int row = col + 1; row < m; ++row) {
            int f = M[row][col];
            if (f == 0) continue;
            int mult = F.mul(f, inv_p);
            for (int c = col; c < m; ++c) {
                M[row][c] = F.sub(M[row][c], F.mul(mult, M[col][c]));
            }
        }
    }
    return true;
}

void gen_subsets(int n, int r, int start, std::vector<int>& cur, std::vector<std::vector<int>>& out) {
    if (static_cast<int>(cur.size()) == r) {
        out.push_back(cur);
        return;
    }
    for (int i = start; i <= n - (r - static_cast<int>(cur.size())); ++i) {
        cur.push_back(i);
        gen_subsets(n, r, i + 1, cur, out);
        cur.pop_back();
    }
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " <cert.json>\n";
        return 2;
    }
    auto t0 = std::chrono::steady_clock::now();
    std::ifstream ifs(argv[1]);
    if (!ifs) {
        std::cerr << "Cannot open file: " << argv[1] << "\n";
        return 2;
    }
    std::stringstream buffer;
    buffer << ifs.rdbuf();
    JsonVal root = JsonParser(buffer.str()).parse();

    const JsonVal* type_v = root.get("type");
    if (!type_v) type_v = root.get("cert_type");
    if (!type_v || type_v->sval != "hsd_mds_fq2") {
        std::cerr << "FAIL: invalid certificate type\n";
        return 1;
    }
    int n = static_cast<int>(root.get("n")->nval);
    int d = static_cast<int>(root.get("d")->nval);
    int p = static_cast<int>(root.get("p")->nval);
    int e = static_cast<int>(root.get("e")->nval);
    int k = static_cast<int>(root.get("k")->nval);
    if (n != 2 * k && n != 2 * k - 1) {
        std::cerr << "FAIL: invalid n for k\n";
        return 1;
    }

    const JsonVal* poly_v = root.get("irreducible_poly");
    if (!poly_v) poly_v = root.get("irreducible_poly_coeffs_low_to_high");
    std::vector<int> poly;
    for (const auto& c : poly_v->arr) poly.push_back(static_cast<int>(c.nval));

    Fq2 F;
    F.init(p, e, poly);
    if (F.q != d) {
        std::cerr << "FAIL: d != p^e\n";
        return 1;
    }

    const JsonVal* A_v = root.get("A");
    if (!A_v) A_v = root.get("matrix_A_poly_coeffs");
    if (!A_v || static_cast<int>(A_v->arr.size()) != k) {
        std::cerr << "FAIL: invalid A dimensions\n";
        return 1;
    }
    std::vector<std::vector<int>> A(k, std::vector<int>(k, 0));
    for (int i = 0; i < k; ++i) {
        const auto& row = A_v->arr[i].arr;
        if (static_cast<int>(row.size()) != k) {
            std::cerr << "FAIL: invalid A row size\n";
            return 1;
        }
        for (int j = 0; j < k; ++j) {
            std::vector<int> coeffs;
            for (const auto& c : row[j].arr) coeffs.push_back(static_cast<int>(c.nval));
            if (static_cast<int>(coeffs.size()) != 2 * e) {
                std::cerr << "FAIL: wrong field vector length\n";
                return 1;
            }
            A[i][j] = F.encode(coeffs);
        }
    }

    // 1. Check A * conj(A)^T == -I_k
    int minus_one = F.sub(0, 1);
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            int acc = 0;
            for (int m = 0; m < k; ++m) {
                acc = F.add(acc, F.mul(A[i][m], F.conj(A[j][m])));
            }
            int expected = (i == j) ? minus_one : 0;
            if (acc != expected) {
                std::cerr << "FAIL: Hermitian self-duality mismatch at (" << i << "," << j << ")\n";
                return 1;
            }
        }
    }

    // 2. Check ALL (2k choose k) - 1 square submatrices
    long long minors_checked = 0;
    std::vector<std::vector<int>> work(k, std::vector<int>(k));
    for (int r = 1; r <= k; ++r) {
        std::vector<std::vector<int>> subs;
        std::vector<int> cur;
        gen_subsets(k, r, 0, cur, subs);
        for (const auto& R : subs) {
            for (const auto& C : subs) {
                for (int ri = 0; ri < r; ++ri) {
                    for (int ci = 0; ci < r; ++ci) {
                        work[ri][ci] = A[R[ri]][C[ci]];
                    }
                }
                if (!det_nonzero(F, work, r)) {
                    std::cerr << "FAIL: singular " << r << "x" << r << " minor\n";
                    return 1;
                }
                ++minors_checked;
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "{\"status\":\"PASS\",\"n\":" << n << ",\"d\":" << d << ",\"k\":" << k
              << ",\"minors_checked\":" << minors_checked << ",\"elapsed_sec\":" << sec << "}\n";
    return 0;
}
