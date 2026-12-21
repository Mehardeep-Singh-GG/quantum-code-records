// Standalone C++17 exhaustive classifier for symmetric zero-diagonal
// Z_n-circulant F_8-graph states at n = 15..19 modulo
// (F_8^* \rtimes Gal(F_8/F_2)) \times (Z_n^* / {+-1}).
// Output matches the reference classification in referee/search.txt.

#include <algorithm>
#include <cstdio>
#include <map>
#include <numeric>
#include <vector>

using namespace std;

static int n, k, m, M[8][8], iv[8], g[20];
struct Cut { int d[10][10]; };
static vector<Cut> cuts;

static bool pass(const Cut &c) {
    int a[10][10];
    for (int i = 0; i < k; i++)
        for (int j = 0; j < m; j++)
            a[i][j] = g[c.d[i][j]];
    int r = 0;
    for (int j = 0; j < m && r < k; j++) {
        int t = r;
        while (t < k && !a[t][j]) t++;
        if (t == k) continue;
        swap(a[t], a[r]);
        for (int u = r + 1; u < k; u++) {
            if (a[u][j]) {
                int f = M[a[u][j]][iv[a[r][j]]];
                for (int l = j + 1; l < m; l++)
                    a[u][l] ^= M[f][a[r][l]];
            }
        }
        r++;
    }
    return r == k;
}

static int dist(int x) {
    x = (x + n * 20) % n;
    return min(x, n - x);
}

int main() {
    for (int x = 0; x < 8; x++) {
        for (int y = 0; y < 8; y++) {
            int a = x, b = y, v = 0;
            while (b) {
                if (b & 1) v ^= a;
                a = (a << 1) ^ ((a & 4) ? 11 : 0);
                b >>= 1;
            }
            M[x][y] = v;
            if (v == 1) iv[x] = y;
        }
    }

    for (n = 15; n <= 19; n++) {
        k = n / 2;
        m = n - k;
        cuts.clear();
        for (int s = 0; s < (1 << n); s++) {
            if (__builtin_popcount(s) != k) continue;
            bool ok = true;
            for (int h : {1, -1}) {
                for (int b = 0; b < n; b++) {
                    int t = 0;
                    for (int i = 0; i < n; i++)
                        if ((s >> i) & 1) t |= 1 << ((b + h * i + n) % n);
                    if (t < s || (k == m && ((1 << n) - 1 - t) < s)) ok = false;
                }
            }
            if (!ok) continue;
            Cut c{};
            int r = 0;
            for (int i = 0; i < n; i++) {
                if ((s >> i) & 1) {
                    int l = 0;
                    for (int j = 0; j < n; j++)
                        if (!((s >> j) & 1)) c.d[r][l++] = dist(i - j);
                    r++;
                }
            }
            cuts.push_back(c);
        }

        int reps = 0, proj = 0, hits = 0, sub = 0;
        map<int, int> sizes;
        for (int z = 1; z < (1 << (3 * k)); z++) {
            int w = z;
            while (!(w & 7)) w >>= 3;
            if ((w & 7) != 1) continue;
            for (int i = 1; i <= k; i++) g[i] = (z >> (3 * (i - 1))) & 7;

            int stab = 0;
            bool least = true;
            for (int h = 1; h <= k && least; h++) {
                if (gcd(n, h) != 1) continue;
                int a[10];
                for (int i = 1; i <= k; i++) a[i] = g[dist(h * i)];
                int j = 1;
                while (!a[j]) j++;
                int f = iv[a[j]];
                for (int i = 1; i <= k; i++) a[i] = M[a[i]][f];
                for (int t = 0; t < 3; t++) {
                    int v = 0;
                    for (int i = k; i; i--) {
                        v = 8 * v + a[i];
                        a[i] = M[a[i]][a[i]];
                    }
                    if (v < z) { least = false; break; }
                    if (v == z) stab++;
                }
            }
            if (!least) continue;

            int ord = 0;
            for (int i = 1; i <= k; i++)
                if (gcd(i, n) == 1) ord += 3;
            int size = ord / stab;
            proj += size;
            reps++;

            if (all_of(cuts.begin(), cuts.end(), pass)) {
                hits += size;
                sizes[size]++;
                if (n == 17) {
                    bool fixed = true;
                    for (int i = 1; i <= k; i++) fixed &= (g[i] == g[dist(4 * i)]);
                    if (fixed) sub += size;
                }
            }
        }
        printf("n=%d cuts=%zu projective=%d classes=%d projective_hits=%d raw=%d C4=%d\n",
               n, cuts.size(), proj, reps, hits, 7 * hits, sub);
        for (auto p : sizes)
            printf("size %d: %d classes\n", p.first, p.second);
        fflush(stdout);
    }
    return 0;
}
