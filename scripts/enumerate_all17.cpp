// Unpruned C++17 scan of all (8^8 - 1) / 7 = 2,396,745 normalized
// symmetric zero-diagonal Z_17-circulant F_8-graph states.
// Prints every winning normalized half-row g[1..8] (48 total).

#include <algorithm>
#include <cstdio>
#include <vector>

using namespace std;

static int n = 17, k = 8, m = 9, M[8][8], iv[8], g[20];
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

    for (int s = 0; s < (1 << n); s++) {
        if (__builtin_popcount(s) != k) continue;
        bool ok = true;
        for (int h : {1, -1}) {
            for (int b = 0; b < n; b++) {
                int t = 0;
                for (int i = 0; i < n; i++)
                    if ((s >> i) & 1) t |= 1 << ((b + h * i + n) % n);
                if (t < s) ok = false;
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

    int tested = 0, winners = 0;
    for (int z = 1; z < (1 << (3 * k)); z++) {
        int w = z;
        while (!(w & 7)) w >>= 3;
        if ((w & 7) != 1) continue;
        tested++;
        for (int i = 1; i <= k; i++) g[i] = (z >> (3 * (i - 1))) & 7;
        if (all_of(cuts.begin(), cuts.end(), pass)) {
            winners++;
            for (int i = 1; i <= k; i++) printf("%d", g[i]);
            puts("");
        }
    }
    fprintf(stderr, "Unpruned length-17 scan: tested=%d winners=%d\n", tested, winners);
    return (tested == 2396745 && winners == 48) ? 0 : 1;
}
