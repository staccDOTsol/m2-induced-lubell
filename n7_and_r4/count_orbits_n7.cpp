#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using u128 = unsigned __int128;

static int binom(int n, int k) {
    int r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
}
static inline u128 bit128(int i) { return ((u128)1) << i; }
static inline int ctz128(u128 x) {
    uint64_t lo = (uint64_t)x;
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(x >> 64));
}

int main() {
    const int n = 7, m = 126, W = 105, NEED = 149;
    int elts[126], iw[126];
    u128 sup[126]{}, sub_[126]{}, comp[126]{};
    for (int i = 0; i < m; ++i) {
        elts[i] = i + 1;
        iw[i] = W / binom(n, __builtin_popcount(elts[i]));
    }
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            if (i != j) {
                if ((elts[i] & elts[j]) == elts[i]) sup[i] |= bit128(j);
                if ((elts[i] & elts[j]) == elts[j]) sub_[i] |= bit128(j);
            }
    for (int i = 0; i < m; ++i) comp[i] = sup[i] | sub_[i];

    // 1. Exact max_wN for all 9 height-2 (p, q) pairs
    cout << "=== EXACT max_wN FOR HEIGHT 2 (need >= 44) ===\n";
    for (int p = 1; p <= 5; ++p)
        for (int q = p + 1; q <= 6; ++q) {
            if (p > n - q) continue;
            int x0 = (1 << p) - 1, y0 = (1 << q) - 1;
            int ix0 = x0 - 1;
            u128 mN = 0;
            for (int i = 0; i < m; ++i) {
                if (i == ix0 || i == y0 - 1) continue;
                int e = elts[i];
                if (((e & y0) == e) && ((e & x0) != x0) && ((e & x0) != e))
                    mN |= bit128(i);
            }
            int best = iw[ix0];
            auto dfs = [&](auto&& self, u128 avail, int cur) -> void {
                if (cur > best) best = cur;
                int rem = 0;
                u128 t = avail;
                while (t) { int i = ctz128(t); t &= t - 1; rem += iw[i]; }
                if (cur + rem <= best) return;
                if (!avail) return;
                int i = ctz128(avail);
                u128 rest = avail ^ bit128(i);
                self(self, rest & ~comp[i], cur + iw[i]);
                self(self, rest, cur);
            };
            dfs(dfs, mN, iw[ix0]);
            cout << "h2 (" << p << "," << q << "): exact max_wN = " << best
                 << (best < NEED - W ? "  -> PRUNED!" : "  -> ALIVE") << "\n";
        }

    // 2. Count S_5 orbits of antichains in B_5 (excluding empty and [5], so 30 elements)
    cout << "\n=== S_5 ORBITS OF ANTICHAINS IN B_5 (non-empty proper subsets) ===\n";
    int perm5[120][5];
    {
        int p[5] = {0,1,2,3,4}, idx = 0;
        do { for (int i=0;i<5;++i) perm5[idx][i] = p[i]; idx++; } while (next_permutation(p, p+5));
    }
    int map5[120][30];
    for (int pi = 0; pi < 120; ++pi)
        for (int s = 1; s <= 30; ++s) {
            int ns = 0;
            for (int b = 0; b < 5; ++b) if ((s >> b) & 1) ns |= (1 << perm5[pi][b]);
            map5[pi][s-1] = ns - 1;
        }
    uint32_t c5[30]{};
    int w5_7[30]; // weight in B_7 when treated as subset of {2..6}
    for (int i = 0; i < 30; ++i) {
        int a = i + 1;
        w5_7[i] = W / binom(7, __builtin_popcount(a));
        for (int j = 0; j < 30; ++j) {
            int b = j + 1;
            if (i != j && ((a & b) == a || (a & b) == b)) c5[i] |= (1u << j);
        }
    }
    // Canonicalize under S_5
    auto canon = [&](uint32_t mask) {
        uint32_t best = mask;
        for (int pi = 0; pi < 120; ++pi) {
            uint32_t nm = 0, t = mask;
            while (t) { int i = __builtin_ctz(t); t &= t - 1; nm |= (1u << map5[pi][i]); }
            if (nm < best) best = nm;
        }
        return best;
    };
    set<uint32_t> all_orbits, ge29_orbits, ge20_orbits;
    uint64_t total_ac = 0;
    auto gen_ac = [&](auto&& self, uint32_t avail, uint32_t cur, int w) -> void {
        // Exactly one leaf represents each antichain, including the empty one.
        if (!avail) {
            total_ac++;
            uint32_t c = canon(cur);
            all_orbits.insert(c);
            if (w >= 29) ge29_orbits.insert(c);
            if (w >= 20) ge20_orbits.insert(c);
            return;
        }
        int i = __builtin_ctz(avail);
        uint32_t rest = avail ^ (1u << i);
        self(self, rest & ~c5[i], cur | (1u << i), w + w5_7[i]);
        self(self, rest, cur, w);
    };
    gen_ac(gen_ac, (1u << 30) - 1, 0, 0);
    cout << "Total antichains in B_5 (excluding {},[5]): " << total_ac << "\n";
    cout << "Total S_5 orbits: " << all_orbits.size() << "\n";
    cout << "Orbits with w_7 >= 20: " << ge20_orbits.size() << "\n";
    cout << "Orbits with w_7 >= 29: " << ge29_orbits.size() << "\n";
    return 0;
}
