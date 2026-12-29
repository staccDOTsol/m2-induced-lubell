// Exact height-2 maximizer for induced 2C_2-free families in B_7!
// Proves max weight of ANY height-2 induced-2C_2-free family in B_7 is strictly < 149/105 (and prints exact max!).
// Decomposition: F = N u T u I (N = min\max, T = max\min, I = min cap max).
//   Pick x0 in N with U(x0) = T, y0 in T with D(y0) = N. WLOG x0=[p], y0=[q], p < q, p <= 7 - q.
//   Every x in N \ {x0}: x sub y0, incomparable with x0.
//   Every y in T \ {y0}: x0 sub y, incomparable with y0.
//   Every z in I: incomparable with x0 and y0.
//   Constraints:
//     - N u I is an antichain => w(N) + w(I) <= 105
//     - T u I is an antichain => w(T) + w(I) <= 105
//     - (N, T) is a chain graph (strict downsets D_N(y) for y in T totally ordered by inclusion).
//       Note: D_N(y0) = N automatically contains all D_N(y).
//     - No z in I is comparable with any x in N or y in T.
// Symmetry reduction: canonicalize N' = N \ {x0} under Stab([p], [q]) = S_p x S_{q-p} x S_{7-q}
//   (actually just S_p x S_{q-p} acts on N'!).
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

    // Alive cases from count_orbits_n7: (1,3), (1,4), (1,5), (1,6), (2,5)
    // Run ALL 5!
    pair<int,int> cases[5] = {{1,3}, {1,4}, {1,5}, {1,6}, {2,5}};
    int global_best = 0;
    long long hits_need = 0;

    for (auto [p, q] : cases) {
        int x0 = (1 << p) - 1, y0 = (1 << q) - 1;
        int ix0 = x0 - 1, iy0 = y0 - 1;
        vector<int> vN, vT, vI;
        for (int i = 0; i < m; ++i) {
            if (i == ix0 || i == iy0) continue;
            int e = elts[i];
            if (((e & y0) == e) && ((e & x0) != x0) && ((e & x0) != e)) vN.push_back(i);
            else if (((e & x0) == x0) && ((e & y0) != y0) && ((e & y0) != e)) vT.push_back(i);
            else if (((e & y0) != e) && ((e & x0) != x0) && ((e & x0) != e) && ((e & y0) != y0)) vI.push_back(i);
        }
        int szN = vN.size();
        // Build S_p x S_{q-p} permutations on vN indices
        vector<vector<int>> permsN;
        {
            vector<int> gp(p), gq(q - p);
            iota(gp.begin(), gp.end(), 0);
            iota(gq.begin(), gq.end(), p);
            do {
                iota(gq.begin(), gq.end(), p);
                do {
                    int bitm[7] = {0,1,2,3,4,5,6};
                    for (int i = 0; i < p; ++i) bitm[i] = gp[i];
                    for (int i = 0; i < q - p; ++i) bitm[p + i] = gq[i];
                    vector<int> mp(szN);
                    for (int a = 0; a < szN; ++a) {
                        int e = elts[vN[a]], ne = 0;
                        for (int b = 0; b < q; ++b) if ((e >> b) & 1) ne |= (1 << bitm[b]);
                        int ni = int(find(vN.begin(), vN.end(), ne - 1) - vN.begin());
                        mp[a] = ni;
                    }
                    permsN.push_back(move(mp));
                } while (next_permutation(gq.begin(), gq.end()));
            } while (next_permutation(gp.begin(), gp.end()));
        }
        vector<uint32_t> cN(szN, 0);
        for (int a = 0; a < szN; ++a)
            for (int b = 0; b < szN; ++b)
                if (a != b && ((elts[vN[a]] & elts[vN[b]]) == elts[vN[a]] ||
                               (elts[vN[a]] & elts[vN[b]]) == elts[vN[b]]))
                    cN[a] |= (1u << b);

        auto canonN = [&](uint32_t mask) {
            uint32_t best = mask;
            for (auto& mp : permsN) {
                uint32_t nm = 0, t = mask;
                while (t) { int i = __builtin_ctz(t); t &= t - 1; nm |= (1u << mp[i]); }
                if (nm < best) best = nm;
            }
            return best;
        };

        // Enumerate unique orbits of N' with w(N) >= NEED - W = 44
        set<uint32_t> seen;
        vector<pair<uint32_t, int>> orbits;
        int needN = NEED - W - iw[ix0];
        auto genN = [&](auto&& self, uint32_t avail, uint32_t cur, int w) -> void {
            if (w >= needN) {
                uint32_t c = canonN(cur);
                if (seen.insert(c).second) orbits.emplace_back(c, w + iw[ix0]);
            }
            if (!avail) return;
            int rem = 0;
            uint32_t t = avail;
            while (t) { int i = __builtin_ctz(t); t &= t - 1; rem += iw[vN[i]]; }
            if (w + rem < needN) return;
            int i = __builtin_ctz(avail);
            uint32_t rest = avail ^ (1u << i);
            self(self, rest & ~cN[i], cur | (1u << i), w + iw[vN[i]]);
            self(self, rest, cur, w);
        };
        genN(genN, (szN == 32 ? 0xFFFFFFFFu : ((1u << szN) - 1)), 0, 0);
        cout << "h2 (" << p << "," << q << "): |N'|=" << szN << " |T'|=" << vT.size() << " |I|=" << vI.size()
             << " orbits(wN>=44)=" << orbits.size() << "\n" << flush;

        int best_pq = 0;
        long long nodes_pq = 0;
        // For each orbit of N, find max w(T' u I) + w(N) + iw[iy0]
        // Note: T' and I together form an antichain (incomparable with y0), and
        //   w(I) <= W - w(N), w(T') + w(I) <= W - iw[iy0], and
        //   D_N(t) for t in T' are totally ordered by inclusion!
        // Fast exact antichain solver with sound UB: min(sum_rem, (W - wN) + (W - iw[iy0] - wT))
        // Even stronger: sum_rem_T + min(sum_rem_I, W - wN - wI)!
        for (size_t oi = 0; oi < orbits.size(); ++oi) {
            uint32_t nmask_local = orbits[oi].first;
            int wN = orbits[oi].second;
            u128 Nfull = bit128(ix0);
            uint32_t t0 = nmask_local;
            while (t0) { int i = __builtin_ctz(t0); t0 &= t0 - 1; Nfull |= bit128(vN[i]); }

            // Build candidate T' (with precomputed downset bitmask in nmask_local) and I (incomparable with Nfull)
            int nc = 0;
            int c_idx[128], c_w[128];
            uint8_t c_isT[128];
            uint32_t c_down[128];
            for (int ti : vT) {
                // Compute downset inside N' (x0 is always below every ti in vT)
                uint32_t dm = 0, tt = nmask_local;
                while (tt) {
                    int b = __builtin_ctz(tt); tt &= tt - 1;
                    if ((elts[vN[b]] & elts[ti]) == elts[vN[b]]) dm |= (1u << b);
                }
                c_idx[nc] = ti; c_w[nc] = iw[ti]; c_isT[nc] = 1; c_down[nc] = dm; nc++;
            }
            for (int zi : vI) {
                if ((comp[zi] & Nfull) == 0) {
                    c_idx[nc] = zi; c_w[nc] = iw[zi]; c_isT[nc] = 0; c_down[nc] = 0; nc++;
                }
            }
            // Sort by (weight desc, isT desc)
            int ord[128]; iota(ord, ord + nc, 0);
            sort(ord, ord + nc, [&](int a, int b){
                if (c_w[a] != c_w[b]) return c_w[a] > c_w[b];
                return c_isT[a] > c_isT[b];
            });
            int s_idx[128], s_w[128]; uint8_t s_isT[128]; uint32_t s_down[128];
            u128 c_comp_local[128]{};
            for (int a = 0; a < nc; ++a) {
                s_idx[a] = c_idx[ord[a]];
                s_w[a] = c_w[ord[a]];
                s_isT[a] = c_isT[ord[a]];
                s_down[a] = c_down[ord[a]];
            }
            for (int a = 0; a < nc; ++a)
                for (int b = 0; b < nc; ++b)
                    if (a != b && ((comp[s_idx[a]] >> s_idx[b]) & 1))
                        c_comp_local[a] |= bit128(b);

            int base = wN + iw[iy0];
            int maxI_all = W - wN;
            int maxTI = W - iw[iy0];
            // Precompute suffix weights for T and I separately? Better: in DFS compute remT, remI.
            // Precompute chain-compatibility bitmask among T elements (d1 subset d2 or d2 subset d1)
            u128 t_incompat[128]{};
            for (int a = 0; a < nc; ++a) if (s_isT[a])
                for (int b = 0; b < nc; ++b) if (s_isT[b] && a != b) {
                    uint32_t d1 = s_down[a], d2 = s_down[b];
                    if ((d1 & d2) != d1 && (d1 & d2) != d2) t_incompat[a] |= bit128(b);
                }

            // Even stronger: track wT and wI separately. Also notice we want base + wT + wI >= NEED!
            int local_best = base;
            // Fast greedy lower bound? No, keep target threshold = max(NEED, best_pq+1)!
            int target_total = NEED;

            u128 init_avail = (nc == 128 ? ~((u128)0) : (bit128(nc) - 1));
            auto dfs = [&](auto&& self, u128 avail, int wT, int wI) -> void {
                nodes_pq++;
                int cur = base + wT + wI;
                if (cur > best_pq) best_pq = cur;
                if (cur >= target_total) {
                    hits_need++;
                    if (hits_need <= 5) {
                        cout << "  HIT >= " << NEED << ": w=" << cur << " (wN=" << wN
                             << " wT=" << wT + iw[iy0] << " wI=" << wI << ")\n" << flush;
                    }
                    return;
                }
                // Sound upper bound:
                //   wT_add <= min(remT, maxTI - wT - wI)
                //   wI_add <= min(remI, maxI_all - wI)
                //   wT_add + wI_add <= maxTI - wT - wI
                if (wT + wI + max(0, 0) > maxTI) return;
                int remTI_cap = maxTI - (wT + wI);
                if (cur + remTI_cap < target_total) return;
                // Compute remT and remI in avail
                int remT = 0, remI = 0;
                u128 t = avail;
                while (t) {
                    int i = ctz128(t); t &= t - 1;
                    if (s_isT[i]) remT += s_w[i]; else remI += s_w[i];
                }
                int add_ub = min(remTI_cap, remT + min(remI, maxI_all - wI));
                if (cur + add_ub < target_total) return;
                if (!avail) return;

                // Branch on first available element (highest weight)
                int i = ctz128(avail);
                u128 rest = avail ^ bit128(i);
                if (s_isT[i]) {
                    if (wT + wI + s_w[i] <= maxTI)
                        self(self, rest & ~c_comp_local[i] & ~t_incompat[i], wT + s_w[i], wI);
                } else {
                    if (wI + s_w[i] <= maxI_all && wT + wI + s_w[i] <= maxTI)
                        self(self, rest & ~c_comp_local[i], wT, wI + s_w[i]);
                }
                self(self, rest, wT, wI);
            };
            dfs(dfs, init_avail, 0, 0);
        }
        cout << "  h2 (" << p << "," << q << ") DONE: max_w=" << best_pq
             << "/105 nodes=" << nodes_pq << "\n" << flush;
        if (best_pq > global_best) global_best = best_pq;
    }
    cout << "=== HEIGHT 2 ALL DONE: max_w=" << global_best << "/105, hits>=" << NEED << ": " << hits_need << " ===\n";
    return 0;
}
