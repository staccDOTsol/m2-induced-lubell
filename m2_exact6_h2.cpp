// Height-2 threshold search for n = 6. Scores below NEED are visited values only.
// Theorem: For any height-2 induced-2C_2-free F = N_0 u T_0 u I (N_0 = min\max, T_0 = max\min, I = min cap max):
//   Pick x_0 in N_0 with U(x_0) = T_0 (exists since upsets are totally ordered!)
//   Pick y_0 in T_0 with D(y_0) = N_0 (exists since downsets are totally ordered!)
//   Then x_0 cneq y_0! Let p = |x_0|, q = |y_0|, 1 <= p < q <= 5.
//   By complement symmetry, WLOG p <= 6 - q.
//   Every x in N_0 satisfies x cneq y_0 (so w(N_0) <= 10*q since N_0 is an antichain inside y_0!).
//   Every y in T_0 satisfies x_0 cneq y (so w(T_0) <= 10*(6-p) since T_0 is an antichain containing x_0!).
//   Every z in I satisfies z not subset y_0 AND x_0 not subset z, AND is incomparable with ALL of N_0 u T_0!
//   Also w(N_0 u I) <= 60 and w(T_0 u I) <= 60!
//   For NEED = 89 (target = 88/60 = 22/15):
//     w(N_0) + 60 >= 89 => w(N_0) >= 29 => 10*q >= 29 => q >= 3!
//     w(T_0) + 60 >= 89 => w(T_0) >= 29 => 10*(6-p) >= 29 => p <= 3!
//   And for p = 2, q in {3, 4}: x_0 = {1,2} in N_0, so any other x in N_0 must be inside {3..q}:
//     w(N_0) <= 4 + 10*(q-2) <= 24 < 29! DEAD! (Check: if x subset {1,2,3}, x can contain 1 or 2 with 3, still w <= 24? Let's just run ALL 6 (p,q) pairs explicitly!)
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

static int64_t binom(int n, int k) {
    int64_t r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
}

static bool is_h2_chain(const uint64_t* sup, uint64_t Nmask, uint64_t Tmask) {
    uint64_t ups[64];
    int pc[64], nu = 0;
    uint64_t t = Nmask;
    while (t) {
        int i = __builtin_ctzll(t); t &= t - 1;
        uint64_t u = sup[i] & Tmask;
        if (u) { ups[nu] = u; pc[nu] = __builtin_popcountll(u); nu++; }
    }
    if (nu <= 1) return true;
    int ord[64];
    for (int i = 0; i < nu; ++i) ord[i] = i;
    sort(ord, ord + nu, [&](int a, int b) { return pc[a] < pc[b]; });
    for (int i = 0; i + 1 < nu; ++i)
        if ((ups[ord[i]] & ups[ord[i + 1]]) != ups[ord[i]]) return false;
    return true;
}

int main() {
    const int n = 6, m = 62, W = 60, TARGET = 88, NEED = 89;
    uint16_t elts[62];
    int iw[62];
    uint64_t sup[62]{}, sub[62]{}, comp[62]{};
    for (int i = 0; i < m; ++i) {
        elts[i] = (uint16_t)(i + 1);
        iw[i] = (int)(W / binom(n, __builtin_popcount(elts[i])));
    }
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            if (i != j) {
                if ((elts[i] & elts[j]) == elts[i]) sup[i] |= (1ULL << j);
                if ((elts[i] & elts[j]) == elts[j]) sub[i] |= (1ULL << j);
            }
    for (int i = 0; i < m; ++i) comp[i] = sup[i] | sub[i];

    // Check ALL (p, q) with 1 <= p < q <= 5 and p <= 6 - q!
    pair<int, int> pairs[6] = {{1,2}, {1,3}, {1,4}, {1,5}, {2,3}, {2,4}};
    int best_all = 0;

    for (const auto& ranks : pairs) {
        const int p = ranks.first, q = ranks.second;
        uint16_t x0 = (uint16_t)((1 << p) - 1);
        uint16_t y0 = (uint16_t)((1 << q) - 1);
        int ix0 = x0 - 1, iy0 = y0 - 1;
        uint64_t maskN = 0, maskT = 0, maskI = 0;
        for (int i = 0; i < m; ++i) {
            if (i == ix0 || i == iy0) continue;
            uint16_t e = elts[i];
            // Must be incomparable with x0 to be in N_0, and strictly below y0
            bool okN = ((e & y0) == e) && ((e & x0) != x0) && ((e & x0) != e);
            // Must be incomparable with y0 to be in T_0, and strictly above x0
            bool okT = ((e & x0) == x0) && ((e & y0) != y0) && ((e & y0) != e);
            // Must be incomparable with both x0 and y0 to be in I
            bool okI = ((e & y0) != e) && ((e & x0) != x0) && ((e & x0) != e) && ((e & y0) != y0);
            if (okN) maskN |= (1ULL << i);
            if (okT) maskT |= (1ULL << i);
            if (okI) maskI |= (1ULL << i);
        }
        // Notice maskN, maskT, maskI are pairwise disjoint!
        // Compute max antichain weight inside maskN | {ix0} (exact small DFS, |maskN| <= 14!)
        int nmax_w = iw[ix0];
        auto max_ac_N = [&](auto&& self, uint64_t avail, int cur) -> void {
            if (cur > nmax_w) nmax_w = cur;
            int rem = 0;
            uint64_t t = avail;
            while (t) { int i = __builtin_ctzll(t); t &= t - 1; rem += iw[i]; }
            if (cur + rem <= nmax_w) return;
            if (!avail) return;
            int i = __builtin_ctzll(avail);
            uint64_t rest = avail ^ (1ULL << i);
            self(self, rest & ~comp[i], cur + iw[i]);
            self(self, rest, cur);
        };
        max_ac_N(max_ac_N, maskN, iw[ix0]);
        cout << "Case h2 (" << p << "," << q << "): |N|=" << __builtin_popcountll(maskN)
             << " |T|=" << __builtin_popcountll(maskT) << " |I|=" << __builtin_popcountll(maskI)
             << " max_wN=" << nmax_w;
        if (nmax_w + W < NEED) {
            cout << " -> PRUNED (max_wN + 60 < " << NEED << ")\n" << flush;
            continue;
        }
        cout << "\n" << flush;

        // Also note: we only need N_cur with w(N_cur) >= NEED - 60 = 29 (and N_cur antichain)!
        vector<pair<uint64_t, int>> validN;
        auto genN = [&](auto&& self, uint64_t avail, uint64_t cur, int w) -> void {
            if (w + W >= NEED) validN.emplace_back(cur, w);
            int rem = 0;
            uint64_t t = avail;
            while (t) { int i = __builtin_ctzll(t); t &= t - 1; rem += iw[i]; }
            if (w + rem + W < NEED) return;
            if (!avail) return;
            int i = __builtin_ctzll(avail);
            uint64_t rest = avail ^ (1ULL << i);
            self(self, rest & ~comp[i], cur | (1ULL << i), w + iw[i]);
            self(self, rest, cur, w);
        };
        genN(genN, maskN, (1ULL << ix0), iw[ix0]);
        cout << "  validN (w>=29): " << validN.size() << "\n" << flush;

        // For each N_cur, find max w(T_cur u I_cur) subject to:
        //   - T_cur u I_cur u {y0} is an antichain!
        //   - w(N_cur) + w(I_cur) <= 60!
        //   - w(T_cur) + w(I_cur) + iw[iy0] <= 60!
        //   - I_cur has NO comparability with N_cur (comp[z] & N_cur == 0)!
        //   - (N_cur, T_cur u {y0}) is a bipartite chain graph (2K_2-free), and no t in T_cur is below any x in N_cur (auto: x0 < t and x incomparable with x0, wait check!).
        int best_pq = 0;
        for (size_t ni = 0; ni < validN.size(); ++ni) {
            uint64_t Nc = validN[ni].first;
            int wN = validN[ni].second;
            // Filter T_cand and I_cand
            uint64_t Tcand = maskT;
            uint64_t Icand = 0;
            uint64_t it = maskI;
            while (it) {
                int z = __builtin_ctzll(it); it &= it - 1;
                if ((comp[z] & Nc) == 0) Icand |= (1ULL << z);
            }
            // Check pairwise compatibility inside Tcand (also check sub[t] & Nc? No, t in T has x0 < t, if t < x then x0 < x, impossible since x in N is incomparable to x0!).
            // And check single-element chain-graph with (Nc, {y0, t}) — wait, ALWAYS holds for 1 element t since y0 contains ALL of Nc!
            // Pairwise (t1, t2) in Tcand: must be incomparable AND (Nc, {y0, t1, t2}) must be chain graph!
            int cands[64], nc = 0, cw[64];
            uint64_t pool = Tcand | Icand;
            uint64_t pt = pool;
            while (pt) {
                int idx = __builtin_ctzll(pt); pt &= pt - 1;
                cands[nc] = idx; cw[nc] = iw[idx]; nc++;
            }
            // Sort descending weight
            int ord[64];
            iota(ord, ord + nc, 0);
            stable_sort(ord, ord + nc, [&](int a, int b) { return cw[a] > cw[b]; });
            int sc[64], sw[64];
            uint64_t sI = 0;
            for (int i = 0; i < nc; ++i) {
                sc[i] = cands[ord[i]]; sw[i] = cw[ord[i]];
                if ((Icand >> sc[i]) & 1ULL) sI |= (1ULL << i);
            }
            uint64_t sok[64]{};
            for (int i = 0; i < nc; ++i) {
                int xi = sc[i];
                bool iT = ((Tcand >> xi) & 1ULL);
                for (int j = i + 1; j < nc; ++j) {
                    int xj = sc[j];
                    if ((comp[xi] >> xj) & 1ULL) continue;
                    bool jT = ((Tcand >> xj) & 1ULL);
                    if (iT && jT && !is_h2_chain(sup, Nc, (1ULL << iy0) | (1ULL << xi) | (1ULL << xj))) continue;
                    sok[i] |= (1ULL << j);
                    sok[j] |= (1ULL << i);
                }
            }
            int base_w = wN + iw[iy0];
            int need_extra = NEED - base_w;
            auto dfs = [&](auto&& self, uint64_t avail, uint64_t Tcur, int cur_extra, int cur_I) -> void {
                if (base_w + cur_extra > best_pq) best_pq = base_w + cur_extra;
                if (cur_extra >= need_extra) {
                    cout << "*** EXACT COUNTEREXAMPLE h2 (" << p << "," << q << ") w=" << (base_w + cur_extra) << "/60! ***\n" << flush;
                    exit(1);
                }
                if (!avail) return;
                // Sound UB: w(T_added) + w(I_added) <= 60 - iw[iy0] - cur_I (Wait: T u I u {y0} is an antichain, so cur_extra + rem_TI <= 60 - iw[iy0]!)
                // And rem_I <= 60 - wN - cur_I!
                int remT = 0, remI = 0;
                uint64_t t = avail;
                while (t) {
                    int i = __builtin_ctzll(t); t &= t - 1;
                    if ((sI >> i) & 1ULL) remI += sw[i]; else remT += sw[i];
                }
                int ub = min(remT + min(remI, W - wN - cur_I), W - iw[iy0] - cur_extra);
                if (cur_extra + ub < need_extra) return;
                int i = __builtin_ctzll(avail);
                uint64_t rest = avail ^ (1ULL << i);
                bool isI = ((sI >> i) & 1ULL);
                if (isI) {
                    if (wN + cur_I + sw[i] <= W)
                        self(self, rest & sok[i], Tcur, cur_extra + sw[i], cur_I + sw[i]);
                } else {
                    uint64_t nT = Tcur | (1ULL << sc[i]);
                    if (is_h2_chain(sup, Nc, nT))
                        self(self, rest & sok[i], nT, cur_extra + sw[i], cur_I);
                }
                self(self, rest, Tcur, cur_extra, cur_I);
            };
            dfs(dfs, (nc == 64 ? ~0ULL : ((1ULL << nc) - 1ULL)), (1ULL << iy0), 0, 0);
        }
        if (best_pq > best_all) best_all = best_pq;
        cout << "  DONE h2 (" << p << "," << q << "): best=" << best_pq << "/60 (NEED=" << NEED << ")\n" << flush;
    }
    cout << "ALL HEIGHT-2 n=6 CASES DONE: best=" << best_all << "/60 (target=" << TARGET << "/60, NEED=" << NEED << ")\n";
    return 0;
}
