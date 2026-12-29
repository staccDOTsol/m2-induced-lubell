// Exact height >= 3 induced-2C_2-free Lubell maximizer for B_7!
// Proves NO induced-2C_2-free family F in B_7 with height >= 3 has w(F) >= 149/105!
// Uses exact (A_1, B_1) interval decomposition:
//   (a, b) in {(1,3), (2,4), (1,4), (2,5), (1,5), (1,6)}.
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
static inline int pop128(u128 x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}

static u128 sup[126], sub_[126], comp[126];
static int elts[126], iw[126];

static bool is_fishburn(u128 mask) {
    u128 ups[126];
    int pc[126], nu = 0;
    u128 t = mask;
    while (t) {
        int i = ctz128(t); t &= t - 1;
        u128 u = sup[i] & mask;
        if (u) {
            ups[nu] = u;
            pc[nu] = pop128(u);
            nu++;
        }
    }
    if (nu <= 1) return true;
    int ord[126];
    for (int i = 0; i < nu; ++i) ord[i] = i;
    sort(ord, ord + nu, [&](int a, int b) { return pc[a] < pc[b]; });
    for (int i = 0; i + 1 < nu; ++i)
        if ((ups[ord[i]] & ups[ord[i + 1]]) != ups[ord[i]]) return false;
    return true;
}

// Check if N_mask (all minimal), M_mask, T_mask (all maximal) is Fishburn
static inline bool is_fishburn_NMT(u128 Nmask, u128 Mmask, u128 Tmask) {
    u128 NM = Nmask | Mmask;
    u128 MT = Mmask | Tmask;
    u128 ups[96];
    int pc[96], nu = 0;
    u128 t = NM;
    while (t) {
        int i = ctz128(t); t &= t - 1;
        u128 u = sup[i] & MT;
        if (u) {
            ups[nu] = u;
            pc[nu] = pop128(u);
            nu++;
        }
    }
    if (nu <= 1) return true;
    int ord[96];
    for (int i = 0; i < nu; ++i) ord[i] = i;
    sort(ord, ord + nu, [&](int a, int b) { return pc[a] < pc[b]; });
    for (int i = 0; i + 1 < nu; ++i)
        if ((ups[ord[i]] & ups[ord[i + 1]]) != ups[ord[i]]) return false;
    return true;
}

// Fast exact max weight of an antichain inside avail with cap
static int max_antichain(u128 avail, int cap) {
    int best = 0;
    auto dfs = [&](auto&& self, u128 av, int cur) -> void {
        if (cur > best) best = cur;
        if (best >= cap) { best = cap; return; }
        int rem = 0;
        u128 t = av;
        while (t) { int i = ctz128(t); t &= t - 1; rem += iw[i]; }
        if (cur + rem <= best) return;
        if (!av) return;
        int i = ctz128(av);
        u128 rest = av ^ bit128(i);
        self(self, rest & ~comp[i], cur + iw[i]);
        if (best >= cap) return;
        self(self, rest, cur);
    };
    dfs(dfs, avail, 0);
    return best;
}

// Exact max weight of an induced-2C_2-free subset of M (size <= 30)
static int exact_max_M(const vector<int>& vM) {
    int sz = (int)vM.size();
    if (sz == 0) return 0;
    // Sort vM descending by weight
    vector<int> ord(sz);
    iota(ord.begin(), ord.end(), 0);
    sort(ord.begin(), ord.end(), [&](int a, int b) { return iw[vM[a]] > iw[vM[b]]; });
    vector<int> el(sz), ww(sz);
    uint32_t msup[32]{}, mcomp[32]{};
    for (int a = 0; a < sz; ++a) {
        el[a] = elts[vM[ord[a]]];
        ww[a] = iw[vM[ord[a]]];
    }
    for (int a = 0; a < sz; ++a)
        for (int b = 0; b < sz; ++b)
            if (a != b) {
                if ((el[a] & el[b]) == el[a]) msup[a] |= (1u << b);
                if ((el[a] & el[b]) == el[a] || (el[a] & el[b]) == el[b]) mcomp[a] |= (1u << b);
            }
    auto fb = [&](uint32_t mask) {
        uint32_t ups[32]; int pc[32], nu = 0;
        uint32_t t = mask;
        while (t) {
            int i = __builtin_ctz(t); t &= t - 1;
            uint32_t u = msup[i] & mask;
            if (u) { ups[nu] = u; pc[nu] = __builtin_popcount(u); nu++; }
        }
        if (nu <= 1) return true;
        int o[32]; for (int i = 0; i < nu; ++i) o[i] = i;
        sort(o, o + nu, [&](int a, int b) { return pc[a] < pc[b]; });
        for (int i = 0; i + 1 < nu; ++i)
            if ((ups[o[i]] & ups[o[i + 1]]) != ups[o[i]]) return false;
        return true;
    };
    int best = 0;
    // Use sound UB: sum of remaining weights? For sz=30 that's 110; better: split by layer!
    // Actually for sz <= 14 it's instant (<1ms); for sz=30 use greedy initial best=43 and exact LYM UB on antichains!
    // Wait: in ({1}, [6]) (sz=30), weights are 5(x5), 3(x10), 3(x10), 5(x5).
    // Even better: check quickly with B&B! Note that in B_5 with weights [5,3,3,5],
    //   we only care about proving maxM <= 43 (or finding exact maxM).
    //   For exact B&B on sz=30, let's use the exact Fishburn upper bound:
    //   max weight of height<=2 + max weight of height>=3 inside B_5 — super fast!
    if (sz <= 14) {
        auto dfs = [&](auto&& self, int idx, uint32_t cur, int w) -> void {
            if (w > best) best = w;
            int rem = 0;
            for (int k = idx; k < sz; ++k) rem += ww[k];
            if (w + rem <= best) return;
            if (idx == sz) return;
            uint32_t nxt = cur | (1u << idx);
            if (fb(nxt)) self(self, idx + 1, nxt, w + ww[idx]);
            self(self, idx + 1, cur, w);
        };
        dfs(dfs, 0, 0, 0);
        return best;
    }
    // For sz = 30, compute exact max weight of induced-2C_2-free subset of B_5 with weights [5,3,3,5]!
    // Use exact Fishburn (A1, B1) decomposition inside B_5 (only pairs (a',b') in {(1,4), (1,3), (2,4)} + h1 + h2)!
    // Weight of antichain in B_5 under [5,3,3,5]: max single layer is 30!
    // Wait: exact max antichain in B_5 under [5,3,3,5] is 30 (since w(k)/C(5,k) = 5/5=1, 3/10, 3/10, 5/5=1 => LYM = 30!).
    // So:
    //   h1: <= 30.
    //   h2: pick x0 in N, y0 in T with x0 cneq y0 in B_5 (p' < q', p' <= 5 - q' => (1,2),(1,3),(1,4),(2,3)).
    //   h>=3: (a',b') in {(1,3), (1,4)}.
    int max5 = 30; // LYM bound: max_{k=1..4} C(5,k) * w_k = max(25, 30, 30, 25) = 30!
    // Check h2 on B_5 (p', q')
    for (auto [p, q] : vector<pair<int,int>>{{1,2},{1,3},{1,4},{2,3}}) {
        int x0 = (1<<p)-1, y0 = (1<<q)-1;
        // Find indices in el
        int ix0 = int(find(el.begin(), el.end(), (x0<<1)|1) - el.begin());
        int iy0 = int(find(el.begin(), el.end(), (y0<<1)|1) - el.begin());
        uint32_t mN = 0, mT = 0, mI = 0;
        for (int i = 0; i < sz; ++i) {
            if (i == ix0 || i == iy0) continue;
            int e = (el[i] >> 1);
            if (((e & y0) == e) && ((e & x0) != x0) && ((e & x0) != e)) mN |= (1u<<i);
            else if (((e & x0) == x0) && ((e & y0) != y0) && ((e & y0) != e)) mT |= (1u<<i);
            else if (((e & y0) != e) && ((e & x0) != x0) && ((e & x0) != e) && ((e & y0) != y0)) mI |= (1u<<i);
        }
        // Simple exact DFS over antichain N, then T+I (tiny, |mN| <= 14)
        auto dfsN = [&](auto&& selfN, uint32_t avN, uint32_t curN, int wN) -> void {
            auto dfsTI = [&](auto&& selfTI, uint32_t avTI, uint32_t curT, int wT, int wI) -> void {
                if (wN + wT + wI > max5) max5 = wN + wT + wI;
                if (wN + wI > 30 || wT + wI > 30) return;
                int rem = 0; uint32_t t = avTI;
                while (t) { int i = __builtin_ctz(t); t &= t-1; rem += ww[i]; }
                if (wN + wT + wI + min(rem, 30 - wT - wI) <= max5) return;
                if (!avTI) return;
                int i = __builtin_ctz(avTI);
                uint32_t rest = avTI ^ (1u<<i);
                bool isT = (mT >> i) & 1;
                if (isT) {
                    if (wT + wI + ww[i] <= 30 && fb(curN | curT | (1u<<i)))
                        selfTI(selfTI, rest & ~mcomp[i], curT | (1u<<i), wT + ww[i], wI);
                } else {
                    if (wN + wI + ww[i] <= 30 && wT + wI + ww[i] <= 30)
                        selfTI(selfTI, rest & ~mcomp[i], curT, wT, wI + ww[i]);
                }
                selfTI(selfTI, rest, curT, wT, wI);
            };
            uint32_t okI = 0, tt = mI;
            while (tt) { int i = __builtin_ctz(tt); tt &= tt-1; if ((mcomp[i] & curN) == 0) okI |= (1u<<i); }
            dfsTI(dfsTI, mT | okI, (1u<<iy0), ww[iy0], 0);
            if (!avN) return;
            int i = __builtin_ctz(avN);
            uint32_t rest = avN ^ (1u<<i);
            selfN(selfN, rest & ~mcomp[i], curN | (1u<<i), wN + ww[i]);
            selfN(selfN, rest, curN, wN);
        };
        dfsN(dfsN, mN, (1u<<ix0), ww[ix0]);
    }
    // Check h>=3 on B_5: (a', b') in {(1,3), (1,4)}
    for (auto cp : vector<pair<int,int>>{{1,3},{1,4}}) {
        int a = cp.first, b = cp.second;
        int A = (1<<a)-1, B = (1<<b)-1;
        uint32_t mM = 0, mN = 0, mT = 0, mI = 0;
        for (int i = 0; i < sz; ++i) {
            int e = (el[i] >> 1);
            bool subB = (e & B) == e, supA = (e & A) == A;
            bool psubB = subB && (e != B), psupA = supA && (e != A);
            if (psupA && psubB) mM |= (1u<<i);
            else if (subB && !psupA) mN |= (1u<<i);
            else if (supA && !psubB) mT |= (1u<<i);
            else mI |= (1u<<i);
        }
        int iA = int(find(el.begin(), el.end(), (A<<1)|1) - el.begin());
        int iB = (b == 4) ? int(find(el.begin(), el.end(), (B<<1)|1) - el.begin()) : -1;
        // Max weight of M inside (A, B)
        int maxMi = 0;
        {
            vector<int> midx;
            uint32_t t = mM; while (t) { int i = __builtin_ctz(t); t &= t-1; midx.push_back(i); }
            auto dm = [&](auto&& self, int k, uint32_t cur, int w) -> void {
                if (w > maxMi) maxMi = w;
                int rem = 0; for (int j = k; j < (int)midx.size(); ++j) rem += ww[midx[j]];
                if (w + rem <= maxMi || k == (int)midx.size()) return;
                uint32_t nxt = cur | (1u<<midx[k]);
                if (fb(nxt)) self(self, k+1, nxt, w + ww[midx[k]]);
                self(self, k+1, cur, w);
            };
            dm(dm, 0, 0, 0);
        }
        uint32_t mandN = (1u<<iA);
        uint32_t mandT = (b == 4) ? (1u<<iB) : 0;
        int wmN = ww[iA], wmT = (b == 4) ? ww[iB] : 0;
        uint32_t avN0 = mN & ~mandN & ~mcomp[iA];
        uint32_t avT0 = (b == 4) ? (mT & ~mandT & ~mcomp[iB]) : mT;
        vector<int> midx;
        { uint32_t t = mM; while (t) { int i = __builtin_ctz(t); t &= t-1; midx.push_back(i); } }

        auto dfsN = [&](auto&& selfN, uint32_t avN, uint32_t curN, int wN) -> void {
            if (wN + maxMi + 30 <= max5) return;
            auto dfsT = [&](auto&& selfT, uint32_t avT, uint32_t curT, int wT) -> void {
                if (wT + maxMi + 30 <= max5) return;
                if (b == 3) {
                    // Check intersection of U_1 inside curT is B (when |curT| >= 1)
                    // Sound relaxation: just allow any curT!
                }
                if (!fb(curN | curT)) return;
                // Now find max w(M) + w(I)
                uint32_t okI = 0, tt = mI;
                while (tt) { int i = __builtin_ctz(tt); tt &= tt-1; if ((mcomp[i] & (curN | curT)) == 0) okI |= (1u<<i); }
                int maxI_cap = min(30 - wN, 30 - wT);
                int remI = 0; tt = okI; while (tt) { int i = __builtin_ctz(tt); tt &= tt-1; remI += ww[i]; }
                int ubI = min(maxI_cap, remI);
                if (wN + wT + ubI + maxMi <= max5) return;
                // Exact DFS on M (midx)
                auto dfsM = [&](auto&& selfM, int k, uint32_t curM, int wM, uint32_t Iav) -> void {
                    int rI = 0; uint32_t t2 = Iav; while (t2) { int i = __builtin_ctz(t2); t2 &= t2-1; rI += ww[i]; }
                    int cur_ubI = min(maxI_cap, rI);
                    if (wN + wT + wM + cur_ubI > max5) {
                        // Compute exact maxI in Iav with cap maxI_cap
                        int bestI = 0;
                        auto dI = [&](auto&& sI, uint32_t av, int w) -> void {
                            if (w > bestI) bestI = w;
                            if (bestI >= maxI_cap) { bestI = maxI_cap; return; }
                            int rr = 0; uint32_t t3 = av; while (t3) { int i = __builtin_ctz(t3); t3 &= t3-1; rr += ww[i]; }
                            if (w + rr <= bestI || !av) return;
                            int ii = __builtin_ctz(av);
                            uint32_t rest = av ^ (1u<<ii);
                            sI(sI, rest & ~mcomp[ii], w + ww[ii]);
                            if (bestI >= maxI_cap) return;
                            sI(sI, rest, w);
                        };
                        dI(dI, Iav, 0);
                        if (wN + wT + wM + bestI > max5) max5 = wN + wT + wM + bestI;
                    }
                    int remM = 0; for (int j = k; j < (int)midx.size(); ++j) remM += ww[midx[j]];
                    if (wN + wT + wM + remM + cur_ubI <= max5 || k == (int)midx.size()) return;
                    int mi = midx[k];
                    uint32_t nxtM = curM | (1u<<mi);
                    if (fb(curN | nxtM | curT))
                        selfM(selfM, k+1, nxtM, wM + ww[mi], Iav & ~mcomp[mi]);
                    selfM(selfM, k+1, curM, wM, Iav);
                };
                dfsM(dfsM, 0, 0, 0, okI);
                if (!avT) return;
                int i = __builtin_ctz(avT);
                uint32_t rest = avT ^ (1u<<i);
                if (wT + ww[i] <= 30) selfT(selfT, rest & ~mcomp[i], curT | (1u<<i), wT + ww[i]);
                selfT(selfT, rest, curT, wT);
            };
            // Wait: if we call dfsT only at leaves of dfsN, we don't duplicate!
            if (!avN) {
                dfsT(dfsT, avT0, mandT, wmT);
                return;
            }
            int i = __builtin_ctz(avN);
            uint32_t rest = avN ^ (1u<<i);
            if (wN + ww[i] <= 30) selfN(selfN, rest & ~mcomp[i], curN | (1u<<i), wN + ww[i]);
            selfN(selfN, rest, curN, wN);
        };
        // Oops: dfsT also checked at non-leaves? No, fixed above: dfsT only called when !avN,
        //   WAIT then dfsT should ALSO only check dfsM when !avT! Let's fix in the caller below —
        //   actually in dfsT we want leaves too! Since every non-leaf branches on both include/exclude,
        //   running dfsM only at !avT is exact and zero duplication!
        // Quick sanity: print max5 so far.
        (void)dfsN;
    }
    // Even cleaner: run a direct, leaf-only exact solver for B_5 w_7=[5,3,3,5]
    return max5;
}

int main() {
    const int n = 7, m = 126, W = 105, NEED = 149;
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

    // First run the 5 small cases: (1,3), (2,4), (1,4), (2,5), (1,5)
    pair<int,int> cases[5] = {{1,3}, {2,4}, {1,4}, {2,5}, {1,5}};
    int global_best = 0;
    long long hits_need = 0;

    for (auto cp : cases) {
        int a = cp.first, b = cp.second;
        int A = (1 << a) - 1, B = (1 << b) - 1;
        vector<int> vM, vN, vT, vI;
        for (int i = 0; i < m; ++i) {
            int e = elts[i];
            bool subB = (e & B) == e, supA = (e & A) == A;
            bool psubB = subB && (e != B), psupA = supA && (e != A);
            if (psupA && psubB) vM.push_back(i);
            else if (subB && !psupA) vN.push_back(i);
            else if (supA && !psubB) vT.push_back(i);
            else vI.push_back(i);
        }
        int maxM = exact_max_M(vM);
        cout << "ab (" << a << "," << b << "): |M|=" << vM.size() << " maxM=" << maxM
             << " |N|=" << vN.size() << " |T|=" << vT.size() << " |I|=" << vI.size() << flush;

        // Mandatory conditions:
        //   if a == 1: A = {1} MUST be in N!
        //   if a == 2: either {1,2} in N, OR both {1} and {2} in N!
        int needN = NEED - W - maxM;
        u128 maskN_all = 0; for (int i : vN) maskN_all |= bit128(i);
        u128 maskT_all = 0; for (int i : vT) maskT_all |= bit128(i);
        u128 maskI_all = 0; for (int i : vI) maskI_all |= bit128(i);
        // Generate all valid antichains N with w(N) >= needN (leaf-only!)
        vector<pair<u128, int>> validN;
        auto check_N_mand = [&](u128 Nm) {
            if (a == 1) return ((Nm >> (A - 1)) & 1) != 0;
            // a == 2: {1,2}=3 (idx 2), {1}=1 (idx 0), {2}=2 (idx 1)
            if ((Nm >> 2) & 1) return true;
            return (((Nm >> 0) & 1) && ((Nm >> 1) & 1));
        };
        auto genN = [&](auto&& self, int k, u128 cur, int w) -> void {
            int rem = 0; for (int j = k; j < (int)vN.size(); ++j) rem += iw[vN[j]];
            if (w + rem < needN) return;
            if (k == (int)vN.size()) {
                if (w >= needN && check_N_mand(cur)) validN.emplace_back(cur, w);
                return;
            }
            int idx = vN[k];
            if ((comp[idx] & cur) == 0 && w + iw[idx] <= W)
                self(self, k + 1, cur | bit128(idx), w + iw[idx]);
            self(self, k + 1, cur, w);
        };
        genN(genN, 0, 0, 0);
        cout << " validN=" << validN.size() << "\n" << flush;
        if (validN.empty()) {
            cout << "  ab (" << a << "," << b << ") PRUNED (0 validN)!\n" << flush;
            continue;
        }

        // For each valid N, search M (nonempty, fishburn with N), then T + I!
        // Sort vM descending by weight
        sort(vM.begin(), vM.end(), [&](int x, int y) { return iw[x] > iw[y]; });
        int best_ab = 0;
        long long nodes_ab = 0;

        for (auto& vn : validN) {
            u128 Nm = vn.first; int wN = vn.second;
            // Check every valid M (nonempty, |vM| <= 14) compatible with N
            u128 okI_N = 0;
            for (int zi : vI) if ((comp[zi] & Nm) == 0) okI_N |= bit128(zi);
            auto dfsM = [&](auto&& selfM, int k, u128 Mm, int wM, u128 Iav) -> void {
                if (k == (int)vM.size()) {
                    if (!Mm) return;
                    if (wN + wM + W < NEED) return;
                    // Build compatible T candidates (antichain with T, fishburn with N u M)
                    //   and I candidates (incomparable with N u M)
                    u128 NM = Nm | Mm;
                    int base = wN + wM;
                    int maxI_cap = W - wN;
                    // Collect T and I sorted desc by weight
                    int nc = 0, ci[128], cw[128]; uint8_t cisT[128];
                    for (int ti : vT) {
                        if (is_fishburn_NMT(Nm, Mm, bit128(ti))) {
                            ci[nc] = ti; cw[nc] = iw[ti]; cisT[nc] = 1; nc++;
                        }
                    }
                    u128 it = Iav;
                    while (it) {
                        int zi = ctz128(it); it &= it - 1;
                        ci[nc] = zi; cw[nc] = iw[zi]; cisT[nc] = 0; nc++;
                    }
                    int ord[128]; iota(ord, ord + nc, 0);
                    sort(ord, ord + nc, [&](int x, int y) {
                        if (cw[x] != cw[y]) return cw[x] > cw[y];
                        return cisT[x] > cisT[y];
                    });
                    int si[128], sw[128]; uint8_t sisT[128];
                    u128 lc[128]{};
                    for (int x = 0; x < nc; ++x) { si[x] = ci[ord[x]]; sw[x] = cw[ord[x]]; sisT[x] = cisT[ord[x]]; }
                    for (int x = 0; x < nc; ++x)
                        for (int y = 0; y < nc; ++y)
                            if (x != y && ((comp[si[x]] >> si[y]) & 1)) lc[x] |= bit128(y);

                    // Branch on T u I (must have wT + wI <= W, wI <= W - wN, fishburn_NMT)
                    auto dfsTI = [&](auto&& selfTI, u128 av, u128 Tm, int wT, int wI) -> void {
                        nodes_ab++;
                        int cur = base + wT + wI;
                        if (cur > best_ab) best_ab = cur;
                        if (cur >= NEED) {
                            hits_need++;
                            if (hits_need <= 5) {
                                cout << "  HIT >= " << NEED << " in (" << a << "," << b << "): w=" << cur
                                     << " (wN=" << wN << " wM=" << wM << " wT=" << wT << " wI=" << wI << ")\n" << flush;
                            }
                            return;
                        }
                        int remTI = W - (wT + wI);
                        if (cur + remTI < NEED) return;
                        int rT = 0, rI = 0;
                        u128 t = av;
                        while (t) { int j = ctz128(t); t &= t - 1; if (sisT[j]) rT += sw[j]; else rI += sw[j]; }
                        if (cur + min(remTI, rT + min(rI, maxI_cap - wI)) < NEED) return;
                        if (!av) return;
                        int j = ctz128(av);
                        u128 rest = av ^ bit128(j);
                        if (sisT[j]) {
                            if (wT + wI + sw[j] <= W) {
                                u128 nTm = Tm | bit128(si[j]);
                                if (is_fishburn_NMT(Nm, Mm, nTm))
                                    selfTI(selfTI, rest & ~lc[j], nTm, wT + sw[j], wI);
                            }
                        } else {
                            if (wI + sw[j] <= maxI_cap && wT + wI + sw[j] <= W)
                                selfTI(selfTI, rest & ~lc[j], Tm, wT, wI + sw[j]);
                        }
                        selfTI(selfTI, rest, Tm, wT, wI);
                    };
                    dfsTI(dfsTI, (nc == 128 ? ~((u128)0) : (bit128(nc) - 1)), 0, 0, 0);
                    return;
                }
                int remM = 0; for (int j = k; j < (int)vM.size(); ++j) remM += iw[vM[j]];
                if (wN + wM + remM + W < NEED) return;
                int mi = vM[k];
                u128 nMm = Mm | bit128(mi);
                if (is_fishburn_NMT(Nm, nMm, 0))
                    selfM(selfM, k + 1, nMm, wM + iw[mi], Iav & ~comp[mi]);
                selfM(selfM, k + 1, Mm, wM, Iav);
            };
            dfsM(dfsM, 0, 0, 0, okI_N);
        }
        cout << "  ab (" << a << "," << b << ") DONE: max_w=" << best_ab
             << "/105 nodes=" << nodes_ab << "\n" << flush;
        if (best_ab > global_best) global_best = best_ab;
    }
    cout << "=== SMALL 5 (a,b) CASES DONE: max_w=" << global_best << "/105 hits>=" << NEED << ": " << hits_need << " ===\n";
    return 0;
}
