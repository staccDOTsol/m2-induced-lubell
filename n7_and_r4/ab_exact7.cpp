// Height >= 3 threshold search in B_7 for the five small open intervals
// (a, b) in {(1,3), (2,4), (1,4), (2,5), (1,5)}. The separate (1,6)
// driver uses exact_maxM_b5w7.cpp for its 30-element middle interval.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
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

// The five small cases have 2^(b-a) - 2 <= 14 middle candidates.
static int exact_max_M(const vector<int>& vM) {
    int sz = (int)vM.size();
    if (sz > 14) throw logic_error("unsupported middle interval");
    if (sz == 0) return 0;
    // Sort vM descending by weight
    vector<int> ord(sz);
    iota(ord.begin(), ord.end(), 0);
    sort(ord.begin(), ord.end(), [&](int a, int b) { return iw[vM[a]] != iw[vM[b]] ? iw[vM[a]] > iw[vM[b]] : a < b; });
    vector<int> el(sz), ww(sz);
    uint32_t msup[32]{};
    for (int a = 0; a < sz; ++a) {
        el[a] = elts[vM[ord[a]]];
        ww[a] = iw[vM[ord[a]]];
    }
    for (int a = 0; a < sz; ++a)
        for (int b = 0; b < sz; ++b)
            if (a != b) {
                if ((el[a] & el[b]) == el[a]) msup[a] |= (1u << b);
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
        sort(vM.begin(), vM.end(), [&](int x, int y) { return iw[x] != iw[y] ? iw[x] > iw[y] : x < y; });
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
                        if (cisT[x] != cisT[y]) return cisT[x] > cisT[y];
                        return ci[x] < ci[y];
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
