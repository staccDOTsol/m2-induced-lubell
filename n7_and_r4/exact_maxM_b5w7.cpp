// Exact maximum weight of an induced-2C_2-free family in B_5 (30 elements)
// under the B_7 inner-box weights:
//   |s|=1 -> 5 (5 elems), |s|=2 -> 3 (10 elems), |s|=3 -> 3 (10 elems), |s|=4 -> 5 (5 elems).
// Uses exact Fishburn (height 1, height 2, height >= 3) decomposition!
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

static const int n = 5, m = 30, W = 30;
static int elts[30], iw[30];
static uint32_t sup[30], sub_[30], comp[30];

static bool is_fb(uint32_t mask) {
    uint32_t ups[30]; int pc[30], nu = 0;
    uint32_t t = mask;
    while (t) {
        int i = __builtin_ctz(t); t &= t - 1;
        uint32_t u = sup[i] & mask;
        if (u) { ups[nu] = u; pc[nu] = __builtin_popcount(u); nu++; }
    }
    if (nu <= 1) return true;
    int ord[30]; for (int i = 0; i < nu; ++i) ord[i] = i;
    sort(ord, ord + nu, [&](int a, int b) { return pc[a] < pc[b]; });
    for (int i = 0; i + 1 < nu; ++i)
        if ((ups[ord[i]] & ups[ord[i+1]]) != ups[ord[i]]) return false;
    return true;
}

int main() {
    for (int i = 0; i < m; ++i) {
        elts[i] = i + 1;
        int k = __builtin_popcount(elts[i]);
        iw[i] = (k == 1 || k == 4) ? 5 : 3;
    }
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            if (i != j) {
                if ((elts[i] & elts[j]) == elts[i]) sup[i] |= (1u << j);
                if ((elts[i] & elts[j]) == elts[j]) sub_[i] |= (1u << j);
            }
    for (int i = 0; i < m; ++i) comp[i] = sup[i] | sub_[i];

    // Verify LYM max antichain weight is 30:
    //   k=1: 5/5=1, k=2: 3/10, k=3: 3/10, k=4: 5/5=1 => for any antichain F,
    //   w(F) = sum_x iw(x) <= 30 * sum_x 1/C(5, |x|) <= 30!
    int best = 30;
    // Witness: [1, 10, 1, 1] = {1} (5) + L_2 (30) + {1,2,3} (3) + {1,2,3,4} (5) = 43!
    uint32_t wit = (1u<<0) | (1u<<6) | (1u<<14);
    for (int i = 0; i < m; ++i) if (__builtin_popcount(elts[i]) == 2) wit |= (1u<<i);
    int wwit = 0; for (int i = 0; i < m; ++i) if ((wit>>i)&1) wwit += iw[i];
    cout << "Witness weight: " << wwit << ", is_fb=" << is_fb(wit) << "\n";
    if (is_fb(wit) && wwit > best) best = wwit;

    // 1. Height 2: (p, q) with 1 <= p < q <= 4, p <= 5 - q
    int best_h2 = 0;
    for (auto cp : vector<pair<int,int>>{{1,2},{1,3},{1,4},{2,3}}) {
        int p = cp.first, q = cp.second;
        int x0 = (1<<p)-1, y0 = (1<<q)-1;
        int ix0 = x0 - 1, iy0 = y0 - 1;
        uint32_t mN = 0, mT = 0, mI = 0;
        for (int i = 0; i < m; ++i) {
            if (i == ix0 || i == iy0) continue;
            int e = elts[i];
            if (((e & y0) == e) && ((e & x0) != x0) && ((e & x0) != e)) mN |= (1u<<i);
            else if (((e & x0) == x0) && ((e & y0) != y0) && ((e & y0) != e)) mT |= (1u<<i);
            else if (((e & y0) != e) && ((e & x0) != x0) && ((e & x0) != e) && ((e & y0) != y0)) mI |= (1u<<i);
        }
        vector<int> vN, vTI;
        for (int i = 0; i < m; ++i) if ((mN>>i)&1) vN.push_back(i);
        for (int i = 0; i < m; ++i) if (((mT|mI)>>i)&1) vTI.push_back(i);
        auto dfsN = [&](auto&& selfN, int k, uint32_t curN, int wN) -> void {
            if (k == (int)vN.size()) {
                // Need wN + W >= best + 1 = 44 => wN >= 14
                if (wN + W <= best) return;
                uint32_t avTI = mT;
                for (int i = 0; i < m; ++i) if (((mI>>i)&1) && (comp[i]&curN)==0) avTI |= (1u<<i);
                auto dfsTI = [&](auto&& selfTI, uint32_t av, uint32_t curT, int wT, int wI) -> void {
                    int cur = wN + wT + wI;
                    if (cur > best_h2) best_h2 = cur;
                    if (cur > best) { best = cur; cout << "NEW BEST h2=" << best << "\n"; }
                    int rem = 0; uint32_t t = av;
                    while (t) { int i = __builtin_ctz(t); t &= t-1; rem += iw[i]; }
                    if (cur + min(rem, W - wT - wI) <= best) return;
                    if (!av) return;
                    int i = __builtin_ctz(av);
                    uint32_t rest = av ^ (1u<<i);
                    if ((mT>>i)&1) {
                        if (wT + wI + iw[i] <= W && is_fb(curN | curT | (1u<<i)))
                            selfTI(selfTI, rest & ~comp[i], curT | (1u<<i), wT + iw[i], wI);
                    } else {
                        if (wI + iw[i] <= W - wN && wT + wI + iw[i] <= W)
                            selfTI(selfTI, rest & ~comp[i], curT, wT, wI + iw[i]);
                    }
                    selfTI(selfTI, rest, curT, wT, wI);
                };
                dfsTI(dfsTI, avTI, (1u<<iy0), iw[iy0], 0);
                return;
            }
            int idx = vN[k];
            if ((comp[idx] & curN) == 0 && wN + iw[idx] <= W)
                selfN(selfN, k+1, curN | (1u<<idx), wN + iw[idx]);
            selfN(selfN, k+1, curN, wN);
        };
        dfsN(dfsN, 0, (1u<<ix0), iw[ix0]);
    }
    cout << "h2 done, best_h2=" << best_h2 << " (best=" << best << ")\n";

    // 2. Height >= 3: (a, b) in {(1,3), (1,4)}
    for (auto cp : vector<pair<int,int>>{{1,3},{1,4}}) {
        int a = cp.first, b = cp.second;
        int A = (1<<a)-1, B = (1<<b)-1;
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
        int best_ab = 0;
        // Branch N (must contain A={1}), then M (nonempty), then T+I!
        int iA = A - 1;
        vector<int> vN2;
        for (int i : vN) if (i != iA && (comp[i] & (1u<<iA)) == 0) vN2.push_back(i);
        auto dfsN = [&](auto&& selfN, int k, uint32_t curN, int wN) -> void {
            if (k == (int)vN2.size()) {
                uint32_t okI0 = 0;
                for (int zi : vI) if ((comp[zi] & curN) == 0) okI0 |= (1u<<zi);
                auto dfsM = [&](auto&& selfM, int km, uint32_t curM, int wM, uint32_t Iav) -> void {
                    if (km == (int)vM.size()) {
                        if (!curM) return;
                        if (wN + wM + W <= best) return;
                        uint32_t avTI = Iav;
                        for (int ti : vT) if (is_fb(curN | curM | (1u<<ti))) avTI |= (1u<<ti);
                        auto dfsTI = [&](auto&& selfTI, uint32_t av, uint32_t curT, int wT, int wI) -> void {
                            int cur = wN + wM + wT + wI;
                            if (cur > best_ab) best_ab = cur;
                            if (cur > best) { best = cur; cout << "NEW BEST ("<<a<<","<<b<<")=" << best << "\n"; }
                            int rem = 0; uint32_t t = av;
                            while (t) { int i = __builtin_ctz(t); t &= t-1; rem += iw[i]; }
                            if (cur + min(rem, W - wT - wI) <= best) return;
                            if (!av) return;
                            int i = __builtin_ctz(av);
                            uint32_t rest = av ^ (1u<<i);
                            bool isT = (Iav >> i) == 0 ? true : (((Iav >> i) & 1) == 0);
                            if (isT) {
                                if (wT + wI + iw[i] <= W && is_fb(curN | curM | curT | (1u<<i)))
                                    selfTI(selfTI, rest & ~comp[i], curT | (1u<<i), wT + iw[i], wI);
                            } else {
                                if (wI + iw[i] <= W - wN && wT + wI + iw[i] <= W)
                                    selfTI(selfTI, rest & ~comp[i], curT, wT, wI + iw[i]);
                            }
                            selfTI(selfTI, rest, curT, wT, wI);
                        };
                        dfsTI(dfsTI, avTI, 0, 0, 0);
                        return;
                    }
                    int remM = 0; for (int j = km; j < (int)vM.size(); ++j) remM += iw[vM[j]];
                    if (wN + wM + remM + W <= best) return;
                    int mi = vM[km];
                    if (is_fb(curN | curM | (1u<<mi)))
                        selfM(selfM, km+1, curM | (1u<<mi), wM + iw[mi], Iav & ~comp[mi]);
                    selfM(selfM, km+1, curM, wM, Iav);
                };
                dfsM(dfsM, 0, 0, 0, okI0);
                return;
            }
            int idx = vN2[k];
            if ((comp[idx] & curN) == 0 && wN + iw[idx] <= W)
                selfN(selfN, k+1, curN | (1u<<idx), wN + iw[idx]);
            selfN(selfN, k+1, curN, wN);
        };
        dfsN(dfsN, 0, (1u<<iA), iw[iA]);
        cout << "ab (" << a << "," << b << ") done, best_ab=" << best_ab << " (best=" << best << ")\n";
    }
    cout << "EXACT maxM in ({1},[6]) with w_7 = " << best << "\n";
    return 0;
}
