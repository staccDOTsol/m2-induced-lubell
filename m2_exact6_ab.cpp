// Exact Fishburn (induced 2C_2-free) maximizer for n = 6, height >= 3, via (A1, B1) interval theorem!
// Theorem: For ANY induced 2C_2-free F with height >= 3 (i.e. M = F \ (min(F) u max(F)) != empty):
//   Let U_1 = smallest nonempty strict upset of F, B_1 = cap U_1 (|B_1| <= n-1).
//   Let D_1 = smallest nonempty strict downset of F, A_1 = cup D_1 (|A_1| >= 1).
//   Then EVERY x in M satisfies A_1 cneq x cneq B_1!
//   Wait: also every x in F \ max(F) satisfies x cneq B_1, and every y in F \ min(F) satisfies A_1 cneq y!
//   Wait: check! Could x in N_0 = min(F) \ max(F) satisfy x cneq B_1?
//     YES, because x is non-maximal so U(x) != empty => U_1 subset U(x) => x subset B_1!
//   And could y in M_0 = max(F) \ min(F) satisfy A_1 cneq y?
//     YES, because y is non-minimal so D(y) != empty => D_1 subset D(y) => A_1 subset y!
//   And iso = min(F) cap max(F) consists of sets incomparable with EVERYTHING else in F!
//   In particular: if z in iso, z cannot be subset of B_1 AND contain A_1? Actually z cannot sit under any y in U_1 or above any x in D_1!
//   By complement symmetry, WLOG |A_1| <= n - |B_1|, so for n = 6:
//     (a, b) in {(1,5), (1,4), (1,3), (2,4)}.
//   For fixed (A_1=[a], B_1=[b]):
//     - M is nonempty subset of {x : [a] cneq x cneq [b]} (size 2^{b-a} - 2)
//     - N_0 (non-max, non-iso, minimal): subset of {x : x cneq [b], not ([a] cneq x)} (actually x != [a] only if D_1 != {[a]}; wait if a=1, [1] MUST be in N_0, else A_1 wouldn't be {1}! Wait: if a=1, D_1 = {{1}} so {1} in F!)
//     - Wait: if a = 1, {1} MUST be in F! If b = 5, [5] MUST be in F!
//     - For a = 2 (i.e. (2,4)), either {1,2} in F (D_1={{1,2}}), OR D_1 contains >= 2 singletons {{1},{2}} (both in F)!
//     - For b = 4 (i.e. (1,4) or (2,4)), either [4] in F (U_1={[4]}), OR U_1 contains >= 2 5-sets {[4]u{5}, [4]u{6}} (both in F)!
//     - For b = 3 (i.e. (1,3)), U_1 is a subset of {y : [3] subset y, |y| >= 4} whose intersection is [3].
//   And ANY z in iso is in max(F) AND min(F), so just keep ALL F \ (N_0 u M u M_0) in iso? No, track compatible elements with Fishburn directly!
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

static int64_t binom(int n, int k) {
    int64_t r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
}

static bool is_fishburn(const uint64_t* sup, uint64_t mask) {
    uint64_t ups[64];
    int pc[64], nu = 0;
    uint64_t t = mask;
    while (t) {
        int i = __builtin_ctzll(t);
        t &= t - 1;
        uint64_t u = sup[i] & mask;
        if (u) {
            ups[nu] = u;
            pc[nu] = __builtin_popcountll(u);
            nu++;
        }
    }
    if (nu <= 1) return true;
    int ord[64];
    for (int i = 0; i < nu; ++i) ord[i] = i;
    sort(ord, ord + nu, [&](int a, int b) { return pc[a] < pc[b]; });
    for (int i = 0; i + 1 < nu; ++i)
        if ((ups[ord[i]] & ups[ord[i + 1]]) != ups[ord[i]]) return false;
    return true;
}

int main(int argc, char** argv) {
    const int n = 6;
    const int m = 62;
    const int W = 60;
    const int TARGET = 88;
    const int NEED = 89;
    int case_filter = (argc > 1) ? stoi(argv[1]) : -1;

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

    // Exact antichain upper bound on a subset mask (using greedy layer bound - ALWAYS sound!
    // Wait: exact max weight antichain? Better: min of sum-of-1-layer? No, antichain <= W = 60!
    // Even better: for ANY subset mask S of induced-2C_2-free F:
    //   Wait, just check exact Fishburn during recursive DFS using:
    //   1. Mandatory sets (must contain A_1 and/or B_1 conditions)
    //   2. For every height >= 3 case (a, b):
    //      - M is nonempty, M subset (A_1, B_1)
    //      - Every element of F outside (A_1, B_1) is either:
    //        (N) proper subset of B_1, NOT containing A_1 -> minimal (no element of F strictly below it)!
    //        (T) proper superset of A_1, NOT contained in B_1 -> maximal (no element of F strictly above it)!
    //        (I) neither subset of B_1 nor superset of A_1 -> isolated (incomparable with ALL of M, and can only compare with N -> T)!
    //        Actually, x in N can be strictly below y in T or y in M or y in I! Wait: if x in N is below z in I, then z in U(x) => U_1 subset U(x) => wait, z doesn't contain A_1, so z can't be in F \ min(F)!!
    //        OH! THAT'S HUGE: z in I is INCOMPARABLE with EVERY element of N (else z wouldn't be minimal)!
    //        So z in I has D(z) = empty AND U(z) = empty? Wait: z in I could have z subset y in T (still z in min(F)), so z in I is in min(F) and NOT in F \ max(F)?? NO!
    //        If z in F \ max(F), then z subset B_1 (contradicting z in I)!
    //        Therefore EVERY z in I is in max(F)!! (i.e. U(z) = empty!)
    //        Similarly, if z in I is in F \ min(F), then A_1 subset z (contradicting z in I)!
    //        Therefore EVERY z in I is in min(F)!! (i.e. D(z) = empty!)
    //        OH! OH! OH! EVERY z in I IS 100% ISOLATED FROM ALL OF F (comp[z] & F == 0)!!
    //   3. Therefore, for fixed (a, b) with A_1 = [a], B_1 = [b]:
    //      - Every non-iso element of F lies in:
    //          M = {x : A_1 cneq x cneq B_1}
    //          N = {x : x subset B_1, not (A_1 cneq x)} (all minimal! NO edge N -> N except x = [a] if needed, wait: x in N with x cneq [b] has x in min(F)!)
    //          T = {y : A_1 subset y, not (y cneq B_1)} (all maximal!)
    //      - Wait: check if x in N can be subset of y in N: NO! Because x in F \ max(F) => x cneq B_1, and y in N \ {B_1} is in min(F) (else A_1 subset y, contradicting y in N)! So N \ {B_1} is an ANTICHAIN (wait: if B_1 is in F, B_1 is in T!), so ALL of N is an antichain, ALL of T is an antichain!
    //      - AND I = {z : not (z subset B_1) and not (A_1 subset z)} is an antichain of COMPLETELY ISOLATED elements (comp[z] & (N u M u T) == 0)!
    //      - WAIT: double-check `I`! Suppose `z in F` has `not (z subset B_1)` AND `not (A_1 subset z)`.
    //        - Since `not (z subset B_1)`, `z` CANNOT be in `F \ max(F)` => `z in max(F)` (`U(z) = empty`)!
    //        - Since `not (A_1 subset z)`, `z` CANNOT be in `F \ min(F)` => `z in min(F)` (`D(z) = empty`)!
    //        - So `z` is 100% isolated (`comp[z] & F == 0`)!
    //      - AND double-check `N` (`x subset B_1` and `not (A_1 cneq x)`):
    //        - If `x = B_1`: `x` is in `T` (contains `A_1` and `not (x cneq B_1)`).
    //        - Otherwise `x cneq B_1` and `not (A_1 cneq x)`. Since `not (A_1 subset x)` (Wait: `x = A_1` has `A_1 subset x`, still `x in min(F)` because any `w cneq A_1` in `F` gives `w in D_1`? No, `A_1 = cup D_1`, so if `w cneq A_1` is in `F`, wait `w` IS in `D_1` if `D(y) = D_1` for some `y` containing `A_1` — so `w` could exist only if `a >= 2`!).
    //        - So for `a = 1`, `x = A_1` IS in `min(F)`, and ALL other `x in N` have `not (A_1 subset x)` so `x in min(F)`! Thus `N` is an antichain!
    //        - By duality, for `b = 5`, `T` is an antichain!
    //      - **AND `w(N u I) <= 60`, `w(T u I) <= 60`!**
    //      - **WAIT A SECOND: `N` and `I` form an antichain (`min(F)`), `T` and `I` form an antichain (`max(F)`), AND `N` is inside `B_1`, `T` contains `A_1`!**

    pair<int, int> cases[4] = {{1, 5}, {1, 4}, {1, 3}, {2, 4}};
    int64_t best_all = 0;

    for (int ci = 0; ci < 4; ++ci) {
        if (case_filter >= 0 && ci != case_filter) continue;
        int a = cases[ci].first, b = cases[ci].second;
        uint16_t A1 = (uint16_t)((1 << a) - 1);
        uint16_t B1 = (uint16_t)((1 << b) - 1);

        // Partition elts into M, N, T, I (note: if a=2, A1 could have elements strictly below it, handled by putting x cneq A1 in N? Keep N = {x : x cneq B1 and not (A1 cneq x)} — wait, if x cneq A1, then x IS in N, and A1 IS in N too, so N might not be an antichain if a=2! Still x in N has x not containing A1 unless x=A1!).
        uint64_t maskM = 0, maskN = 0, maskT = 0, maskI = 0;
        int idxA1 = -1, idxB1 = -1;
        for (int i = 0; i < m; ++i) {
            uint16_t e = elts[i];
            if (e == A1) idxA1 = i;
            if (e == B1) idxB1 = i;
            bool subB = ((e & B1) == e);
            bool supA = ((e & A1) == A1);
            if (subB && supA && e != A1 && e != B1) maskM |= (1ULL << i);
            else if (subB && e != B1) maskN |= (1ULL << i);
            else if (supA && e != A1) maskT |= (1ULL << i);
            else maskI |= (1ULL << i);
        }
        // Check: I = {e : !subB && !supA}, so every z in I is strictly isolated in F!
        // Also remember: if b == 5, B1 MUST be in F! If a == 1, A1 MUST be in F!
        // What about for any (a, b):
        //   First enumerate ALL valid nonempty Fishburn subsets M_cur of maskM!
        //   Count how many there are!
        vector<int> m_elts;
        for (int i = 0; i < m; ++i) if ((maskM >> i) & 1ULL) m_elts.push_back(i);
        vector<pair<uint64_t, int>> validM;
        auto genM = [&](auto&& self, int pos, uint64_t cur, int w) -> void {
            if (pos == (int)m_elts.size()) {
                if (cur != 0) validM.emplace_back(cur, w);
                return;
            }
            self(self, pos + 1, cur, w);
            int idx = m_elts[pos];
            uint64_t nxt = cur | (1ULL << idx);
            if (is_fishburn(sup, nxt))
                self(self, pos + 1, nxt, w + iw[idx]);
        };
        genM(genM, 0, 0, 0);
        // Sort validM by descending weight
        sort(validM.begin(), validM.end(), [](auto& x, auto& y) { return x.second > y.second; });
        int max_wM = validM.empty() ? 0 : validM[0].second;
        cout << "Case (" << a << "," << b << "): |M|=" << m_elts.size() << " validM=" << validM.size()
             << " max_wM=" << max_wM << " |N|=" << __builtin_popcountll(maskN)
             << " |T|=" << __builtin_popcountll(maskT) << " |I|=" << __builtin_popcountll(maskI) << "\n" << flush;

        // WAIT: for (a,b)=(1,5), how big is validM? |M|=14, max_wM=26!
        // Wait: for ANY fixed M_cur, every element z in I is isolated, and every element in N is incomparable to every element in M_cur EXCEPT when it is below M_cur?
        // WAIT: check exact Fishburn constraint when adding N, T, I!
        // Since |N|<=15, |T|<=15, |I|<=15, we can FIRST compute for each (M_cur) the exact max weight of (N u T u I) with NO induced 2C_2!
        // Notice: an element z in I can be added IFF (comp[z] & (N u T)) == 0!
        // Even better: for fixed (a,b)=(1,5), we have idxA1 in N (mandatory!) and idxB1 in T (mandatory!).
        // Check: for any y in T \ {B1}, y = {1, 6} u S_y (S_y != [4]).
        // For any x in N \ {A1}, x = S_x subset [2..5] (S_x != empty).
        // For any z in I, z = {6} u S_z (S_z subset [2..5], can be empty -> {6}).
        // NOTE: z in I is NOT allowed to be comparable to ANY x in N or y in T!
        // So z = {6} u S_z requires:
        //   - no x in N has x subset S_z (since x would be < z!)
        //   - no y in T has S_z subset S_y (since z would be < y!)
        //   WAIT: in particular, if {1,6} in T (S_y = empty), then z = {6} is < {1,6}, forbidden!
        //   Let's check maximum w(T u I u N) using exact DFS with sound antichain upper bound!
        //   Sound UB: for ANY induced-2C_2-free F = M u N u T u I,
        //     w(N u I) <= 60 (since N u I is an antichain for a=1!),
        //     w(T u I) <= 60 (since T u I is an antichain for b=5!).
        //     Even tighter: for any remaining available elements (rN, rT, rI):
        //       Let uI = sum(rI). Then every x in rN u rI is an antichain subset of [n], so w(N u I) <= 60,
        //       and w(T u I) <= 60!
        //       Even tighter: use exact layer-by-layer or Lubell LYM of rN, rT, rI:
        //       Wait: for a=1, b=5, w(N) + w(T) + w(I) + w(M) >= 89, and w(N)+w(I)<=60, w(T)+w(I)<=60
        //       => w(N) + w(T) + 2*w(I) <= 120!
        //       => w(I) <= 120 - (89 - w(M)) = 31 + w(M)!
        //       More usefully, in the DFS: keep `cur_w`, `cur_NI` (if a=1), `cur_TI` (if b=5), `rem_mask`!
        int64_t tested = 0;
        uint64_t base_mand = 0;
        if (a == 1) base_mand |= (1ULL << idxA1);
        if (b == 5) base_mand |= (1ULL << idxB1);
        // Also remember: if b == 4, wait, U_1 subset {y in T : [4] subset y} has |U_1| >= 1,
        //   and if b=3, |U_1| >= 1; if a=2, |D_1| >= 1. (Not pruning them is always sound!)

        // Actually, do a fast recursive solve over validM (ONLY M_cur with w(M_cur) >= 1 and wait —
        // for (a,b)=(1,5), how big is validM? Let's print and run!)
        int64_t max_found = 0;
        for (size_t mi = 0; mi < validM.size(); ++mi) {
            uint64_t mc = validM[mi].first;
            int wm = validM[mi].second;
            // Quick upper bound for (1,5): w(N) + w(T) + w(I) <= 120 (actually 120 - w(I))!
            // If wm + 120 < NEED (impossible). Even better:
            //   For every x in N \ {A1}, x must NOT violate Fishburn with M_cur!
            //   Notice: EVERY element of N is < B1 (when b=5) and EVERY element of M_cur is > A1 (when a=1)!
            //   Check pairwise Fishburn compatibility with base_mand | mc!
            uint64_t fixed = mc | base_mand;
            if (!is_fishburn(sup, fixed)) continue;
            // Build candidate pool from (N u T u I) \ fixed that individually pass Fishburn with fixed
            int cands[64], nc = 0;
            int cw[64];
            uint64_t ccomp[64];
            uint64_t pool = (maskN | maskT | maskI) & ~fixed;
            uint64_t pt = pool;
            while (pt) {
                int x = __builtin_ctzll(pt); pt &= pt - 1;
                if ((a == 1) && ((maskN >> x) & 1ULL) && (comp[x] & (fixed & maskN))) continue;
                if ((b == 5) && ((maskT >> x) & 1ULL) && (comp[x] & (fixed & maskT))) continue;
                if (!is_fishburn(sup, fixed | (1ULL << x))) continue;
                cands[nc] = x;
                cw[nc] = iw[x];
                nc++;
            }
            // Wait: precompute incompatibility! For any z in I, z is incompatible with ALL comp[z]!
            // For a=1, N is an antichain; for b=5, T is an antichain; for any (a,b), I is incompatible with ALL comp[z]!
            // Build `ok_pair[i]` bitmask (which j != i can coexist with i given fixed!)
            uint64_t ok_mask[64]{};
            for (int i = 0; i < nc; ++i) ok_mask[i] = (nc == 64 ? ~0ULL : ((1ULL << nc) - 1ULL)) ^ (1ULL << i);
            for (int i = 0; i < nc; ++i) {
                int xi = cands[i];
                bool iN = (maskN >> xi) & 1ULL, iT = (maskT >> xi) & 1ULL, iI = (maskI >> xi) & 1ULL;
                for (int j = i + 1; j < nc; ++j) {
                    int xj = cands[j];
                    bool jN = (maskN >> xj) & 1ULL, jT = (maskT >> xj) & 1ULL, jI = (maskI >> xj) & 1ULL;
                    bool bad = false;
                    if (a == 1 && iN && jN && ((comp[xi] >> xj) & 1ULL)) bad = true;
                    else if (b == 5 && iT && jT && ((comp[xi] >> xj) & 1ULL)) bad = true;
                    else if ((iI || jI) && ((comp[xi] >> xj) & 1ULL)) bad = true;
                    else if (!is_fishburn(sup, fixed | (1ULL << xi) | (1ULL << xj))) bad = true;
                    if (bad) {
                        ok_mask[i] &= ~(1ULL << j);
                        ok_mask[j] &= ~(1ULL << i);
                    }
                }
            }
            // Order candidates by descending weight, with I last or highest degree first? Descending weight!
            int ord[64];
            iota(ord, ord + nc, 0);
            sort(ord, ord + nc, [&](int u, int v) { return cw[u] > cw[v]; });
            int sc[64], sw[64];
            uint64_t sok[64]{};
            uint64_t sN = 0, sT = 0, sI = 0;
            int inv_ord[64];
            for (int i = 0; i < nc; ++i) inv_ord[ord[i]] = i;
            for (int i = 0; i < nc; ++i) {
                sc[i] = cands[ord[i]];
                sw[i] = cw[ord[i]];
                if ((maskN >> sc[i]) & 1ULL) sN |= (1ULL << i);
                if ((maskT >> sc[i]) & 1ULL) sT |= (1ULL << i);
                if ((maskI >> sc[i]) & 1ULL) sI |= (1ULL << i);
                uint64_t om = ok_mask[ord[i]];
                while (om) { int j = __builtin_ctzll(om); om &= om - 1; sok[i] |= (1ULL << inv_ord[j]); }
            }
            // Compute initial base weight and NI / TI sums
            int base_w = 0, base_NI = 0, base_TI = 0;
            uint64_t ft = fixed;
            while (ft) {
                int x = __builtin_ctzll(ft); ft &= ft - 1;
                base_w += iw[x];
                if (a == 1 && ((maskN >> x) & 1ULL)) base_NI += iw[x];
                if (b == 5 && ((maskT >> x) & 1ULL)) base_TI += iw[x];
            }
            // Also check fast UB:
            auto calc_ub = [&](uint64_t avail, int cur_NI, int cur_TI) -> int {
                int remN = 0, remT = 0, remI = 0;
                uint64_t t = avail;
                while (t) {
                    int i = __builtin_ctzll(t); t &= t - 1;
                    if ((sN >> i) & 1ULL) remN += sw[i];
                    else if ((sT >> i) & 1ULL) remT += sw[i];
                    else remI += sw[i];
                }
                int ubN = (a == 1) ? min(remN + remI, 60 - cur_NI) : (remN + remI);
                int ubT = (b == 5) ? min(remT + remI, 60 - cur_TI) : (remT + remI);
                if (a == 1 && b == 5) {
                    // w(N)+w(T)+w(I) = (w(N)+w(I)) + (w(T)+w(I)) - w(I) <= (60-cur_NI) + (60-cur_TI)
                    return min(remN + remT + remI, (60 - cur_NI) + (60 - cur_TI));
                }
                return remN + remT + remI;
            };
            if (base_w + calc_ub((nc == 64 ? ~0ULL : ((1ULL << nc) - 1ULL)), base_NI, base_TI) < NEED) continue;
            tested++;
            auto dfs = [&](auto&& self, uint64_t avail, uint64_t cur_set, int cur_w, int cur_NI, int cur_TI) -> void {
                if (cur_w > max_found) max_found = cur_w;
                if (cur_w >= NEED) {
                    cout << "*** EXACT COUNTEREXAMPLE n=6 case=(" << a << "," << b << ") w=" << cur_w << "/60! ***\n";
                    cout << "  sets:";
                    uint64_t ft2 = cur_set;
                    while (ft2) { int x = __builtin_ctzll(ft2); ft2 &= ft2 - 1; cout << " " << elts[x]; }
                    cout << "\n" << flush;
                    exit(0);
                }
                if (!avail) return;
                if (cur_w + calc_ub(avail, cur_NI, cur_TI) < NEED) return;
                int i = __builtin_ctzll(avail);
                uint64_t rest = avail ^ (1ULL << i);
                // Branch 1: take i
                int xi = sc[i];
                uint64_t nxt_set = cur_set | (1ULL << xi);
                bool add_NI = (a == 1) && (((maskN | maskI) >> xi) & 1ULL);
                bool add_TI = (b == 5) && (((maskT | maskI) >> xi) & 1ULL);
                int nNI = cur_NI + (add_NI ? sw[i] : 0);
                int nTI = cur_TI + (add_TI ? sw[i] : 0);
                if (nNI <= 60 && nTI <= 60 && is_fishburn(sup, nxt_set)) {
                    self(self, rest & sok[i], nxt_set, cur_w + sw[i], nNI, nTI);
                }
                // Branch 2: skip i
                self(self, rest, cur_set, cur_w, cur_NI, cur_TI);
            };
            dfs(dfs, (nc == 64 ? ~0ULL : ((1ULL << nc) - 1ULL)), fixed, base_w, base_NI, base_TI);
            if (mi % 500 == 0) {
                cout << "  progress ci=" << ci << " mi=" << mi << "/" << validM.size()
                     << " tested=" << tested << " max_found=" << max_found << "/60\n" << flush;
            }
        }
        if (max_found > best_all) best_all = max_found;
        cout << "DONE case (" << a << "," << b << "): tested=" << tested << " max_found=" << max_found << "/60 (NEED=" << NEED << ")\n" << flush;
    }
    cout << "ALL SELECTED HEIGHT>=3 CASES DONE: max_found=" << best_all << "/60 (target=" << TARGET << "/60)\n";
    return 0;
}
