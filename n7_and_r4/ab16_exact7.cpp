// Exact solver for the final case (a, b) = (1, 6) of lambda_7(M_2) = 148/105!
// Uses:
//   - A_1 = {1} mandatory in N (iw=15), B_1 = [6] mandatory in T (iw=15).
//   - Complement+swap(1,7) symmetry: WLOG w(N) >= w(T)!
//   - S_5 orbits on N' = N \ {{1}} (EXACTLY 209 orbits total: 208 in B_5 + 1 for {{2..6}}!).
//   - Exact maxM = 43 (proven by exact_maxM_b5w7.cpp!).
//   - Dynamic forward-checking on M candidates (removes incompatible m' immediately!).
//   - Dynamic I_avail pruning using exact remaining weight cap W - w(N).
//   - Target NEED = 149 (also logs any hit == 148 as sanity check for the witness [1,1,1,35,1,1]!).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
#include <chrono>
using namespace std;
using u128 = unsigned __int128;

static const int n = 7, m = 126, W = 105, NEED = 149, MAXM = 43, MAXI = 30;
static int elts[126], iw[126];
static u128 sup[126], sub_[126], comp[126];

static int binom(int nn, int kk) {
    int r = 1;
    for (int i = 1; i <= kk; ++i) r = r * (nn - kk + i) / i;
    return r;
}
static inline u128 bit128(int i) { return ((u128)1) << i; }
static inline int ctz128(u128 x) {
    uint64_t lo = (uint64_t)x;
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(x >> 64));
}

// Ultra-fast Fishburn check on N_mask (minimal), M_mask, T_mask (maximal)
// Only elements in N_mask | M_mask can have nonempty strict upsets,
// and strict upsets lie strictly inside M_mask | T_mask.
static inline bool is_fb_NMT(u128 Nmask, u128 Mmask, u128 Tmask) {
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
            pc[nu] = __builtin_popcountll((uint64_t)u) + __builtin_popcountll((uint64_t)(u >> 64));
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

// Fast Fishburn check when adding a single m in M to (N, M, T) —
// we only need to compare upsets of ALL elements in N | M | {m} against M | T | {m},
// so just reuse is_fb_NMT (or optimize later if hot).

// Exact max weight of antichain inside I_av with cap
static int max_ac_I(u128 av, int cap) {
    int best = 0;
    auto dfs = [&](auto&& self, u128 a, int cur) -> void {
        if (cur > best) best = cur;
        if (best >= cap) { best = cap; return; }
        int rem = 0;
        u128 t = a;
        while (t) { int i = ctz128(t); t &= t - 1; rem += iw[i]; }
        if (cur + rem <= best || !a) return;
        int i = ctz128(a);
        u128 rest = a ^ bit128(i);
        self(self, rest & ~comp[i], cur + iw[i]);
        if (best >= cap) return;
        self(self, rest, cur);
    };
    dfs(dfs, av, 0);
    return best;
}

// Note: M has 30 elements, T' has 31 elements, N' has 31 elements, I has 32 elements.
static int vM[30], vT[31], vN[31], vI[32];
static u128 vM_comp_I[30];
static int iwM[30], iwT[31], iwN[31], iwI[32];

int main(int argc, char** argv) {
    int lo = (argc > 1) ? stoi(argv[1]) : 0;
    int hi = (argc > 2) ? stoi(argv[2]) : 209;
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

    const int iA = 0;           // {1}
    const int iB = 63 - 1;      // [6] = 0b0111111 = 63, idx 62
    int nM = 0, nT = 0, nN = 0, nI = 0;
    for (int i = 0; i < m; ++i) {
        if (i == iA || i == iB) continue;
        int e = elts[i];
        bool has1 = (e & 1) != 0;
        bool has7 = (e & 64) != 0;
        if (has1 && !has7) vM[nM++] = i;
        else if (has1 && has7) vT[nT++] = i;
        else if (!has1 && !has7) vN[nN++] = i;
        else vI[nI++] = i;
    }
    // Sort vM descending by weight (5s first, then 3s)
    sort(vM, vM + nM, [&](int a, int b) { return iw[a] > iw[b]; });
    // Sort vT descending by weight
    sort(vT, vT + nT, [&](int a, int b) { return iw[a] > iw[b]; });
    // Sort vI descending by weight
    sort(vI, vI + nI, [&](int a, int b) { return iw[a] > iw[b]; });
    for (int i = 0; i < nM; ++i) iwM[i] = iw[vM[i]];
    for (int i = 0; i < nT; ++i) iwT[i] = iw[vT[i]];
    for (int i = 0; i < nN; ++i) iwN[i] = iw[vN[i]];
    for (int i = 0; i < nI; ++i) iwI[i] = iw[vI[i]];

    // Precompute S_5 permutations on vN (bits 1..5, i.e., ground elements {2..6})
    int perm5[120][5];
    {
        int p[5] = {0,1,2,3,4}, idx = 0;
        do { for (int i = 0; i < 5; ++i) perm5[idx][i] = p[i]; idx++; } while (next_permutation(p, p + 5));
    }
    int mapN[120][31];
    for (int pi = 0; pi < 120; ++pi)
        for (int a = 0; a < nN; ++a) {
            int e = elts[vN[a]], ne = 0;
            for (int b = 0; b < 5; ++b) if ((e >> (b + 1)) & 1) ne |= (1 << (perm5[pi][b] + 1));
            int ni = int(find(vN, vN + nN, ne - 1) - vN);
            mapN[pi][a] = ni;
        }
    uint32_t cN[31]{};
    for (int a = 0; a < nN; ++a)
        for (int b = 0; b < nN; ++b)
            if (a != b && ((comp[vN[a]] >> vN[b]) & 1)) cN[a] |= (1u << b);

    auto canonN = [&](uint32_t mask) {
        uint32_t best = mask;
        for (int pi = 0; pi < 120; ++pi) {
            uint32_t nm = 0, t = mask;
            while (t) { int i = __builtin_ctz(t); t &= t - 1; nm |= (1u << mapN[pi][i]); }
            if (nm < best) best = nm;
        }
        return best;
    };

    // Generate all S_5 orbits of N'
    set<uint32_t> seen;
    vector<pair<uint32_t, int>> orbits;
    auto genN = [&](auto&& self, uint32_t avail, uint32_t cur, int w) -> void {
        uint32_t c = canonN(cur);
        if (seen.insert(c).second) orbits.emplace_back(c, w + iw[iA]);
        if (!avail) return;
        int i = __builtin_ctz(avail);
        uint32_t rest = avail ^ (1u << i);
        if (w + iw[iA] + iwN[i] <= W) self(self, rest & ~cN[i], cur | (1u << i), w + iwN[i]);
        self(self, rest, cur, w);
    };
    genN(genN, (1u << nN) - 1, 0, 0);
    // Sort orbits by weight ascending so we hit small ones first
    sort(orbits.begin(), orbits.end(), [](auto& a, auto& b) {
        if (a.second != b.second) return a.second < b.second;
        return a.first < b.first;
    });

    if (lo == 0 && hi >= (int)orbits.size()) {
        cout << "Total N' orbits: " << orbits.size() << " (nM=" << nM << " nT=" << nT << " nI=" << nI << ")\n" << flush;
    }
    hi = min(hi, (int)orbits.size());

    // Precompute compatibility masks inside T' (index 0..30) and M (index 0..29)
    uint32_t T_comp[31]{};
    for (int a = 0; a < nT; ++a)
        for (int b = 0; b < nT; ++b)
            if (a != b && ((comp[vT[a]] >> vT[b]) & 1)) T_comp[a] |= (1u << b);

    // Precompute mask of I elements killed by each M[i] and T[i]
    uint32_t M_kill_I[30]{}, T_kill_I[31]{};
    for (int a = 0; a < nM; ++a)
        for (int z = 0; z < nI; ++z)
            if ((comp[vM[a]] >> vI[z]) & 1) M_kill_I[a] |= (1u << z);
    for (int a = 0; a < nT; ++a)
        for (int z = 0; z < nI; ++z)
            if ((comp[vT[a]] >> vI[z]) & 1) T_kill_I[a] |= (1u << z);

    // Precompute I local comp mask
    u128 I_mask_all = 0;
    for (int z = 0; z < nI; ++z) I_mask_all |= bit128(vI[z]);

    long long total_nodes = 0;
    long long hits_need = 0;
    long long hits_148 = 0;
    int max_seen = 0;

    auto t0 = chrono::steady_clock::now();

    for (int oi = lo; oi < hi; ++oi) {
        uint32_t nm_loc = orbits[oi].first;
        int wN = orbits[oi].second;
        u128 Nm = bit128(iA);
        uint32_t tt = nm_loc;
        while (tt) { int a = __builtin_ctz(tt); tt &= tt - 1; Nm |= bit128(vN[a]); }

        // Precompute compatible T' elements (downset inside N') and T'-T' chain incompatibility
        uint32_t T_down[31]{};
        for (int a = 0; a < nT; ++a) {
            uint32_t dm = 0, t2 = nm_loc;
            while (t2) {
                int b = __builtin_ctz(t2); t2 &= t2 - 1;
                if ((elts[vN[b]] & elts[vT[a]]) == elts[vN[b]]) dm |= (1u << b);
            }
            T_down[a] = dm;
        }
        uint32_t T_incomp[31]{};
        for (int a = 0; a < nT; ++a) {
            T_incomp[a] |= T_comp[a];
            for (int b = 0; b < nT; ++b) if (a != b) {
                uint32_t d1 = T_down[a], d2 = T_down[b];
                if ((d1 & d2) != d1 && (d1 & d2) != d2) T_incomp[a] |= (1u << b);
            }
        }
        // Compute initial I_avail mask (bits 0..31 indexing vI[])
        uint32_t I0 = 0;
        for (int z = 0; z < nI; ++z) if ((comp[vI[z]] & Nm) == 0) I0 |= (1u << z);

        // Max allowed wT: min(W, wN) by complement+swap(1,7) symmetry!
        int max_wT = min(W, wN);
        int maxI_cap = min(MAXI, W - wN); // LYM on {7} + 2^{2..6} proves w(I) <= 30 ALWAYS!
        if (wN + max_wT + MAXM + maxI_cap < NEED) {
            continue;
        }

        long long orb_nodes = 0;
        auto ti_start = chrono::steady_clock::now();

        // Helper to compute exact max weight of I inside Iav with cap maxI_cap
        auto sum_I = [&](uint32_t Iav) -> int {
            int s = 0;
            while (Iav) { int z = __builtin_ctz(Iav); Iav &= Iav - 1; s += iwI[z]; }
            return s;
        };
        auto exact_I = [&](uint32_t Iav) -> int {
            u128 av = 0;
            uint32_t t = Iav;
            while (t) { int z = __builtin_ctz(t); t &= t - 1; av |= bit128(vI[z]); }
            return max_ac_I(av, maxI_cap);
        };

        // Branch on T' (must have wT <= max_wT)
        auto dfsT = [&](auto&& selfT, uint32_t Tav, u128 Tm, int wT, uint32_t Iav) -> void {
            // Strip any T' elements that exceed max_wT
            int remT = 0;
            uint32_t feasT = 0, tt2 = Tav;
            while (tt2) {
                int a = __builtin_ctz(tt2); tt2 &= tt2 - 1;
                if (wT + iwT[a] <= max_wT) { feasT |= (1u << a); remT += iwT[a]; }
            }
            int ubI0 = min(maxI_cap, sum_I(Iav));
            if (wN + min(max_wT, wT + remT) + MAXM + ubI0 < NEED) return;
            // Check M at every leaf of feasT!
            if (!feasT) {
                if (wN + wT + MAXM + ubI0 < NEED) return;
                // Build initial compatible M mask (bits 0..29 indexing vM[])
                uint32_t M0 = 0;
                for (int a = 0; a < nM; ++a)
                    if (is_fb_NMT(Nm, bit128(vM[a]), Tm)) M0 |= (1u << a);

                // Dynamic forward-checking DFS on M!
                auto dfsM = [&](auto&& selfM, uint32_t Mav, u128 Mm, int wM, uint32_t Icur) -> void {
                    orb_nodes++;
                    int ubI = min(maxI_cap, sum_I(Icur));
                    int cur_ub = wN + wT + wM + ubI;
                    if (Mm && cur_ub >= NEED - 1) {
                        int exI = exact_I(Icur);
                        int tot = wN + wT + wM + exI;
                        if (tot > max_seen) max_seen = tot;
                        if (tot == 148) hits_148++;
                        if (tot >= NEED) {
                            hits_need++;
                            cout << "HIT >= " << NEED << " orb=" << oi << " tot=" << tot
                                 << " (wN=" << wN << " wT=" << wT << " wM=" << wM << " wI=" << exI << ")\n" << flush;
                        }
                    }
                    if (!Mav) return;
                    // Sum remaining M weight
                    int remM = 0;
                    uint32_t tm = Mav;
                    while (tm) { int a = __builtin_ctz(tm); tm &= tm - 1; remM += iwM[a]; }
                    if (cur_ub + min(remM, MAXM - wM) < NEED) return;

                    // Pick highest-weight element in Mav
                    int a = __builtin_ctz(Mav);
                    uint32_t rest = Mav ^ (1u << a);
                    // Include a: forward-check remaining M elements!
                    u128 nMm = Mm | bit128(vM[a]);
                    uint32_t nI = Icur & ~M_kill_I[a];
                    int nUbI = min(maxI_cap, sum_I(nI));
                    int nBase = wN + wT + wM + iwM[a] + nUbI;
                    if (nBase + (MAXM - (wM + iwM[a])) >= NEED) {
                        // Filter rest to elements compatible with nMm under (Nm, Tm)
                        uint32_t nRest = 0;
                        uint32_t tr = rest;
                        int nRem = 0;
                        while (tr) {
                            int b = __builtin_ctz(tr); tr &= tr - 1;
                            if (is_fb_NMT(Nm, nMm | bit128(vM[b]), Tm)) {
                                nRest |= (1u << b);
                                nRem += iwM[b];
                            }
                        }
                        if (nBase + min(nRem, MAXM - (wM + iwM[a])) >= NEED)
                            selfM(selfM, nRest, nMm, wM + iwM[a], nI);
                    }
                    // Exclude a
                    selfM(selfM, rest, Mm, wM, Icur);
                };
                dfsM(dfsM, M0, 0, 0, Iav);
                return;
            }
            // Branch on first available feasible T' element
            int a = __builtin_ctz(feasT);
            uint32_t rest = feasT ^ (1u << a);
            uint32_t nI = Iav & ~T_kill_I[a];
            selfT(selfT, rest & ~T_incomp[a], Tm | bit128(vT[a]), wT + iwT[a], nI);
            selfT(selfT, rest, Tm, wT, Iav);
        };
        dfsT(dfsT, (1u << nT) - 1, bit128(iB), iw[iB], I0);
        total_nodes += orb_nodes;
        double sec = chrono::duration<double>(chrono::steady_clock::now() - ti_start).count();
        if (orb_nodes >= 100000 || oi == lo || oi == hi - 1 || (oi % 10 == 0)) {
            cout << "orb " << oi << "/" << orbits.size() << " wN=" << wN
                 << " nodes=" << orb_nodes << " max=" << max_seen
                 << " h148=" << hits_148 << " h149=" << hits_need
                 << " t=" << sec << "s\n" << flush;
        }
    }
    double tot_sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "=== RANGE [" << lo << "," << hi << ") DONE: max_seen=" << max_seen
         << " h148=" << hits_148 << " h149=" << hits_need
         << " nodes=" << total_nodes << " t=" << tot_sec << "s ===\n" << flush;
    return 0;
}
