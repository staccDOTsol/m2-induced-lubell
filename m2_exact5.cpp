// Exact branch-and-bound for induced 2C_2-free maximum Lubell weight on n = 4, 5!
// Uses our Fishburn structural decomposition:
//   If F != max(F), let U_1 = smallest nonempty strict upset in F, pick maximal M_1 in U_1 (|M_1|=k in 2..n-1).
//   Then H = F \ max(F) <= P(M_1) \ {empty, M_1}, and {D(y) : y in max(F)} is a chain respecting U_H(x)!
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

int main(int argc, char** argv) {
    if (argc > 2 || (argc == 2 && string(argv[1]) != "4" && string(argv[1]) != "5")) {
        cerr << "Expected n = 4 or 5\n";
        return 2;
    }
    const int n = argc == 2 ? argv[1][0] - '0' : 5;
    int m = (1 << n) - 2;
    vector<uint16_t> elts(m);
    for (int i = 0; i < m; ++i) elts[i] = (uint16_t)(i + 1);
    int64_t W = 1;
    for (int k = 1; k < n; ++k) W = lcm(W, binom(n, k));
    vector<int64_t> iw(m);
    for (int i = 0; i < m; ++i) iw[i] = W / binom(n, __builtin_popcount(elts[i]));
    int64_t lam = 2 * W;
    for (int k = 1; k < n; ++k) lam += W / binom(n, k);
    int64_t target = lam - W - W / binom(n, n / 2);

    cout << "n=" << n << " m=" << m << " W=" << W << " target=" << target << " (" << (double)target / W << ")\n" << flush;

    int64_t best_found = 0;
    int64_t eq_hits = 0;
    vector<vector<int>> eq_hists;

    for (int k = 2; k <= n - 1; ++k) {
        uint16_t M1 = (uint16_t)((1 << k) - 1);
        int64_t wM1 = W / binom(n, k);
        vector<uint16_t> hp;
        vector<int64_t> hw;
        for (int i = 0; i < m; ++i)
            if (elts[i] < M1 && (elts[i] & M1) == elts[i]) { hp.push_back(elts[i]); hw.push_back(iw[i]); }
        int nh = (int)hp.size();
        vector<uint16_t> ap;
        vector<int64_t> aw;
        for (int i = 0; i < m; ++i)
            if ((elts[i] & M1) != elts[i] && (elts[i] & M1) != M1) { ap.push_back(elts[i]); aw.push_back(iw[i]); }
        int na = (int)ap.size();
        vector<uint32_t> Dy(na, 0);
        for (int j = 0; j < na; ++j)
            for (int i = 0; i < nh; ++i)
                if ((hp[i] & ap[j]) == hp[i]) Dy[j] |= (1u << i);
        vector<uint32_t> acomp(na, 0);
        for (int j1 = 0; j1 < na; ++j1)
            for (int j2 = 0; j2 < na; ++j2)
                if (j1 != j2 && (((ap[j1] & ap[j2]) == ap[j1]) || ((ap[j1] & ap[j2]) == ap[j2])))
                    acomp[j1] |= (1u << j2);
        uint32_t h_sup[16]{};
        for (int i = 0; i < nh; ++i)
            for (int j = 0; j < nh; ++j)
                if (i != j && (hp[i] & hp[j]) == hp[i]) h_sup[i] |= (1u << j);

        int64_t h_tested = 0, h_kept = 0;
        auto max_A = [&](uint32_t hmask, int64_t wH, int64_t need) {
            int hidx[16], nhx = 0;
            uint32_t hups[16];
            for (int i = 0; i < nh; ++i) if ((hmask >> i) & 1) {
                hidx[nhx] = i;
                hups[nhx] = h_sup[i] & hmask;
                nhx++;
            }
            uint32_t req_if[16]{};
            for (int a = 0; a < nhx; ++a)
                for (int b = a + 1; b < nhx; ++b) {
                    uint32_t ua = hups[a], ub = hups[b];
                    if ((ua & ub) != ua && (ua & ub) != ub) return;
                    if (ua != ub) {
                        if ((ua & ub) == ub) req_if[hidx[b]] |= (1u << hidx[a]);
                        else req_if[hidx[a]] |= (1u << hidx[b]);
                    }
                }
            int cand[32], nc = 0;
            uint32_t cdy[32];
            int64_t cw[32];
            int64_t rem_w = 0;
            for (int j = 0; j < na; ++j) {
                uint32_t d = Dy[j] & hmask;
                bool ok = true;
                uint32_t tmp = d;
                while (tmp) {
                    int xi = __builtin_ctz(tmp); tmp &= tmp - 1;
                    if ((req_if[xi] & d) != req_if[xi]) { ok = false; break; }
                }
                if (ok) {
                    cand[nc] = j; cdy[nc] = d; cw[nc] = aw[j]; rem_w += aw[j]; nc++;
                }
            }
            if (wH + wM1 + min(rem_w, W - wM1) < need) return;
            h_kept++;
            int corder[32];
            iota(corder, corder + nc, 0);
            stable_sort(corder, corder + nc, [&](int a, int b) { return cw[a] > cw[b]; });
            uint32_t c_ok[32]{};
            for (int a = 0; a < nc; ++a)
                for (int b = 0; b < nc; ++b) {
                    if (a == b) continue;
                    int ja = cand[corder[a]], jb = cand[corder[b]];
                    if ((acomp[ja] >> jb) & 1) continue;
                    uint32_t da = cdy[corder[a]], db = cdy[corder[b]];
                    if ((da & db) != da && (da & db) != db) continue;
                    c_ok[a] |= (1u << b);
                }
            int64_t target_a = need - wH - wM1;
            auto dfs_a = [&](auto&& self, uint32_t avail, int64_t cur, uint32_t chosen) {
                if (cur >= target_a) {
                    int64_t tot = wH + wM1 + cur;
                    if (tot > best_found) best_found = tot;
                    if (tot > target) {
                        cout << "*** EXACT COUNTEREXAMPLE n=" << n << " k=" << k << " tot=" << tot << "/" << W << " (target=" << target << "/" << W << ") ***\n";
                        cout << "  sets:";
                        for (int i = 0; i < nh; ++i) if ((hmask >> i) & 1) cout << " " << hp[i];
                        cout << " " << M1;
                        for (int a = 0; a < nc; ++a) if ((chosen >> a) & 1) cout << " " << ap[cand[corder[a]]];
                        cout << "\n" << flush;
                        exit(1);
                    }
                    if (tot == target) {
                        eq_hits++;
                        vector<int> h(n, 0);
                        for (int i = 0; i < nh; ++i) if ((hmask >> i) & 1) h[__builtin_popcount(hp[i])]++;
                        h[k]++;
                        for (int a = 0; a < nc; ++a) if ((chosen >> a) & 1) h[__builtin_popcount(ap[cand[corder[a]]])]++;
                        if (find(eq_hists.begin(), eq_hists.end(), h) == eq_hists.end()) {
                            eq_hists.push_back(h);
                            cout << "  OPT HIST [";
                            for (int q = 1; q < n; ++q) cout << (q > 1 ? "," : "") << h[q];
                            cout << "]:";
                            for (int i = 0; i < nh; ++i) if ((hmask >> i) & 1) cout << " " << hp[i];
                            cout << " " << M1;
                            for (int a = 0; a < nc; ++a) if ((chosen >> a) & 1) cout << " " << ap[cand[corder[a]]];
                            cout << "\n" << flush;
                        }
                    }
                }
                if (!avail) return;
                int64_t ub = 0;
                uint32_t t = avail;
                while (t) { int a = __builtin_ctz(t); t &= t - 1; ub += cw[corder[a]]; }
                if (cur + ub < target_a) return;
                int a = __builtin_ctz(avail);
                uint32_t rest = avail ^ (1u << a);
                self(self, rest & c_ok[a], cur + cw[corder[a]], chosen | (1u << a));
                self(self, rest, cur, chosen);
            };
            dfs_a(dfs_a, (nc == 32) ? ~0u : ((1u << nc) - 1u), 0, 0);
        };

        for (uint32_t hmask = 1; hmask < (1u << nh); ++hmask) {
            int64_t wH = 0;
            for (int i = 0; i < nh; ++i) if ((hmask >> i) & 1) wH += hw[i];
            if (wH + W < target) continue;
            h_tested++;
            max_A(hmask, wH, target);
        }
        cout << "  k=" << k << ": nh=" << nh << " na=" << na << " h_tested=" << h_tested << " h_kept=" << h_kept << " best=" << best_found << "/" << W << " eq_hits=" << eq_hits << "\n" << flush;
    }
    if (best_found != target || eq_hits == 0) return 1;
    cout << "EXACT RESULT n=" << n << ": MAX = " << best_found << "/" << W << " (target = " << target << "/" << W << "), NO COUNTEREXAMPLE! eq_hits=" << eq_hits << "\n";
    return 0;
}
