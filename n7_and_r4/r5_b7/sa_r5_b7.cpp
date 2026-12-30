// Fast SA search for an induced-2C_2-free 5-coloring of B_7 (126 elements).
// Uses Fishburn violation count (number of unordered pairs (x, y) in same color
// whose nonempty strict upsets U(x), U(y) are incomparable under inclusion).
// 0 violations <=> 0 monochromatic induced 2C_2 <=> R_5^*(B | M_2) >= 8!
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
using u128 = unsigned __int128;

static inline u128 bit128(int i) { return ((u128)1) << i; }
static inline int ctz128(u128 x) {
    uint64_t lo = (uint64_t)x;
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(x >> 64));
}

static u128 sup[126];
static int elts[126];

static int class_violations(u128 mask) {
    u128 ups[126];
    int nu = 0;
    u128 t = mask;
    while (t) {
        int i = ctz128(t); t &= t - 1;
        u128 u = sup[i] & mask;
        if (u) ups[nu++] = u;
    }
    int v = 0;
    for (int i = 0; i < nu; ++i)
        for (int j = i + 1; j < nu; ++j) {
            u128 a = ups[i], b = ups[j];
            u128 ab = a & b;
            if (ab != a && ab != b) v++;
        }
    return v;
}

int main(int argc, char** argv) {
    const int m = 126, K = (argc > 1) ? stoi(argv[1]) : 5;
    if (argc > 3 || K < 2 || K > 16 || (argc > 1 && to_string(K) != argv[1])) {
        cerr << "Usage: sa_r5_b7 [colors 2..16 [output.json]]\n";
        return 2;
    }
    for (int i = 0; i < m; ++i) elts[i] = i + 1;
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            if (i != j && (elts[i] & elts[j]) == elts[i]) sup[i] |= bit128(j);

    mt19937_64 rng(2026122905ULL + K * 997);
    int best_all = 1e9;

    for (int trial = 0; trial < 80; ++trial) {
        int col[126];
        u128 cmask[16]{};
        int cviol[16]{};
        // Smart level-seeded init:
        //   L_2 -> 0, L_3 -> 1, L_4 -> 2, L_5 -> 3, L_1/L_6 -> random/4
        for (int i = 0; i < m; ++i) {
            int r = __builtin_popcount(elts[i]);
            int c;
            if (K == 5 && r >= 2 && r <= 5) c = r - 2;
            else if (K == 5) c = 4;
            else c = rng() % K;
            if (trial % 2 == 1 && rng() % 8 == 0) c = rng() % K;
            col[i] = c;
            cmask[c] |= bit128(i);
        }
        int totv = 0;
        for (int c = 0; c < K; ++c) { cviol[c] = class_violations(cmask[c]); totv += cviol[c]; }
        int best_t = totv;

        int max_steps = 80000;
        for (int step = 0; step < max_steps; ++step) {
            if (totv == 0) break;
            double T = 3.0 * pow(0.02, (double)step / max_steps);
            // Pick a random element (bias toward elements in violating colors)
            int idx = rng() % m;
            if (rng() % 10 < 7) {
                for (int tries = 0; tries < 8; ++tries) {
                    int cand = rng() % m;
                    if (cviol[col[cand]] > 0) { idx = cand; break; }
                }
            }
            int oc = col[idx];
            int nc = rng() % (K - 1);
            if (nc >= oc) nc++;
            u128 bit = bit128(idx);
            int nv_old = class_violations(cmask[oc] ^ bit);
            int nv_new = class_violations(cmask[nc] | bit);
            int delta = (nv_old + nv_new) - (cviol[oc] + cviol[nc]);
            if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / T)) {
                cmask[oc] ^= bit;
                cmask[nc] |= bit;
                cviol[oc] = nv_old;
                cviol[nc] = nv_new;
                col[idx] = nc;
                totv += delta;
                if (totv < best_t) best_t = totv;
                if (totv < best_all) {
                    best_all = totv;
                    cout << "trial=" << trial << " step=" << step << " NEW BEST viol=" << totv << "\n" << flush;
                }
            }
        }
        if (totv == 0) {
            string outp = argc == 3 ? argv[2] : "coloring_k" + to_string(K) + ".json";
            ofstream out(outp);
            out << "{";
            for (int i = 0; i < m; ++i) {
                if (i) out << ", ";
                out << "\"" << (i + 1) << "\": " << col[i];
            }
            out << "}\n";
            out.close();
            if (!out) return 1;
            cout << "FOUND ZERO-VIOLATION " << K << "-COLORING OF B_7! Wrote " << outp << "\n";
            return 0;
        }
    }
    cout << "SA DONE: best_viol=" << best_all << "\n";
    return 1;
}
