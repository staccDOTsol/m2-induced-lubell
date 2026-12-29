#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
#include <cmath>
using namespace std;

// B_7 has 126 non-empty proper subsets. Use 128-bit bitsets!
using u128 = unsigned __int128;

static int binom(int n, int k) {
    int r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
}

static inline int pop128(u128 x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}

static inline int ctz128(u128 x) {
    uint64_t lo = (uint64_t)x;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((uint64_t)(x >> 64));
}

static inline u128 bit128(int i) {
    return ((u128)1) << i;
}

static u128 sup[126], sub_[126];
static int iw[126], elts[126];

static bool is_fishburn(u128 mask) {
    u128 ups[126];
    int pc[126], nu = 0;
    u128 t = mask;
    while (t) {
        int i = ctz128(t);
        t &= t - 1;
        u128 u = sup[i] & mask;
        if (u) {
            int p = pop128(u);
            // Insert into sorted list? Just collect and check/sort
            ups[nu] = u;
            pc[nu] = p;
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

// Fast exact induced-2C_2 check by counting? Fishburn is O(nu^2) worst case, very fast!
int main() {
    const int n = 7, m = 126, W = 105;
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

    // 1. Verify witness [1, 1, 1, 35, 1, 1]
    u128 wit = 0;
    wit |= bit128(0b0000001 - 1);
    wit |= bit128(0b0000011 - 1);
    wit |= bit128(0b0000111 - 1);
    for (int i = 0; i < m; ++i) if (__builtin_popcount(elts[i]) == 4) wit |= bit128(i);
    wit |= bit128(0b0011111 - 1);
    wit |= bit128(0b0111111 - 1);
    int w_wit = 0;
    for (int i = 0; i < m; ++i) if ((wit >> i) & 1) w_wit += iw[i];
    cout << "Witness weight: " << w_wit << "/105, fishburn=" << is_fishburn(wit) << "\n";

    // 2. Quick SA search for any family > 148
    mt19937_64 rng(20261229ULL);
    int global_best = 0;
    u128 global_mask = 0;
    for (int trial = 0; trial < 40; ++trial) {
        u128 cur = 0;
        int curw = 0;
        // Random greedy start
        vector<int> perm(m);
        for (int i = 0; i < m; ++i) perm[i] = i;
        shuffle(perm.begin(), perm.end(), rng);
        for (int idx : perm) {
            u128 nxt = cur | bit128(idx);
            if (is_fishburn(nxt)) {
                cur = nxt;
                curw += iw[idx];
            }
        }
        int best_t = curw;
        for (int step = 0; step < 60000; ++step) {
            double T = 12.0 * pow(0.01, step / 60000.0);
            int mode = rng() % 10;
            if (mode < 6) {
                // Single flip
                int idx = rng() % m;
                if ((cur >> idx) & 1) {
                    double d = -iw[idx];
                    if (uniform_real_distribution<double>(0, 1)(rng) < exp(d / T)) {
                        cur ^= bit128(idx);
                        curw -= iw[idx];
                    }
                } else {
                    u128 nxt = cur | bit128(idx);
                    if (is_fishburn(nxt)) {
                        cur = nxt;
                        curw += iw[idx];
                    }
                }
            } else {
                // Swap: remove 1 element, try adding up to 3 random elements
                if (!cur) continue;
                int rem = rng() % m;
                while (!((cur >> rem) & 1)) rem = rng() % m;
                u128 nxt = cur ^ bit128(rem);
                int nw = curw - iw[rem];
                for (int k = 0; k < 4; ++k) {
                    int add = rng() % m;
                    if (!((nxt >> add) & 1) && is_fishburn(nxt | bit128(add))) {
                        nxt |= bit128(add);
                        nw += iw[add];
                    }
                }
                double d = nw - curw;
                if (d >= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(d / T)) {
                    cur = nxt;
                    curw = nw;
                }
            }
            if (curw > best_t) best_t = curw;
            if (curw > global_best) {
                global_best = curw;
                global_mask = cur;
                int h[6] = {};
                for (int i = 0; i < m; ++i) if ((cur >> i) & 1) h[__builtin_popcount(elts[i]) - 1]++;
                cout << "NEW BEST " << global_best << "/105 hist=["
                     << h[0]<<","<<h[1]<<","<<h[2]<<","<<h[3]<<","<<h[4]<<","<<h[5]<<"]\n" << flush;
            }
        }
    }
    cout << "SA DONE: best=" << global_best << "/105\n";
    // Also check exact max weight of M in ({1}, [6]) with w_7 weights!
    // M has 30 elements: x = (s << 1) | 1 for s in 1..30
    int mel[30], mw[30];
    uint32_t msup[30]{};
    for (int s = 1; s <= 30; ++s) {
        mel[s-1] = (s << 1) | 1;
        mw[s-1] = W / binom(n, __builtin_popcount(mel[s-1]));
    }
    for (int i = 0; i < 30; ++i)
        for (int j = 0; j < 30; ++j)
            if (i != j && (mel[i] & mel[j]) == mel[i]) msup[i] |= (1u << j);
    auto fb30 = [&](uint32_t mask) {
        uint32_t ups[30]; int pc[30], nu = 0;
        uint32_t t = mask;
        while (t) {
            int i = __builtin_ctz(t); t &= t - 1;
            uint32_t u = msup[i] & mask;
            if (u) { ups[nu] = u; pc[nu] = __builtin_popcount(u); nu++; }
        }
        if (nu <= 1) return true;
        int ord[30]; for (int i = 0; i < nu; ++i) ord[i] = i;
        sort(ord, ord + nu, [&](int a, int b){ return pc[a] < pc[b]; });
        for (int i = 0; i + 1 < nu; ++i)
            if ((ups[ord[i]] & ups[ord[i+1]]) != ups[ord[i]]) return false;
        return true;
    };
    int bestM = 0;
    // Note: M is isomorphic to B_5 with weights [5, 3, 3, 5]!
    // Use greedy + quick SA for M (exact B&B comes next)
    for (int trial = 0; trial < 20; ++trial) {
        uint32_t cur = 0; int curw = 0;
        for (int step = 0; step < 50000; ++step) {
            double T = 5.0 * pow(0.01, step / 50000.0);
            int idx = rng() % 30;
            if ((cur >> idx) & 1) {
                if (uniform_real_distribution<double>(0,1)(rng) < exp(-mw[idx]/T)) { cur ^= (1u<<idx); curw -= mw[idx]; }
            } else if (fb30(cur | (1u<<idx))) { cur |= (1u<<idx); curw += mw[idx]; }
            if (curw > bestM) bestM = curw;
        }
    }
    cout << "SA best M in ({1},[6]) with w_7: " << bestM << "/105\n";
    return 0;
}
