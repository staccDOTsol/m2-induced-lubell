// Exhaust the two-layer boundary |A| + |Y| <= B_p for the three small pairs.
// Bit x of a family denotes the set whose binary representation is x (n <= 6).
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Family = std::uint64_t;
using Upsets = std::array<Family, 64>;

static bool fishburn(Family f, const Upsets& up) {
    // Every pair of strict upsets in the joint family must be nested.
    for (Family xs = f; xs; xs &= xs - 1) {
        const Family u = up[__builtin_ctzll(xs)] & f;
        if (!u) continue;
        for (Family zs = xs & (xs - 1); zs; zs &= zs - 1) {
            const Family v = up[__builtin_ctzll(zs)] & f;
            if ((u & ~v) && (v & ~u)) return false;
        }
    }
    return true;
}

struct Layer {
    std::uint64_t tested = 0;
    std::vector<Family> valid;
};

static Layer enumerate(Family layer, Family singles, const Upsets& up) {
    Layer result;
    // All submasks, including zero. An induced 2C_2 survives any extension,
    // so an invalid restriction rules out every completion in the other rank.
    for (Family s = layer; ; s = (s - 1) & layer) {
        ++result.tested;
        if (fishburn(singles | s, up)) result.valid.push_back(s);
        if (!s) return result;
    }
}

struct Search {
    std::uint64_t tested = 0;
    std::array<std::uint64_t, 31> hist{};
    int best = -1;
    Family witness = 0;

    void check(Family base, Family left, Family right, const Upsets& up, int bound2) {
        ++tested;
        if (!fishburn(base | left | right, up)) return;
        const int score = __builtin_popcountll(left | right);
        // Also check max(|A|-1,0)+|Y| <= B_p-1 when A is empty.
        if (2 * (score + (left == 0)) > bound2) {
            std::cerr << "Boundary violation A=" << left << " Y=" << right << '\n';
            std::exit(1);
        }
        ++hist[score];
        if (score > best) {
            best = score;
            witness = left | right;
        }
    }

    void report(const char* name) const {
        std::cout << name << " tested=" << tested << " max=" << best << " hist=";
        for (int i = 0; i <= best; ++i) std::cout << (i ? "," : "") << hist[i];
        std::cout << " witness=" << witness << '\n';
    }
};

int main(int argc, char** argv) {
    if (argc != 3 || !((std::string(argv[1]) == "5" && std::string(argv[2]) == "2") ||
                       (std::string(argv[1]) == "6" &&
                        (std::string(argv[2]) == "2" || std::string(argv[2]) == "3")))) {
        std::cerr << "Expected (n,p) = (5,2), (6,2) or (6,3)\n";
        return 2;
    }
    const int n = argv[1][0] - '0', p = argv[2][0] - '0';
    const int size = n * (n - 1) / 2;
    const int bound2 = 2 * (size + 1) - (p - 1) * (n - 1);
    Family singles = 0, lower = 0, upper = 0, prefix = 0;
    Upsets up{};
    // Relabel the p singleton elements to 0,...,p-1. No other symmetry reduction.
    for (int i = 0; i < p; ++i) singles |= Family{1} << (1 << i);
    for (int x = 1; x < (1 << n); ++x) {
        const int t = x & ((1 << p) - 1);
        if ((t & (t + 1)) == 0) prefix |= Family{1} << x;
        if (__builtin_popcount(x) == 2) lower |= Family{1} << x;
        if (__builtin_popcount(x) == n - 2) upper |= Family{1} << x;
        for (int y = x + 1; y < (1 << n); ++y)
            if ((x & y) == x) up[x] |= Family{1} << y;
    }
    const Layer a = enumerate(lower, singles, up);
    const Layer y = enumerate(upper, singles, up);
    Search joint, ferrers;
    for (Family left : a.valid) {
        for (Family right : y.valid) {
            joint.check(singles, left, right, up, bound2);
            // Ordering the singleton upsets by decreasing inclusion forces
            // every intersection with [p] to be a prefix. All such submasks
            // pass either single-rank test. Check even the relaxation that
            // only requires nesting between ranks 2 and n-2 (X ⊂ Y iff
            // X is disjoint from the complement of Y).
            if (((left | right) & ~prefix) == 0)
                ferrers.check(0, left, right, up, bound2);
        }
    }
    const int bits = __builtin_popcountll(prefix & (lower | upper));
    if (a.tested != (Family{1} << size) || y.tested != (Family{1} << size) ||
        joint.tested != a.valid.size() * y.valid.size() ||
        ferrers.tested != (Family{1} << bits) || joint.best <= 0 ||
        ferrers.best < joint.best || joint.hist[0] != 1 || ferrers.hist[0] != 1) {
        std::cerr << "Incomplete pair search\n";
        return 1;
    }
    std::cout << "n=" << n << " p=" << p << " 2B=" << bound2
              << " A=" << a.valid.size() << "/" << a.tested
              << " Y=" << y.valid.size() << "/" << y.tested << '\n';
    joint.report("joint");
    ferrers.report("ferrers");
    return 0;
}
