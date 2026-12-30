#include <array>
#include <string>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

int main(int argc, char** argv) {
    const int m = 62, K = 4;
    int elts[62];
    for (int i = 0; i < m; ++i) elts[i] = i + 1;
    // Collect all 2-chains (a, b) with a strictly below b
    vector<pair<int,int>> chains;
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            if (i != j && (elts[i] & elts[j]) == elts[i])
                chains.emplace_back(i, j);
    cout << "B_6 elements: " << m << ", 2-chains: " << chains.size() << "\n";

    // Collect all induced 2C_2: pairs of disjoint chains with no cross comparability
    auto comp = [&](int a, int b) {
        return (elts[a] & elts[b]) == elts[a] || (elts[a] & elts[b]) == elts[b];
    };
    vector<array<int,4>> m2s;
    int nc = (int)chains.size();
    for (int i = 0; i < nc; ++i) {
        int a = chains[i].first, b = chains[i].second;
        for (int j = i + 1; j < nc; ++j) {
            int c = chains[j].first, d = chains[j].second;
            if (a == c || a == d || b == c || b == d) continue;
            if (!comp(a, c) && !comp(a, d) && !comp(b, c) && !comp(b, d)) {
                m2s.push_back({a, b, c, d});
            }
        }
    }
    cout << "Induced 2C_2 count in B_6: " << m2s.size() << "\n";
    string out_path = (argc > 1) ? argv[1] : "b6_4col.cnf";
    ofstream out(out_path);
    int nvars = m * K;
    // Clauses:
    //   1) At-least-one color per element: m clauses
    //   2) At-most-one color per element: m * C(K,2) clauses
    //   3) For each induced 2C_2 and each color c in 0..K-1: forbid all 4 having color c
    //   4) Optional symmetry breaking: fix {1} to color 0!
    long long nclauses = m + m * (K * (K - 1) / 2) + (long long)m2s.size() * K + 1;
    out << "p cnf " << nvars << " " << nclauses << "\n";
    auto var = [&](int i, int c) { return i * K + c + 1; };
    for (int i = 0; i < m; ++i) {
        for (int c = 0; c < K; ++c) out << var(i, c) << " ";
        out << "0\n";
        for (int c1 = 0; c1 < K; ++c1)
            for (int c2 = c1 + 1; c2 < K; ++c2)
                out << -var(i, c1) << " " << -var(i, c2) << " 0\n";
    }
    for (auto& q : m2s) {
        for (int c = 0; c < K; ++c) {
            out << -var(q[0], c) << " " << -var(q[1], c) << " "
                << -var(q[2], c) << " " << -var(q[3], c) << " 0\n";
        }
    }
    // Fix {1} (idx 0) to color 0
    out << var(0, 0) << " 0\n";
    out.close();
    if (!out) return 1;
    cout << "Wrote " << out_path << " (" << nvars << " vars, " << nclauses << " clauses)\n";
    return 0;
}
