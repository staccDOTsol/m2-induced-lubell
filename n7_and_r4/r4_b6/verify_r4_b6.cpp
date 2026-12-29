// Independent C++17 brute-force 4-tuple verifier for B_6 4-coloring.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
using namespace std;

static bool is_2c2(int a, int b, int c, int d) {
    int p[4] = {a, b, c, d};
    int e = 0, u[4]{}, v[4]{};
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            if (i != j && (p[i] & p[j]) == p[i]) {
                if (e >= 2) return false;
                u[e] = i; v[e] = j; e++;
            }
    if (e != 2) return false;
    int seen = (1 << u[0]) | (1 << v[0]) | (1 << u[1]) | (1 << v[1]);
    return seen == 0b1111;
}

int main() {
    ifstream f("coloring_cadical195.json");
    string s((istreambuf_iterator<char>(f)), istreambuf_iterator<char>());
    int col[63]{};
    for (int i = 0; i < 63; ++i) col[i] = -1;
    // Parse simple {"k": v, ...}
    for (size_t i = 0; i < s.size(); ++i) {
        if (s[i] == '"') {
            size_t j = s.find('"', i + 1);
            int key = stoi(s.substr(i + 1, j - i - 1));
            size_t c = s.find(':', j + 1);
            size_t k = c + 1;
            while (k < s.size() && (s[k] == ' ' || s[k] == '\t')) k++;
            int val = s[k] - '0';
            col[key] = val;
            i = k;
        }
    }
    for (int i = 1; i <= 62; ++i) {
        if (col[i] < 0 || col[i] > 3) { cerr << "BAD COLOR at " << i << "\n"; return 1; }
    }
    long long total_m2 = 0, mono_m2 = 0;
    for (int a = 1; a <= 62; ++a)
        for (int b = a + 1; b <= 62; ++b)
            for (int c = b + 1; c <= 62; ++c)
                for (int d = c + 1; d <= 62; ++d)
                    if (is_2c2(a, b, c, d)) {
                        total_m2++;
                        if (col[a] == col[b] && col[b] == col[c] && col[c] == col[d]) mono_m2++;
                    }
    cout << "B_6 elements: 62\n";
    cout << "Total induced 2C_2: " << total_m2 << "\n";
    cout << "Monochromatic induced 2C_2: " << mono_m2 << "\n";
    if (mono_m2 != 0) return 1;
    cout << "VERIFIED: 0 monochromatic induced 2C_2 in B_6 4-coloring!\n";
    return 0;
}
