# Searches at `lambda_7(M_2) = 148/105` and the `R_4^*(B | M_2) >= 7` certificate

Author: Jarett Dunn (`@staccoverflow`)

## Verification scope

The root gate runs all seven C++ programs here, both full orbit ranges, the B6 CNF generation, SAT solve, coloring check and B7 coloring search. It verifies the finite outputs against the reviewed contract. The threshold programs prune by the specified target. Their subthreshold scores are visited values. The endpoint bounds below and the completeness of the strict-interior reduction require separate mathematical justification. These searches alone do not establish optimality at `148/105`. The independent [Lean proof](../R4Exact/R4Theorem.lean) uses the upper bound `157/105` to prove `R_4^*(B | M_2) = 7` unconditionally.

## Summary

1. **Target `lambda_7(M_2) = 148/105 = M_7`** (C++17 branch-and-bound via Fishburn interval-order decomposition):
   - Witness `w7 = {{1}, {1,2}, {1,2,3}} u L_4 u {{1,2,3,4,5}, {1,2,3,4,5,6}}` (`|F| = 40`, `hist = [1, 1, 1, 35, 1, 1]`) achieves exact Lubell weight `148/105 = M_7 = 1 + 2/7 + 2/21 + 1/35`.
   - Height 1 (antichain): `<= 105/105` by LYM.
   - Height 2 (`count_orbits_n7.cpp`, `h2_exact7.cpp`): 4 cases `(1,2)=30, (2,3)=20, (2,4)=35, (3,4)=18` pruned by exact `max_wN < 44`; remaining 5 cases `(1,3)=78, (1,4)=93, (1,5)=110, (1,6)=120, (2,5)=70`, 0 hits `>= 149`.
   - Height `>= 3` (`ab_exact7.cpp`, `NEED = 149`): `(1,3)=95, (2,4)=93, (1,4)=125, (2,5)=123, (1,5)=128`, 0 hits `>= 149`.
   - Boundary cases where `A_1` or `B_1` lies in `M` rather than `N` or `T`: reported bounds strictly `< 149` outside this replay: `(1,3) B_1 in M <= 133`, `(1,4) B_1 in M <= 141`, `(1,5) B_1 in M <= 124`, `(2,5) B_1/A_1 in M <= 136`, `(2,4) A_1 in M <= 148` (all `/105`).
   - Final case `(1,6)`: `exact_maxM_b5w7.cpp` reports `MAXM = 43` in `({1}, [6])`; LYM on `{7} + 2^{2..6}` proves `MAXI = 30`; complement + `swap(1,7)` anti-automorphism gives WLOG `w(N) >= w(T)`; `S_5` reduces `N'` to 209 orbits. `ab16_exact7.cpp` (`NEED = 149`) gives 0 hits (`4,727` nodes); sanity check `ab16_sanity148.cpp` (`NEED = 148`) reproduces `max_seen = 148, h148 = 60` in orbit 182 (`wN=45, wT=30, wM=43, wI=30`).
   - `count_orbits_n7.cpp` counts 7,579 antichains of nonempty proper subsets of a five-element set, in 208 orbits. The two range drivers also admit the full five-element set in the lower candidates, giving 209 orbits.

2. **Ramsey bounds**
   - Lower bound `R_4^*(B | M_2) >= 7`: **unconditional and Lean 4.37.1 certified** in `../R4StarLowerCert.lean` (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only). Explicit 4-coloring of `B_6` (`r4_b6/coloring_cadical195.json`, found by `cadical195` in 28 conflicts, 0.742s) verified to have 0 monochromatic induced `2C_2` across all `44,250` induced `2C_2` (`r4_b6/verify_r4_b6.cpp`).
     - Color 0: `|F|=15, hist=[1, 12, 1, 0, 1], weight=71/60`.
     - Color 1: `|F|=20, hist=[1, 1, 17, 0, 1], weight=5/4`.
     - Color 2: `|F|=17, hist=[1, 1, 1, 14, 0], weight=73/60`.
     - Color 3: `|F|=10, hist=[3, 1, 1, 1, 4], weight=27/20`.
   - Upper bound `R_4^*(B | M_2) <= 7` follows in Lean from `4 * 157 = 628 < 630`, where 630 is the total weight of `B_7` scaled by 105.

## Reproduction

Use `python3 -I -B ci/verify.py` at the repository root for the full gate. Run the following individual commands in a separate working copy to avoid leaving unlisted binaries.

```bash
lean -DautoImplicit=false ../R4StarLowerCert.lean
clang++ -O3 -std=c++17 exact_maxM_b5w7.cpp -o exact_maxM_b5w7 && ./exact_maxM_b5w7
clang++ -O3 -std=c++17 count_orbits_n7.cpp -o count_orbits_n7 && ./count_orbits_n7
clang++ -O3 -std=c++17 h2_exact7.cpp -o h2_exact7 && ./h2_exact7
clang++ -O3 -std=c++17 ab_exact7.cpp -o ab_exact7 && ./ab_exact7
clang++ -O3 -std=c++17 ab16_exact7.cpp -o ab16_exact7 && ./ab16_exact7 0 209
clang++ -O3 -std=c++17 ab16_sanity148.cpp -o ab16_sanity148 && ./ab16_sanity148 0 209
cd r4_b6 && clang++ -O3 -std=c++17 verify_r4_b6.cpp -o verify_r4_b6 && ./verify_r4_b6
```
