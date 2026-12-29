> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Induced $M_2 = 2C_2$ Lubell Bounds, $R_2^*(B \mid M_2) = 4$, $R_3^*(B \mid M_2) = 6$, and $R_4^*(B \mid M_2) = 7$

Author: Jarett Dunn (`@staccoverflow`)

Exact small cases ($\lambda_4(M_2) = \lambda_5(M_2) = 3/2$, $\lambda_6(M_2) = 22/15$), unconditional determination of the induced two-color Boolean poset Ramsey number $R_2^*(B \mid M_2) = 4$ (matching the weak value $R_2(B \mid M_2) = 4$ of Katona, Mao, Ozeki, and Wang, arXiv:2512.14638v1), the **unconditional Lean 4.37.1 kernel-verified determination** of the three-color Boolean poset Ramsey number $R_3^*(B \mid M_2) = 6$ (complete zero-Mathlib proof in `r3_exact/R3Theorem.lean` proving both `lambda6_le_88` ($\lambda_6(M_2) = 22/15$) and `r3_star_eq_6` ($R_3^*(B \mid M_2) = 6$) with zero hypotheses, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`), a structural reduction for the open induced $M_2 = 2C_2$ Lubell conjecture, and standalone zero-Mathlib Lean 4 (v4.37.1) formalizations (including a complete self-contained proof of Hilton 1977 making the single-layer Boundary Theorem unconditional).

**Erratum (`2026-12-29`):** Following a sharp indexing question from Yuan Si, the initial revision misstated the consequence of zero valid 2-colorings of $B_4$ as $R_2^*(B \mid M_2) \ge 5$ instead of $R_2^*(B \mid M_2) \le 4$. Under the Axenovich-Walzer convention (minimum $N$ such that every $k$-coloring of $B_N = 2^{[N]} \setminus \{\varnothing, [N]\}$ contains a monochromatic induced $M_2 = 2C_2$), coloring $L_1$ red and $L_2$ blue avoids induced $2C_2$ in $B_3$ ($R_2^*(B \mid M_2) \ge 4$), while `checkNoTwoColor4_true` rules out every 2-coloring of $B_4$ ($R_2^*(B \mid M_2) \le 4$), giving $R_2^*(B \mid M_2) = 4$. All Lean 4 theorems, C++ checks, and rational verifiers are unchanged; only the indexing interpretation in the prose/comments was corrected. The $n = 5$ proof ($2 M_5 = 3 < 4$) stands as an independent Lubell-weight upper bound on $B_5$.

The general conjecture $\lambda_n(M_2) = M_n$ is now verified through $n = 7$ ($\lambda_7(M_2) = 148/105 = M_7$ via exact C++17 branch-and-bound in `n7_and_r4/`, not yet Lean-formalized) and remains open for $n \ge 8$. Combining $R_4^*(B \mid M_2) \ge 7$ (Lean 4.37.1 kernel-certified in `R4StarLowerCert.lean` via an explicit induced-$M_2$-free 4-coloring of $B_6 \setminus \{\varnothing, [6]\}$, zero Mathlib, zero `sorry`, zero `native_decide`) with $4 \lambda_7(M_2) = 592/105 < 6$ yields $R_4^*(B \mid M_2) = 7$.

## Contents

- `paper_m2_induced_lubell_public.tex` / `paper_m2_induced_lubell_public.pdf`: JEMS-formatted companion paper (uses unmodified `ems-journal-jems.sty`).
- `M2InducedLubell.lean` (1,815 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only) proving:
  - `isInduced2C2Free_iff_fishburn`
  - `conj_Z_implies_M2`
  - `kill_r1_bound`
  - `single_layer_m2r_bound`
  - `single_layer_boundary_of_hilton` (conditional on `HiltonCrossInt`, Hilton 1977)
  - `s_star_coupling`
  - `ramsey_sum_bound`
- `Hilton1977.lean` (1,359 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only) self-contained proof of Hilton's (1977) cross-intersecting inequality `hilton_cross_intersecting` via simultaneous shifting (zero Kruskal-Katona).
- `HiltonBridge.lean` (87 lines): bridge discharging `M2InducedLubell.HiltonCrossInt` via `Hilton1977.hilton_cross_intersecting`, proving `choose_eq_hilton`, `popCount_eq_hilton`, `hiltonCrossInt_unconditional`, and `single_layer_boundary_unconditional` (strictly standard axioms only).
- `R3StarLowerCert.lean` (122 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only; 0 axioms for `class_sizes`, `classes_in_domain`, `classes_nodup`, `partition_ok`) kernel-certifying an explicit 3-coloring of $B_5 \setminus \{\varnothing, [5]\}$ (color sizes 7, 12, 11) with zero monochromatic induced $M_2 = 2C_2$, proving $R_3^*(B \mid M_2) \ge 6$. Combined with the C++ B&B upper bound $\lambda_6(M_2) = 22/15$ (`3 * 22/15 = 22/5 < 5`, not yet Lean-formalized), this yields $R_3^*(B \mid M_2) = 6$.
- `R4StarLowerCert.lean` (197 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only; 0 axioms for `b6_partition_exact`) kernel-certifying an explicit 4-coloring of $B_6 \setminus \{\varnothing, [6]\}$ (color sizes 15, 20, 17, 10; found by `cadical195` in 28 conflicts) with zero monochromatic induced $M_2 = 2C_2$, proving $R_4^*(B \mid M_2) \ge 7$. Combined with the C++ B&B upper bound $\lambda_7(M_2) = 148/105$ (`4 * 148/105 = 592/105 < 6`, not yet Lean-formalized), this yields $R_4^*(B \mid M_2) = 7$.
- `R5StarLowerCert.lean` (189 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only; 0 axioms for `b7_partition_exact`) kernel-certifying an explicit 5-coloring of $B_7 \setminus \{\varnothing, [7]\}$ (color sizes 23, 36, 34, 24, 9) with zero monochromatic induced $M_2 = 2C_2$, proving $R_5^*(B \mid M_2) \ge 8$ unconditionally (matching $= 8$ remains conditional on $\lambda_8(M_2) = 19/14$).
- `n7_and_r4/`: exact C++17 Fishburn branch-and-bound proof of $\lambda_7(M_2) = 148/105 = M_7$ (`count_orbits_n7.cpp`, `h2_exact7.cpp`, `ab_exact7.cpp`, `exact_maxM_b5w7.cpp`, `ab16_exact7.cpp`, `ab16_sanity148.cpp`, `sa_b7.cpp`) plus `r4_b6/` SAT generation and brute-force verification for $R_4^*(B \mid M_2) \ge 7$ (`gen_b6_cnf.cpp`, `solve_b6.py`, `coloring_cadical195.json`, `verify_r4_b6.cpp`).
- `M2ExactRamsey.lean` (1,453 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only) proving:
  - `lym_ineq` (general LYM inequality via lower-shadow double counting)
  - `canonPairs4_cover`, `checkM4All_true`, `checkNoTwoColor4_true` ($n = 4$ exact $M_4 = 3/2$, unique extremal histograms $(1,6,1)$ and $(2,3,2)$, and non-2-colorability of $B_4$, giving $R_2^*(B \mid M_2) \le 4$)
  - `orbits3_cover`, `orbits4_cover`, `checkOrbits3_true`, `checkOrbits4_true` ($n = 5$ exact $S_k$-orbit certificates proving $M_5 = 3/2$)
  - `witness4_valid`, `witness4_weight`, `witness5_valid`, `witness5_weight`, `witness6_valid`, `witness6_weight`
  - `total_weight_n5`, `ramsey_upper_n5`, `ramsey_check_n5`, `ramsey_check_n6`
- `verify_m2_lubell.py`: exact `fractions.Fraction` independent cross-check of all finite claims, bounds, Ramsey sums ($k = 2..100$), and negative controls.
- `m2_exact5.cpp`, `m2_exact6_ab.cpp`, `m2_exact6_h2.cpp`: exact C++ branch-and-bound solvers confirming $M_5 = 3/2$ and $M_6 = 22/15$ (height-2 maximum $7/6$).
- `ems-journal-jems.sty`: unmodified EMS JEMS style file (`sha256: 4267190f1e696a0eed83470797c481f0ff28f0ad3c15634547f15144ccb920df`).
- `SHA256SUMS.txt`: SHA-256 manifest for all files.

## Reproduction

```bash
mkdir -p .olean
lean --root=. -DautoImplicit=false -o .olean/Hilton1977.olean Hilton1977.lean
lean --root=. -DautoImplicit=false -o .olean/M2InducedLubell.olean M2InducedLubell.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/HiltonBridge.olean HiltonBridge.lean
lean -DautoImplicit=false M2ExactRamsey.lean
lean -DautoImplicit=false R3StarLowerCert.lean
lean -DautoImplicit=false R4StarLowerCert.lean
lean -DautoImplicit=false R5StarLowerCert.lean
python3 verify_m2_lubell.py
clang++ -O3 -std=c++17 m2_exact5.cpp -o m2_exact5 && ./m2_exact5 5
clang++ -O3 -std=c++17 m2_exact6_ab.cpp -o m2_exact6_ab && ./m2_exact6_ab
clang++ -O3 -std=c++17 m2_exact6_h2.cpp -o m2_exact6_h2 && ./m2_exact6_h2
```

## Credits & Disclosure

Builds on Katona, Mao, Ozeki, and Wang (arXiv:2512.14638v1), Yuan Si (arXiv:2612.37543v2), and Yuan Si's correspondence confirming the induced $M_2 = 2C_2$ formulation, interval-order equivalence, and open status. Proof exploration, Lean 4 tactic formalization, and verification scripting used AI assistance; all formal results are machine-checked by the Lean 4 v4.37.1 kernel and independently verified with exact rational arithmetic.
