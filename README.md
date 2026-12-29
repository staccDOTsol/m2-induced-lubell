# Induced $M_2 = 2C_2$ Lubell Bounds and $R_2^*(B \mid M_2) = 5$

Author: Jarett Dunn (`@staccoverflow`)

Exact small cases, unconditional separation of the induced two-color Boolean poset Ramsey number $R_2^*(B \mid M_2) = 5$ from the weak value $R_2(B \mid M_2) = 4$ (Katona, Mao, Ozeki, and Wang, arXiv:2512.14638v1), a structural reduction for the open induced $M_2 = 2C_2$ Lubell conjecture, and 3,264 lines of standalone zero-Mathlib Lean 4 (v4.37.1) formalizations.

The general conjecture $\lambda_n(M_2) = M_n$ remains open for $n \ge 7$.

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
- `M2ExactRamsey.lean` (1,449 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only) proving:
  - `lym_ineq` (general LYM inequality via lower-shadow double counting)
  - `canonPairs4_cover`, `checkM4All_true`, `checkNoTwoColor4_true` ($n = 4$ exact $M_4 = 3/2$, unique extremal histograms $(1,6,1)$ and $(2,3,2)$, and non-2-colorability)
  - `orbits3_cover`, `orbits4_cover`, `checkOrbits3_true`, `checkOrbits4_true` ($n = 5$ exact $S_k$-orbit certificates proving $M_5 = 3/2$)
  - `witness4_valid`, `witness4_weight`, `witness5_valid`, `witness5_weight`, `witness6_valid`, `witness6_weight`
  - `total_weight_n5`, `ramsey_upper_n5`, `ramsey_check_n5`, `ramsey_check_n6`
- `verify_m2_lubell.py`: exact `fractions.Fraction` independent cross-check of all finite claims, bounds, Ramsey sums ($k = 2..100$), and negative controls.
- `m2_exact5.cpp`, `m2_exact6_ab.cpp`, `m2_exact6_h2.cpp`: exact C++ branch-and-bound solvers confirming $M_5 = 3/2$ and $M_6 = 22/15$ (height-2 maximum $7/6$).
- `ems-journal-jems.sty`: unmodified EMS JEMS style file (`sha256: 4267190f1e696a0eed83470797c481f0ff28f0ad3c15634547f15144ccb920df`).
- `SHA256SUMS.txt`: SHA-256 manifest for all files.

## Reproduction

```bash
lean -DautoImplicit=false M2InducedLubell.lean
lean -DautoImplicit=false M2ExactRamsey.lean
python3 verify_m2_lubell.py
clang++ -O3 -std=c++17 m2_exact5.cpp -o m2_exact5 && ./m2_exact5 5
clang++ -O3 -std=c++17 m2_exact6_ab.cpp -o m2_exact6_ab && ./m2_exact6_ab
clang++ -O3 -std=c++17 m2_exact6_h2.cpp -o m2_exact6_h2 && ./m2_exact6_h2
```

## Credits & Disclosure

Builds on Katona, Mao, Ozeki, and Wang (arXiv:2512.14638v1), Yuan Si (arXiv:2612.37543v2), and Yuan Si's correspondence confirming the induced $M_2 = 2C_2$ formulation, interval-order equivalence, and open status. Proof exploration, Lean 4 tactic formalization, and verification scripting used AI assistance; all formal results are machine-checked by the Lean 4 v4.37.1 kernel and independently verified with exact rational arithmetic.
