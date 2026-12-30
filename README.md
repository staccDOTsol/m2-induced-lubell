> Support independent math & formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Induced $M_2 = 2C_2$ Lubell Bounds, $R_2^*(B \mid M_2) = 4$, $R_3^*(B \mid M_2) = 6$, and $R_4^*(B \mid M_2) = 7$

Author: Jarett Dunn (`@staccoverflow`)

Exact small cases ($\lambda_4(M_2) = \lambda_5(M_2) = 3/2$, $\lambda_6(M_2) = 22/15$, $\lambda_7(M_2) = 157/105$), unconditional determination of the induced two-color Boolean poset Ramsey number $R_2^*(B \mid M_2) = 4$ (matching the weak value $R_2(B \mid M_2) = 4$ of Katona, Mao, Ozeki, and Wang, arXiv:2512.14638v1), **unconditional Lean 4.37.1 kernel-verified determination** of the three-color Boolean poset Ramsey number $R_3^*(B \mid M_2) = 6$ (complete zero-Mathlib proof in `r3_exact/R3Theorem.lean` proving `lambda6_le_88` and `r3_star_eq_6`), **unconditional Lean 4.37.1 kernel-verified determination** of the four-color Boolean poset Ramsey number $R_4^*(B \mid M_2) = 7$ (complete 24-module zero-Mathlib proof in `r4_exact/R4Theorem.lean` proving `lambda7_le_157` (`sumW7 F <= 157`, `4 * 157 = 628 < 630`) and `r4_star_eq_7`, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`), a structural reduction for the open induced $M_2 = 2C_2$ Lubell conjecture, and standalone zero-Mathlib Lean 4 (v4.37.1) formalizations (including a complete self-contained proof of Hilton 1977 making the single-layer Boundary Theorem independent of the Hilton hypothesis).

**Erratum (`2026-12-29`):** Following a sharp indexing question from Yuan Si, the initial revision misstated the consequence of zero valid 2-colorings of $B_4$ as $R_2^*(B \mid M_2) \ge 5$ instead of $R_2^*(B \mid M_2) \le 4$. Under the Axenovich-Walzer convention (minimum $N$ such that every $k$-coloring of $B_N = 2^{[N]} \setminus \{\varnothing, [N]\}$ contains a monochromatic induced $M_2 = 2C_2$), coloring $L_1$ red and $L_2$ blue avoids induced $2C_2$ in $B_3$ ($R_2^*(B \mid M_2) \ge 4$), while `checkNoTwoColor4_true` rules out every 2-coloring of $B_4$ ($R_2^*(B \mid M_2) \le 4$), giving $R_2^*(B \mid M_2) = 4$. That indexing correction affected only the prose and comments. The $n = 5$ proof ($2 M_5 = 3 < 4$) stands as an independent Lubell-weight upper bound on $B_5$.

The Lean proofs establish the exact Lubell values unconditionally through $n=7$ ($\lambda_4(M_2)=\lambda_5(M_2)=3/2$, $\lambda_6(M_2)=22/15$, $\lambda_7(M_2)=157/105$) and the exact induced Ramsey numbers $R_2^*(B \mid M_2)=4$, $R_3^*(B \mid M_2)=6$, and $R_4^*(B \mid M_2)=7$ (`r4_exact/R4Theorem.lean`: `R4Exact.lambda7_le_157` and `R4Exact.r4_star_eq_7`). The `n7_and_r4/` C++ programs provide independent threshold/witness checks.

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
- `R3StarLowerCert.lean` (122 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only; 0 axioms for `class_sizes`, `classes_in_domain`, `classes_nodup`, `partition_ok`) kernel-certifying an explicit 3-coloring of $B_5 \setminus \{\varnothing, [5]\}$ (color sizes 7, 12, 11) with zero monochromatic induced $M_2 = 2C_2$, proving $R_3^*(B \mid M_2) \ge 6$. The matching bound comes from `R3Exact.lambda6_le_88` in `r3_exact/R3Theorem.lean`. The separate `witness6_valid` and `witness6_weight` in `M2ExactRamsey.lean` certify attainment.
- `R4StarLowerCert.lean` (197 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only; 0 axioms for `b6_partition_exact`) kernel-certifying an explicit 4-coloring of $B_6 \setminus \{\varnothing, [6]\}$ (color sizes 15, 20, 17, 10; found by `cadical195` in 28 conflicts) with zero monochromatic induced $M_2 = 2C_2$, proving $R_4^*(B \mid M_2) \ge 7$.
- `R5StarLowerCert.lean` (189 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only; 0 axioms for `b7_partition_exact`) kernel-certifying an explicit 5-coloring of $B_7 \setminus \{\varnothing, [7]\}$ (color sizes 23, 36, 34, 24, 9) with zero monochromatic induced $M_2 = 2C_2$, proving $R_5^*(B \mid M_2) \ge 8$ unconditionally (matching $= 8$ remains conditional on $\lambda_8(M_2) = 19/14$).
- `n7_and_r4/`: C++17 threshold searches and heuristic witness discovery at $n=7$ (`count_orbits_n7.cpp`, `h2_exact7.cpp`, `ab_exact7.cpp`, `exact_maxM_b5w7.cpp`, `ab16_exact7.cpp`, `ab16_sanity148.cpp`, `sa_b7.cpp`) plus `r4_b6/` SAT generation and brute-force verification for $R_4^*(B \mid M_2) \ge 7$ (`gen_b6_cnf.cpp`, `solve_b6.py`, `coloring_cadical195.json`, `verify_r4_b6.cpp`).
- `M2ExactRamsey.lean` (1,453 lines): standalone Lean 4 (v4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only) proving:
  - `lym_ineq` (general LYM inequality via lower-shadow double counting)
  - `canonPairs4_cover`, `checkM4All_true`, `checkNoTwoColor4_true` ($n = 4$ exact $M_4 = 3/2$, unique extremal histograms $(1,6,1)$ and $(2,3,2)$, and non-2-colorability of $B_4$, giving $R_2^*(B \mid M_2) \le 4$)
  - `orbits3_cover`, `orbits4_cover`, `checkOrbits3_true`, `checkOrbits4_true` ($n = 5$ exact $S_k$-orbit certificates proving $M_5 = 3/2$)
  - `witness4_valid`, `witness4_weight`, `witness5_valid`, `witness5_weight`, `witness6_valid`, `witness6_weight`
  - `total_weight_n5`, `ramsey_upper_n5`, `ramsey_check_n5`, `ramsey_check_n6`
- `verify_m2_lubell.py` checks $B_4$, the 125 selected $B_5$ orbits, the $B_6$ witness, the three boundary pairs below, 2,660 rank-one triples, 2,357 coupling triples at $k=\lfloor n/2\rfloor$, Ramsey sums for $2\le k\le100$ and three negative controls.
- `m2_exact5.cpp` searches $n=4,5$. The two `m2_exact6_*.cpp` programs search the height-two and strict-interior cases for scores of at least 89 out of 60. The best visited subthreshold score does not certify a height-two maximum. The complete $B_6$ upper bound uses Lean, including the separator endpoints.
- `ems-journal-jems.sty`: unmodified EMS JEMS style file (`sha256: 4267190f1e696a0eed83470797c481f0ff28f0ad3c15634547f15144ccb920df`).
- `SHA256SUMS.txt`: SHA-256 manifest for all files.

## Reproduction

Run from the checkout root with Python 3.10+, `python-sat==1.9.dev28` (CaDiCaL 1.9.5), Lean 4.37.1 via elan, `shasum` and a C++17 `g++` with 128-bit integer support. Keep any virtual environment outside this directory. The gate rejects unlisted files, including local binaries and compiled Lean artifacts.

```bash
python3 -I -B ci/verify.py
```

The [workflow](.github/workflows/lean-and-companion-ci.yml) uses the same command. The gate checks the manifest before and after, builds all 34 Lean modules in temporary directories with warnings fatal and automatic implicit parameters disabled, and compares all compiled theorem names and exact axiom sets with [the contract](ci/contract.json). It checks the $B_6$ witness, upper bound and Ramsey upper statement against explicit Lean types. Other theorem types still require source review.

The 19 companion runs include all Python and C++ entry points. They regenerate the $B_6$ CNF and both colorings in scratch space, compare the models with the stored JSON and Lean classes, and check both output streams. A separate regression run requires the Python verifier to fail when its C++ source is missing.

### Two-layer boundary checks

Run `python3 -I -B verify_m2_lubell.py` for the independent finite verifier. It builds `m2_cross_int_test.cpp` from source in a new temporary directory and runs the binary once for each row. No Lean or SAT installation is needed for this command.

Fix $p$ singletons by relabeling. Let $A\subseteq L_2$, $Y\subseteq L_{n-2}$ and $B_p=\binom{n}{2}+1-(p-1)(n-1)/2$. Both searches check $|A|+|Y|\le B_p$ with integer arithmetic, and $|Y|\le B_p-1$ when $A$ is empty.

| $(n,p)$ | Joint tests | Valid | Joint max | Prefix tests | Ferrers max | $B_p$ |
|---|---:|---:|---:|---:|---:|---:|
| (5,2) | 57,600 | 3,899 | 8 | 16,384 | 8 | 9 |
| (6,2) | 15,745,024 | 111,503 | 12 | 4,194,304 | 12 | 27/2 |
| (6,3) | 287,296 | 10,534 | 8 | 16,384 | 9 | 11 |

- **Joint search.** Enumerate all $2^{\binom n2}$ subfamilies of each rank, including the empty one. A restriction already containing an induced $2C_2$ with the singletons cannot become legal by adding more sets. Test every surviving pair for nested strict upsets in the full family.
- **Prefix relaxation.** Order the singleton upsets by decreasing inclusion. Every set then meets those elements in a prefix. Test all pairs of prefix-compatible subfamilies for nested neighborhoods between $A$ and $Y$ alone. Containment in a member of $Y$ is disjointness from its complement. This explains why the second maximum can be larger.
- **Acceptance.** Python checks each case, exact bound, work totals and score histogram against independent downset counts, and checks the maximizing families directly. Missing, duplicate or malformed output, unexpected stderr, compilation or execution failures, timeouts and disabled Python assertions all prevent `ALL_CHECKS_PASSED`. These three finite checks do not prove the general killed-set conjecture.

## Credits & Disclosure

Builds on Katona, Mao, Ozeki, and Wang (arXiv:2512.14638v1), Yuan Si (arXiv:2612.37543v2), and Yuan Si's correspondence confirming the induced $M_2 = 2C_2$ formulation, interval-order equivalence, and open status. Proof exploration, Lean 4 tactic formalization, and verification scripting used AI assistance. The Lean kernel checks the formal statements. The companion computations cover the finite cases described here.
