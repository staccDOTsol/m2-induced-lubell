# Unified Unconditional Lean 4.37.1 Stack for `R_3^*(B | M_2) = 6` and `lambda_6(M_2) = 22/15`

Author: Jarett Dunn (`@staccoverflow`)

All `19/19` modules compile cleanly under Lean 4 (`v4.37.1`, `-DautoImplicit=false`, `0` errors, `0` `sorry`, `0` `native_decide`, zero Mathlib, strictly `[propext, Classical.choice, Quot.sound]`).

## Headline Unconditional Theorems (`R3Theorem.lean`)

- `R3Exact.lambda6_cutB_le_88` (`R3Cut15Final.lean`): every induced-`2C_2`-free (Fishburn) family in `B_6` with a cut-vertex upper separator `B1` satisfies `sumW6 F <= 88`.
- `R3Exact.lambda6_le_88` (`R3Theorem.lean`): every induced-`2C_2`-free (Fishburn) family `F` in `B_6 = 1..62` satisfies `sumW6 F <= 88` (i.e., `lambda_6(M_2) = 22/15`).
- `R3Exact.r3_star_upper_6_unconditional` (`R3Theorem.lean`): every 3-coloring of `B_6` contains a monochromatic induced `2C_2` (`R_3^*(B | M_2) <= 6`).
- `R3Exact.r3_star_eq_6` (`R3Theorem.lean`): pairs `R3StarLowerCert.b5_three_coloring_avoids_M2` (`R_3^*(B | M_2) >= 6`) with `r3_star_upper_6_unconditional` (`<= 6`), proving `R_3^*(B | M_2) = 6` unconditionally with zero hypotheses.

All 4 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Module Inventory (19 files)

- `R3LYMCore.lean`: general `M2ExactRamsey.lym_ineq`.
- `R3Core.lean`: unified `popCount6`, `w6`, `sumW6`, `isSub`, `isLt`, `isComp`, `isInduced2C2`, `isFishburnProp_no_induced2C2`, `checkFBCert_sound`, `checkAC_sound`, `checkExt_sound`, `lym_antichain6`, `lym_I15`, `total_b6_weight = 300`, `ramsey_b6_contradiction`.
- `R3CertsAB15.lean`: `maxM_b4_le_26` and all `13/13` `S_4`-orbits of `ab(1,5)`.
- `R3CertsSmall.lean`: all `27` certificates for `h2(1,2..5)` and `ab(1,3),(2,4),(1,4)`.
- `R3OrbitCover.lean`: `ab15_all_orbits_ok` and `ab15_orbit_table_ok`.
- `R3SmallOrbitCover.lean`: orbit coverage for small `(a,b)` and `h2` tables.
- `R3Dispatch.lean`: `checkExt_sound` dispatch for `ab(1,5)` and `S_4` invariance.
- `R3SmallDispatch.lean`: `checkExt_sound` dispatch for small `(a,b)` and `h2` tables.
- `R3Sym.lean`: full `S_6` and complement invariance (`permMask6`, `compMask`, `sumW6_map_compMask`).
- `R3CoverSound.lean`: soundness of orbit covers across all canonical families.
- `R3Lambda6.lean`: main `lambda_6` case analysis for interior separators.
- `R3SmallCases.lean`: closure of all small separator cases.
- `R3StarLower.lean`: `R3StarLowerCert` (`B_5` avoiding 3-coloring, `R_3^*(B | M_2) >= 6`).
- `R3StarExact.lean`: intermediate assembly module (`r3_star_upper_6_of_lambda6`, `r3_star_6_assembled`).
- `R3CutVertex.lean` (`925L`, `sha256: 2b951b3449db66e9acff03207d8079e25567a4ea707b3a5bbbd0c6b07de76dfd`): `maxACW_sound`, `cutB7_nonempty_T_bound`, `cutB15_nonempty_T_bound`, `lym_avoid_bitpair_le_50`.
- `R3CutB15.lean` (`478L`, `sha256: 55876e85c8dab62fa8cd37f0cd528eab9939e035f8fceaa31b8e6de7e9592db6`): `maxFishburn_b3_le_34`, `cutB1_le_88`, `cutB3_le_88`, `cutB7_le_88`.
- `R3CutAll.lean` (`650L`, `sha256: 2ba74530ee81cb72e1fdadaf508559f2f81b64359d59f5b8f449a15a20e50661`): `b4_pair_sum_le`, `b4_no_dp2_le_by_sing`, `b4_sum_split`, `b4_four_sing_le_52`, `b4_two_sing_le_39`, `b4_three_sing_le_44`, plus 18 kernel-verified `maxACW` certificates.
- `R3Cut15Final.lean` (`2,248L`, `sha256: 9c30d331b41b143ce8c930a8078ee46b4689d713456f288aa15c0d4c3ea2467a`): `b4_dp2_3_12_le_44`, `lambda6_cutB_le_88` (32 kernel-verified `maxACW` certificates, `popCount6 B1 in {1,2,3,4,5}`, `dp2` and `ns in {0,1,2,3,4}`).
- `R3Theorem.lean` (`2,052L`, `sha256: b923ae880a9fa100afbfa87cbe1f34df685fff1c1ce4be6d4a0226e5099e7189`): unconditional `lambda6_le_88`, `r3_star_upper_6_unconditional`, and `r3_star_eq_6`.

## Reproduction

```bash
mkdir -p .olean
lean --root=. -DautoImplicit=false -o .olean/R3LYMCore.olean R3LYMCore.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3Core.olean R3Core.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3CertsAB15.olean R3CertsAB15.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3CertsSmall.olean R3CertsSmall.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3OrbitCover.olean R3OrbitCover.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3SmallOrbitCover.olean R3SmallOrbitCover.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3Dispatch.olean R3Dispatch.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3SmallDispatch.olean R3SmallDispatch.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3Sym.olean R3Sym.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3CoverSound.olean R3CoverSound.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -DmaxHeartbeats=400000 -o .olean/R3Lambda6.olean R3Lambda6.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3SmallCases.olean R3SmallCases.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3StarLower.olean R3StarLower.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3CutVertex.olean R3CutVertex.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3CutB15.olean R3CutB15.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3CutAll.olean R3CutAll.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -DmaxHeartbeats=2000000 -o .olean/R3Cut15Final.olean R3Cut15Final.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -DmaxHeartbeats=800000 -o .olean/R3Theorem.olean R3Theorem.lean
```

(4 harmless `unusedSimpArgs` warnings appear in `R3Theorem.lean` at lines 679, 1376, 1385, and 1429; 0 errors across the full stack.)
