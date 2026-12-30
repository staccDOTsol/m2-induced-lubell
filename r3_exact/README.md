# Unified Unconditional Lean 4.37.1 Stack for `R_3^*(B | M_2) = 6` and `lambda_6(M_2) = 22/15`

Author: Jarett Dunn (`@staccoverflow`)

The gate checks all 19 modules with Lean 4.37.1, warnings as errors and automatic implicit variables disabled. Each theorem has an exact axiom list in [the contract](../ci/contract.json).

## Headline Unconditional Theorems (`R3Theorem.lean`)

- `R3Exact.lambda6_cutB_le_88` (`R3Cut15Final.lean`): every induced-`2C_2`-free (Fishburn) family in `B_6` with a cut-vertex upper separator `B1` satisfies `sumW6 F <= 88`.
- `R3Exact.lambda6_le_88` (`R3Theorem.lean`): every induced-`2C_2`-free (Fishburn) family `F` in `B_6 = 1..62` satisfies `sumW6 F <= 88`. This is the upper bound `88/60 = 22/15`. The separate `witness6_valid` and `witness6_weight` checks in [M2ExactRamsey.lean](../M2ExactRamsey.lean) give attainment at `1056/720 = 22/15`.
- `R3Exact.r3_star_upper_6_unconditional` (`R3Theorem.lean`): every 3-coloring of `B_6` contains a monochromatic induced `2C_2` (`R_3^*(B | M_2) <= 6`).
- `R3Exact.r3_star_eq_6` (`R3Theorem.lean`): pairs `R3StarLowerCert.b5_three_coloring_avoids_M2` (`R_3^*(B | M_2) >= 6`) with `r3_star_upper_6_unconditional` (`<= 6`), proving `R_3^*(B | M_2) = 6` unconditionally with zero hypotheses.

The upper bound uses the nested strict upsets condition `isFishburnProp`. See [M2InducedLubell.lean](../M2InducedLubell.lean) for the equivalence `isInduced2C2Free_iff_fishburn`. All four headline theorems depend on `[propext, Classical.choice, Quot.sound]`.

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
- `R3Cut15Final.lean` (`2,248L`, `sha256: 9c30d331b41b143ce8c930a8078ee46b4689d713456f288aa15c0d4c3ea2467a`): `b4_dp2_3_12_le_44`, `lambda6_cutB_le_88` (40 private `maxACW` certificate theorems with names starting with `fA_` or `fB_`, `popCount6 B1 in {1,2,3,4,5}`, `dp2` and `ns in {0,1,2,3,4}`).
- `R3Theorem.lean` (`2,052L`, `sha256: faeb1ebbf02430284d6f8d076613de8f92a0c34452ceffb6237befd2b8dbf2b0`): unconditional `lambda6_le_88`, `r3_star_upper_6_unconditional`, and `r3_star_eq_6`.

## Reproduction

From the checkout root, run the full check in a clean tree.

```bash
python3 -I -B ci/verify.py
```

The gate builds the modules in dependency order under their flat import names, including `R3StarExact`. It compares exact axiom sets from the compiled modules against the contract. The heartbeat limits for `R3Lambda6`, `R3Cut15Final` and `R3Theorem` are 400,000, 2,000,000 and 800,000 respectively.
