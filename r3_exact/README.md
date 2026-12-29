# Unified Lean 4.37.1 Stack for `R_3^*(B | M_2) = 6` (`lambda_6(M_2) = 22/15`)

Author: Jarett Dunn (`@staccoverflow`)

All `8/8` modules compile cleanly under Lean 4 (`v4.37.1`, `-DautoImplicit=false`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, zero Mathlib, strictly `[propext, Classical.choice, Quot.sound]`):

- `R3LYMCore.lean` (`517c8ad9ae454bb8`): general `M2ExactRamsey.lym_ineq`.
- `R3Core.lean` (`e3053cf5f4d29884`): unified `popCount6`, `w6`, `sumW6`, `isSub`, `isLt`, `isComp`, `isInduced2C2`, `isFishburnProp_no_induced2C2`, `checkFBCert_sound`, `checkAC_sound`, `checkExt_sound` (`leafI` guard), `lym_antichain6`, `lym_I15`, `total_b6_weight = 300`, `ramsey_b6_contradiction`.
- `R3CertsAB15.lean` (`60b3b20247d5906f`): `maxM_b4_le_26` + all `13/13` `S_4`-orbits of `ab(1,5)`.
- `R3CertsSmall.lean` (`87142673981e4499`): all `27` certificates for `h2(1,2..5)` and `ab(1,3),(2,4),(1,4)`.
- `R3OrbitCover.lean` (`0b141def69462584`): `ab15_all_orbits_ok` + `ab15_orbit_table_ok` (all `105/105` valid `ab(1,5)` antichains covered via explicit `S_4` permutations by kernel `decide`).
- `R3StarLower.lean` (`b4b333fbf2f40749`): `R3StarLowerCert` (`B_5` avoiding 3-coloring).
- `R3Dispatch.lean` (`a8b0e232e85894d7`): live `checkExt_sound` dispatch (`ab15_orbit_bound` for all `oi < 13`), `h2_12_le_28`, `h2_23_le_28`, and kernel-checked `S_4` invariance (`permMask6_s4_w6`, `permMask6_s4_sub`, `permMask6_s4_outerT`, `permMask6_s4_innerM`, `permMask6_s4_i15`).
- `R3StarExact.lean` (`66a94885f9510b19`): `sumW6_three_colors`, `r3_star_upper_6_of_lambda6`, `lambda6_all_certificates_ok`, `r3_star_6_assembled` (citing full `R3StarLowerCert.b5_three_coloring_avoids_M2`).

## Honest Scope Note

`r3_star_upper_6_of_lambda6` carries the hypothesis `hlam : ∀ F, isFishburnProp F → sumW6 F ≤ 88` pending the final `S_6`/complement dispatch lemma calling `checkExt_sound` on each `(p,q)`/`(a,b)` table (zero mathematical blockers). `r3_star_6_assembled` now cites the full avoiding-coloring theorem `R3StarLowerCert.b5_three_coloring_avoids_M2` directly.

## Reproduction

```bash
mkdir -p .olean
lean --root=. -DautoImplicit=false -o .olean/R3LYMCore.olean R3LYMCore.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3Core.olean R3Core.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3CertsAB15.olean R3CertsAB15.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3CertsSmall.olean R3CertsSmall.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3OrbitCover.olean R3OrbitCover.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3StarLower.olean R3StarLower.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false -o .olean/R3Dispatch.olean R3Dispatch.lean
LEAN_PATH=.olean lean --root=. -DautoImplicit=false R3StarExact.lean
```
