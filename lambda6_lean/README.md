# Lean 4.37.1 Finite Certificate Triad, Soundness & Fishburn Glue for `lambda_6(M_2) = 22/15` (`88/60`)

Author: Jarett Dunn (`@staccoverflow`)

Standalone zero-Mathlib Lean 4 (v4.37.1, `-DautoImplicit=false`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, strictly standard axioms):

- `Lambda6Perm.lean` (`366f810220d04ac5`, `212L`): exact `S_6` permutation and complement invariance (`map_isAntichainProp`, `map_isFishburnProp_iso`, `isFishburnProp_comp`, `permMask_testBit_at`, `permMask_lt64`, `permMask_inj`), all strictly `[propext, Classical.choice, Quot.sound]`.
- `Lambda6LYM.lean` (`9ac2a78016e2c5b2`, `181L`, imports `M2ExactRamsey.lean` / `M2LYMCore.lean` `517c8ad9ae454bb8`): exact `lym_antichain6` (`sumW6 A <= 60`), `lym_I15` (`sumW6 I <= 18` via `lym_ineq 4`), and `sumW6_compMask` (complement invariance), all strictly `[propext, Classical.choice, Quot.sound]`.
- `Lambda6Glue.lean` (`3a57b20dc3f6709d`, `269L`): Fishburn `(A_1, B_1)` structural decomposition (`exists_min_nonempty_upset`, `isolated_of_outside_interval`, `min_set_is_antichain`, `max_set_is_antichain`) + exact inner-box proofs `maxM_13_proof` (`<= 8`), `maxM_24_proof` (`<= 6`), `maxM_14_all64` (`<= 15`, all `64/64` subsets).
- `Lambda6Soundness.lean` (`ab27e73869a0af3a`, `443L`): exact proved soundness of the certificate framework (`checkAC_sound`, `checkExt_sound` with `Tav.isEmpty && Mav.isEmpty` guard at `leafI`, `total_b6_weight` = 0 axioms, `ramsey_b6_contradiction` = std-3 axioms).
- `Lambda6MaxM.lean` (`223a89dfa6683b8c`, `171L`): full proved soundness (`sumW6_erase`, `sumW6_sublist_le`, `isBadWitness_not_fishburn`, `checkCert_sound`) + `maxM_b4_le_26` (`1,133` nodes, `[propext, Classical.choice, Quot.sound]`).
- `Lambda6AB15.lean` (`2fca6bd517bb5b54`, `190L`): all `13/13` `S_4`-orbits of `ab(1,5)` (`wN >= 23`, `2,598` `ExtCert` + `160` `ACCert` nodes, `[propext, Classical.choice]`).
- `Lambda6Small.lean` (`8fa2e58238e960fe`, `133L`): all `27` theorems covering `h2(1,2),(2,3),(2,4)` pruned (`max_wN <= 24`), `h2(1,3),(1,4),(1,5)` (`10` orbits), `ab(1,3)` (`1`), `ab(2,4)` (`6`), and `ab(1,4)` (`7`) (`[propext, Classical.choice]`).

## Honest Scope Note

All finite certificate tables, soundness proofs (`checkAC_sound`, `checkExt_sound`, `checkCert_sound`), inner-box bounds (`maxM_13/24/14/15`), and Fishburn `(A_1, B_1)` structural lemmas are kernel-verified in Lean 4.37.1 (`0` `sorry`, `0` `native_decide`, zero Mathlib). Remaining glue for a single top-level `forall F, isFishburn F -> sumW6 F <= 88` / `R_3^*(B | M_2) = 6` theorem is `lym_antichain6`/`lym_I15` (already proved generally in `M2ExactRamsey.lym_ineq`) and `S_6`/complement canonicalization connecting arbitrary `F` to the certified orbit tables.

## Reproduction

```bash
lean -DautoImplicit=false Lambda6Glue.lean
lean -DautoImplicit=false Lambda6Soundness.lean
lean -DautoImplicit=false Lambda6MaxM.lean
lean -DautoImplicit=false Lambda6AB15.lean
lean -DautoImplicit=false Lambda6Small.lean
```
