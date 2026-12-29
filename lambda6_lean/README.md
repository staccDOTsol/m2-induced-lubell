# Lean 4.37.1 Finite Certificate Triad & Soundness Library for `lambda_6(M_2) = 22/15` (`88/60`)

Author: Jarett Dunn (`@staccoverflow`)

Standalone zero-Mathlib Lean 4 (v4.37.1, `-DautoImplicit=false`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, strictly standard axioms):

- `Lambda6Soundness.lean` (`ab27e73869a0af3a`, `443L`): exact proved soundness of the certificate framework (`checkAC_sound`, `checkExt_sound` with `Tav.isEmpty && Mav.isEmpty` guard at `leafI`, `maxM_13_eq_8`, `maxM_24_eq_6`, `maxM_14_le_15`, `total_b6_weight` = 0 axioms, `ramsey_b6_contradiction` = std-3 axioms).
- `Lambda6MaxM.lean` (`223a89dfa6683b8c`, `171L`): full proved soundness (`sumW6_erase`, `sumW6_sublist_le`, `isBadWitness_not_fishburn`, `checkCert_sound`) + `maxM_b4_le_26` (`1,133` nodes, `[propext, Classical.choice, Quot.sound]`).
- `Lambda6AB15.lean` (`2fca6bd517bb5b54`, `190L`): all `13/13` `S_4`-orbits of `ab(1,5)` (`wN >= 23`, `2,598` `ExtCert` + `160` `ACCert` nodes, `[propext, Classical.choice]`).
- `Lambda6Small.lean` (`8fa2e58238e960fe`, `133L`): all `27` theorems covering `h2(1,2),(2,3),(2,4)` pruned (`max_wN <= 24`), `h2(1,3),(1,4),(1,5)` (`10` orbits), `ab(1,3)` (`1`), `ab(2,4)` (`6`), and `ab(1,4)` (`7`) (`[propext, Classical.choice]`).

## Honest Scope Note

`Lambda6Soundness.lean` proves `checkAC_sound` and `checkExt_sound` (with the `Tav.isEmpty && Mav.isEmpty` guard at `leafI`), and the certificate triad kernel-verifies all finite tables via `by decide` (zero `native_decide`). Linking them into a single `forall F, isFishburn F -> sumW6 F <= 88` / `R_3^*(B | M_2) = 6` theorem still requires adding `lym_antichain6`/`lym_I15`, the `B_6` Fishburn `(A_1, B_1)`/`(x_0, y_0)` case-split glue, and the `ab(1,4)` `maxM_14_le_15` proof.

## Reproduction

```bash
lean -DautoImplicit=false Lambda6Soundness.lean
lean -DautoImplicit=false Lambda6MaxM.lean
lean -DautoImplicit=false Lambda6AB15.lean
lean -DautoImplicit=false Lambda6Small.lean
```
