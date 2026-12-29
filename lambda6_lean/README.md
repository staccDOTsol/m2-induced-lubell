# Lean 4.37.1 Finite Certificate Triad for `lambda_6(M_2) = 22/15` (`88/60`)

Author: Jarett Dunn (`@staccoverflow`)

Standalone zero-Mathlib Lean 4 (v4.37.1, `-DautoImplicit=false`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, strictly standard axioms) kernel certificates covering all finite combinatorial cases of `lambda_6(M_2) = 22/15`:

- `Lambda6MaxM.lean` (`223a89dfa6683b8c`, `171L`): full proved soundness (`sumW6_erase`, `sumW6_sublist_le`, `isBadWitness_not_fishburn`, `checkCert_sound`) + `maxM_b4_le_26` (`1,133` nodes, `[propext, Classical.choice, Quot.sound]`).
- `Lambda6AB15.lean` (`2fca6bd517bb5b54`, `190L`): all `13/13` `S_4`-orbits of `ab(1,5)` (`wN >= 23`, `2,598` `ExtCert` + `160` `ACCert` nodes, `[propext, Classical.choice]`).
- `Lambda6Small.lean` (`8fa2e58238e960fe`, `133L`): all `27` theorems covering `h2(1,2),(2,3),(2,4)` pruned (`max_wN <= 24`), `h2(1,3),(1,4),(1,5)` (`10` orbits), `ab(1,3)` (`1`), `ab(2,4)` (`6`), and `ab(1,4)` (`7`) (`[propext, Classical.choice]`).

## Honest Scope Note

These files kernel-verify all finite certificate tables via `by decide` (zero `native_decide`). Linking them into a single `forall F, isFishburn F -> sumW6 F <= 88` theorem still requires adding `checkAC_sound`/`checkExt_sound`, the `ab(1,3)=8, ab(2,4)=6, ab(1,4)=15` `maxM` certs, `lym_I15`, and the `B_6` Fishburn `(A_1, B_1)`/`(x_0, y_0)` case-split glue.

## Reproduction

```bash
lean -DautoImplicit=false Lambda6MaxM.lean
lean -DautoImplicit=false Lambda6AB15.lean
lean -DautoImplicit=false Lambda6Small.lean
```
