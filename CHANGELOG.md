# Changelog

## 2026-12-30 - Unconditional Lean 4.37.1 proof of `R_4^*(B | M_2) = 7` and `lambda_7(M_2) = 157/105`

- Added the complete 24-module standalone zero-Mathlib Lean 4.37.1 proof stack in `r4_exact/` (`R4Core.lean`, `R4LYMCore.lean`, `R4H2.lean`, `R4Sym.lean`, `R4MaxM.lean`, `R4Cases.lean`, `R4StarLower.lean`, `R4AB16.lean`, `R4MaxM16.lean`, `R4Nested.lean`, `R4Cut.lean`, `R4Cut5Certs.lean`, `R4Cut5Grid.lean`, `R4Cut5.lean`, `R4Cut5Lr1.lean`, `R4Cut5Main.lean`, `R4AB16Ext.lean`, `R4Tail.lean`, `R4LYMEq.lean`, `R4Tail14.lean`, `R4AB15Ext.lean`, `R4AB15Main.lean`, `R4AB15Close.lean`, `R4Theorem.lean`).
- Proved `R4Exact.lambda7_le_157` (`sumW7 F <= 157` for every duplicate-free Fishburn family `F` in `B_7 = 1..126`, giving `4 * 157 = 628 < 630`) and `R4Exact.r4_star_eq_7` (`R_4^*(B | M_2) = 7` unconditionally).
- Updated `README.md` and `SHA256SUMS.txt`.
- Verification status: clean from-scratch Lean `4.37.1 -DautoImplicit=false` build `24/24` `RC=0` (`0` errors, `0` `sorry`, `0` `admit`, `0` `native_decide`, zero Mathlib); all 7 headline theorems (`ab_1_6_with_A1_B1_le_157`, `ab_1_5_B1_not_in_F_63_le_157`, `ab_1_5_B1_not_in_F_95_le_157`, `lambda7_cutB_le_157`, `lambda7_le_157`, `r4_star_upper_7_unconditional`, `r4_star_eq_7`) depend strictly on `[propext, Classical.choice, Quot.sound]`.

## 2026-12-30 — Two-layer verification and local CI

- Replaced a false C++ success label with a fresh C++17 build and three exhaustive runs. The verifier checks both the full Fishburn families and the prefix Ferrers relaxation, including exact coverage, scores and witnesses.
- Added the Lean 4.37.1 gate, an exact theorem and companion contract, and a regression test requiring failure when the checker source is absent.
- Made companion runs reproducible under strict C++17 flags, isolated all generated files, and corrected the antichain count and threshold labels. The gate checks fresh B6 and B7 colorings against the committed JSON and Lean classes.
- Removed unused simplifier arguments from four proof sites. The theorem statements are unchanged. Updated the manuscript and reproduction instructions to distinguish the Lean upper bound at six from finite threshold searches.

## 2026-12-29T14:35:00Z - Unconditional Lean 4.37.1 proof of `R_3^*(B | M_2) = 6` and `lambda_6(M_2) = 22/15`

- Added the 11 remaining standalone zero-Mathlib Lean 4.37.1 modules to `r3_exact/` to complete the 19-file unconditional proof stack:
  - `r3_exact/R3SmallOrbitCover.lean`
  - `r3_exact/R3SmallDispatch.lean`
  - `r3_exact/R3Sym.lean`
  - `r3_exact/R3CoverSound.lean`
  - `r3_exact/R3Lambda6.lean`
  - `r3_exact/R3SmallCases.lean`
  - `r3_exact/R3CutVertex.lean` (`925L`, `56,413B`, `sha256: 2b951b3449db66e9acff03207d8079e25567a4ea707b3a5bbbd0c6b07de76dfd`)
  - `r3_exact/R3CutB15.lean` (`478L`, `27,082B`, `sha256: 55876e85c8dab62fa8cd37f0cd528eab9939e035f8fceaa31b8e6de7e9592db6`)
  - `r3_exact/R3CutAll.lean` (`650L`, `46,179B`, `sha256: 2ba74530ee81cb72e1fdadaf508559f2f81b64359d59f5b8f449a15a20e50661`)
  - `r3_exact/R3Cut15Final.lean` (`2,248L`, `177,297B`, `sha256: 9c30d331b41b143ce8c930a8078ee46b4689d713456f288aa15c0d4c3ea2467a`)
  - `r3_exact/R3Theorem.lean` (`2,052L`, `131,877B`, `sha256: b923ae880a9fa100afbfa87cbe1f34df685fff1c1ce4be6d4a0226e5099e7189`)
- Updated `README.md`, `r3_exact/README.md`, and `SHA256SUMS.txt`.
- Metric delta: eliminated the `hlam` hypothesis completely; `lambda_6(M_2) = 22/15` (`sumW6 F <= 88`) and `R_3^*(B | M_2) = 6` are now 100% unconditionally Lean 4.37.1 kernel-proved.
- Verification status: clean scratch `.olean` recompile `RC=0` (`0` errors, `0` `sorry`, `0` `native_decide`, zero Mathlib, 4 harmless `unusedSimpArgs` warnings in `R3Theorem.lean`); all 4 headline theorems (`lambda6_cutB_le_88`, `lambda6_le_88`, `r3_star_upper_6_unconditional`, `r3_star_eq_6`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
