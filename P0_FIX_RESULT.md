# P0 verification backfill

Local changes on top of `014e573192ff629b7a4a2a4368f280b1759a9d12` on 2026-12-30. No push, pull request or hosted CI run.

## Local verification

**34 Lean modules, 3,059 theorem records, 19 companion runs.** The clean builds and independent probes passed with Lean 4.37.1 on macOS arm64. All 715 explicit theorem names were reconciled with the compiled inventory. Of the records, 434 have no axioms and 1,807 have exactly the three standard axioms. The other 818 use strict nonempty subsets. The headline upper bound and Ramsey theorems use exactly the standard three.

**`python3 -I -B ci/verify.py` exited 0** in the checkout on 30 December 2026 (21:44:14 to 21:51:43 UTC). All 66 entries passed before and after execution. The regression control rejected the missing source. The final line was `Verified 34 Lean modules, 3059 theorem records and 19 companion runs.` The manifest includes this report and covers every checkout file except itself and Git metadata.

- `python3 -I -B verify_m2_lubell.py` exited 0 with `ALL_CHECKS_PASSED` on Python 3.14.8 and Apple Clang 21. Its stdout SHA-256 was `0d074510966e1a15342037734cda2e7d27386eb16539c5de42c67e351381fecb`.
- All 19 positive companion invocations passed on macOS and in a local Ubuntu 24.04 arm64 container with GCC 13.3.0 and Python 3.12. Both used `python-sat==1.9.dev28`. The Linux run covered companions only.
- The reviewed `ci/contract.json` SHA-256 is `b0aa28132c49ac38ce1e1032ef2b32765c9c84567460388694cd2ebb4a55778d`. The manifest binds it to the sources and workflow.
- The refreshed manuscript was built with Tectonic and its nine rendered pages were checked. The EMS style file is unchanged.

## Pair results

**All three pairs passed both searches.** The former verifier tested only that the proposed bound was nonnegative. It could report success without a checker. The new verifier builds `m2_cross_int_test.cpp` in a fresh temporary directory and invokes that binary separately for each pair.

| $(n,p)$ | Surviving / tested per rank | Joint tests | Joint valid | Joint max | Prefix tests | Ferrers valid | Ferrers max | $B_p$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| (5,2) | 240 / 1,024 | 57,600 | 3,899 | 8 | 16,384 | 4,588 | 8 | 9 |
| (6,2) | 3,968 / 32,768 | 15,745,024 | 111,503 | 12 | 4,194,304 | 174,582 | 12 | 27/2 |
| (6,3) | 536 / 32,768 | 287,296 | 10,534 | 8 | 16,384 | 6,883 | 9 | 11 |

The score is $|A|+|Y|$ at ranks 2 and $n-2$. Both checks compare twice the score with $2B_p$ and require $|Y|\le B_p-1$ if $A$ is empty. An induced copy in a one-rank restriction with the singletons survives all extensions. This justifies eliminating its completions. The joint test checks every surviving pair with the fixed singletons. Ordering the singleton upsets gives the prefix condition. The relaxed test checks nesting between the two ranks alone on every prefix-compatible pair. The difference at (6,3) is real.

Independent enumeration using nested strict downsets confirmed the joint score histograms. A separate enumeration of compatible columns for each choice of rows confirmed the prefix histograms. Python checks these distributions, coverage, bounds and actual maximizing families. The gate also invokes the three C++ cases directly and matches their complete output.

## Failure checks

All 21 local negative runs exited 1 without the success marker. They covered optimized Python, compiler failure, a missing binary, missing source, an omitted pair, empty output, nonzero child status, a short joint count, an invalid joint witness, a short prefix count, a non-prefix witness, an altered histogram, unexpected stderr, skipping the empty subfamily, a violated bound, a missing Ferrers line duplicate output, missing $B_5$ orbits and abbreviated rank-one, coupling and Ramsey loops. The gate retains the missing-source check as a regression test.

## Scope

The gate uses the backfill workflow, toolchain pin and verification script with separate temporary builds for the flat R3 imports, the main modules and the independent Lambda6 modules. It uses the three documented R3 heartbeat limits and treats warnings as errors. Four unused-simplifier warning sites were cleaned up without changing theorem statements. The proof contract covers generated and private records as well as explicit theorems. Selected Lean type checks bind the B6 witness and upper bound and the Ramsey endpoints. Exact axiom matching alone does not lock other types.

The C++17 builds required warning fixes and deterministic traversal for reproducible counts. The five-case B7 driver now rejects unsupported middle intervals instead of retaining an unused partial solver. The antichain count is 7,579 distinct leaves. Output contracts check both entire 209-orbit runs. The two standard libraries produce different seeded B7 heuristic traces, both ending at 148/105 and 43/105. The contract accepts the two reviewed traces. The SAT solver and coloring search run in temporary storage, with a fixed CNF digest and byte comparisons against both stored colorings followed by exact class comparisons with Lean.

The B6 upper bound uses `R3Exact.lambda6_le_88` together with separate attainment evidence from `M2ExactRamsey`. The B6 threshold searches do not establish a separate height-two maximum. The B7 replay does not establish the missing separator endpoint argument. The finite pair checks do not prove the general conjecture.
