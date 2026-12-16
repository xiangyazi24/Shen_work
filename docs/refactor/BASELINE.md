# Baseline build and declaration graph (refactor step 2)

All numbers below were measured on the remote build; nothing was built on the Mac. Files are in `docs/refactor/reach/`.

## Environment

| Item | Value |
|---|---|
| Commit | `26bc8cb2` (branch `refactor`; source shipped as `git archive 26bc8cb2` plus `docs/`) |
| Toolchain | Lean v4.30.0 (`d024af09`, x86_64 linux, downloaded from the GitHub release into the job's scratch), Lake 5.0.0 |
| Mathlib | `c5ea00351c28e24afc9f0f84379aa41082b1188f` (verified in the cloned package); `lake exe cache get` 38 s, exit 0 |
| Build job | The baseline build, 16 CPUs (pinned with taskset, `LEAN_NUM_THREADS=16`), `--mem=192G`, work in `$SLURM_TMPDIR`, total elapsed 32 min 56 s, TotalCPU 5 h 12 min, COMPLETED |
| Graph jobs | declaration graph (, 8 CPU, 1 min 52 s); `#print axioms` for roots (, 4 CPU, 34 s). Both start from the saved `.lake` tar |
| Scripts | `extract_driver.py`, `parse_imports.py`, `parse_build_log.py`, `stamp.py` |

## Wall times

- `lake build ShenWork` (root closure, Mathlib from cache, project cold): **1082 s (18 min 2 s)**, exit 0, 10412 Lake jobs.
- `lake build` of the 381 modules outside the root closure: **834 s**, exit 1 (9 modules failed, 3 blocked). One module alone takes 783 s (table below), so the other 380 take about 50 s.
- Per-module times are the ones Lake prints (`Built X (12s)`) while 16 modules compile at once: wall times under load, not single-core times. Every built module has a printed time.
- Modules over the 15-minute (900 s) measurement threshold: **none**. The slowest overall is 783 s (outside the root closure); the slowest inside it is 110 s.

## Module counts

| | count |
|---|---|
| `.lean` files under `ShenWork/` | 2317 |
| plus root `ShenWork.lean` | 2318 modules |
| Direct imports of `ShenWork.lean` | 1068 |
| In the import closure of `ShenWork.lean` | **1937** (including the root) |
| Outside the root closure | **381** |
| Built OK | **2306** (1937 in the closure, 369 outside) |
| Failed | **9** (all outside the closure) |
| Not built, because they import a failed module | 3 (all outside the closure) |
| `declaration uses 'sorry'` warnings in the two build logs | **0** (the logs contain about 4.5k lines with the word "sorry"; all are docstring text such as "No `sorry`") |

There is no nested root (no `ShenWork/**/ShenWork.lean`). The lakefile builds only `ShenWork` (default globs), which is why the other modules needed the second build. Build used `lake build <module list>`, with no edit to the repository.

### Failed modules (`failed_modules.txt`; none is in the root closure)

| Module | First error |
|---|---|
| `ShenWork.PDE.EigenvalueL1Space` | unknown identifiers `abs_add`, `tsum_add`; positivity fails |
| `ShenWork.PDE.IntervalCoupledClassicalCoreRestrict` | unknown identifier `CoupledDuhamelReducedClassicalCore` |
| `ShenWork.Paper1.WaveSharedRateOrbit` | unknown identifiers `lam`, `sigma` |
| `ShenWork.Paper1.WholeLineResolverMultiplier` | application type mismatch (line 44) |
| `ShenWork.Paper2.IntervalBFormPrePositivityComparison` | parse error (line 202) |
| `ShenWork.Paper2.IntervalChiNegFinalAssemblyV4` | type mismatch (line 110) |
| `ShenWork.Paper2.ScratchCheck` | unknown identifiers (a scratch file) |
| `ShenWork.PaperOne.WholeLineAuxiliaryDivergenceDischarge` | `simp` made no progress, `linarith` fails |
| `ShenWork.Wiener.EWA.SourceTraceDefectDerivation` | unknown constant `unitIntervalCosineEigenvalue` |

Blocked: `Paper1.WaveSharedRateConstruction`, `Paper1.WaveSharedRateObstruction` (both import `WaveSharedRateOrbit`), `Paper2.Batch2RemainingSubfields` (imports `IntervalChiNegFinalAssemblyV4`).

## Not every module can be imported together

Importing all 2306 built modules in one environment fails: two modules that declare the same constant cannot both be imported (`extract_all_at_once_failed.log`). `import_conflicts.tsv` lists the clashes met during extraction; in each, one side is a root-closure module and the other an unreached one:

| Unreached module | Clashes with (root closure) |
|---|---|
| `PDE.P3MoserInitialTimeRegularity` | `PDE.P3MoserPDECombinedInitialProducer` |
| `Paper1.Theorem12LogisticFiniteness` | `Paper1.Theorem12TentWeightFiniteness` |
| `Paper2.IntervalResolverContinuity` | `Paper2.IntervalResolverWeakODEBridge` |
| `PaperOne.WholeLineMildMapContinuity` | `Paper1.WavePaperTermConvergence` |

`PaperOne.WholeLineAuxiliaryMildMapDivergence` (unreached) also duplicates names of `Paper1.Lemma53Full` and `Paper1.WaveTrapProps`.

`extract_driver.py` therefore extracts in passes (pass 1: 2263 modules, pass 2: 4, pass 3: 39): on a clash it drops the unreached module and its importers and retries, then handles the dropped ones in the next pass. Every one of the 2306 built modules is covered. The graph has **22 constant names that occur in two modules** (one root-closure, one unreached); rows are keyed by (name, module), so a consumer that joins by name alone must prefer the root-closure row.

## Declaration graph (`decl_graph.jsonl.gz`)

Official Stage 1 script, two EDIT lines set (imports, prefix `ShenWork`), plus one added line `set_option maxHeartbeats 0` (the pass walks every constant of the environment). Edited copy: `extract_decl_graph_shen.lean`.

- 44670 rows over 2299 modules (the other 7 built modules declare nothing): 31377 theorems, 10219 defs, 1023 inductives (1028 constructors, 1023 recursors).
- 3274 private declarations, 111 instances, 4827 rows with `startLine: 0` (compiler auxiliaries; drop after reachability, as the playbook says).

## `#print axioms` for roots

`roots.txt` has 302 lines: 175 constants and 127 module names (`ShenWork.Liang.SeededEnvelope` is both). Result for the **175 constants** (`roots_axioms.out`, input `roots_axioms.lean`): all 175 depend on exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no errors. The 127 module roots were not expanded into declarations; the controller decides which declarations of a module root matter.

31 modules that hold roots (constants or module roots) are **outside the `ShenWork.lean` closure**, so `lake build` of the library alone never builds them: 25 under `Paper2/SlowChemotaxis/HigherDim/Existence/`, plus `Paper2.IntervalDomainChiZeroHeadline`, `Paper3.IntervalDomainMNegativePowerBox`, `Paper3.IntervalDomainMSupercriticalSmallSensitivity`, `Liang.ExponentialSineLowerSolution`, `PDE.IntervalNeumannEllipticGreen`, `Wiener.WeightedL1SelfMap`. All of them built OK. Reachability must start from them, and the final `ShenWork.lean` needs matching imports.

## Line counts (`.lean`, under `ShenWork/`)

| Directory | files | lines | in root closure | built OK / failed / blocked |
|---|---|---|---|---|
| `Analysis/` | 2 | 430 | 2 | 2 / 0 / 0 |
| `Liang/` | 16 | 10181 | 15 | 16 / 0 / 0 |
| `PDE/` | 235 | 101728 | 200 | 233 / 2 / 0 |
| `Paper1/` | 601 | 258348 | 583 | 597 / 2 / 2 |
| `Paper2/` | 900 | 345434 | 728 | 896 / 3 / 1 |
| `Paper3/` | 335 | 120166 | 312 | 335 / 0 / 0 |
| `PaperOne/` | 76 | 20800 | 10 | 75 / 1 / 0 |
| `Wiener/` | 146 | 34357 | 80 | 145 / 1 / 0 |
| top-level files (6) | 6 | 1715 | 6 | 6 / 0 / 0 |
| `ShenWork.lean` | 1 | 1107 | 1 | 1 / 0 / 0 |
| **Total** | 2318 | 894266 | 1937 | 2306 / 9 / 3 |

## The 30 slowest modules (Lake wall time under 16-way parallel build)

| # | seconds | module | in root closure |
|---|---|---|---|
| 1 | 783 | `ShenWork.Paper2.IntervalHeatSemigroupFlooredSourceTimeData` | no |
| 2 | 130 | `ShenWork.Paper3.IntervalDomainPhysicalFluxDifference` | no |
| 3 | 110 | `ShenWork.Paper2.IntervalDomainBoundaryChemDivLimit` | yes |
| 4 | 104 | `ShenWork.Paper2.IntervalTruncatedWeakBarrierComparison` | yes |
| 5 | 102 | `ShenWork.Paper2.IntervalTruncatedEnergyProducer` | yes |
| 6 | 67 | `ShenWork.Paper1.Statements` | yes |
| 7 | 56 | `ShenWork.Paper3.IntervalDomainMMinimalCriticalLp` | yes |
| 8 | 49 | `ShenWork.Paper3.IntervalDomainMRectangleGlobal` | yes |
| 9 | 47 | `ShenWork.Paper2.IntervalWienerAlgebraFlux` | yes |
| 10 | 46 | `ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.HeatOperator` | no |
| 11 | 46 | `ShenWork.Paper1.WholeLineWeightedRegularityChiNegBufferedHalfLineComparisonNatural` | yes |
| 12 | 43 | `ShenWork.Paper2.IntervalMildPicardThreshold` | yes |
| 13 | 43 | `ShenWork.Paper2.IntervalDomainTheorem13StrongLogisticProducer` | yes |
| 14 | 40 | `ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ApproximateOperator` | no |
| 15 | 40 | `ShenWork.Paper2.IntervalMildPicardConeData` | yes |
| 16 | 39 | `ShenWork.Paper2.IntervalMildPicard` | yes |
| 17 | 38 | `ShenWork.Paper2.SlowChemotaxis.HigherDim.Vanishing` | yes |
| 18 | 38 | `ShenWork.Paper2.IntervalWienerAlgebra` | yes |
| 19 | 38 | `ShenWork.Paper2.IntervalResolverPowerK1` | yes |
| 20 | 37 | `ShenWork.Paper2.SlowChemotaxis.HigherDim.ReflectionTrace` | yes |
| 21 | 37 | `ShenWork.Paper1.WavePaperRotheProducer` | yes |
| 22 | 34 | `ShenWork.Paper1.WholeLineWeightedRegularityHalfLineMaximumNatural` | yes |
| 23 | 34 | `ShenWork.Paper1.WaveLemma42Paper` | yes |
| 24 | 32 | `ShenWork.Paper1.WholeLineChiPosWeightedResolverComparisonNatural` | yes |
| 25 | 32 | `ShenWork.Paper1.WholeLineChiPosWeightedEntropyDissipation` | yes |
| 26 | 31 | `ShenWork.Wiener.EWA.Duhamel` | yes |
| 27 | 31 | `ShenWork.Paper2.IntervalDomainEnergyStep` | yes |
| 28 | 30 | `ShenWork.Paper3.Statements` | yes |
| 29 | 29 | `ShenWork.Wiener.EWA.ExpLipschitz` | yes |
| 30 | 29 | `ShenWork.Paper2.IntervalTruncatedWeakBarrierComparisonClosure` | yes |

Slowest 50 and the full list for all 2306 built modules: `build_times.tsv` (module, seconds, status).

## Saved build

`.lake` of the baseline build (project oleans plus `.lake/packages` with Mathlib, `.git` directories kept): an archive on the build cluster, **3,222,918,521 bytes (3.0 GiB, zstd)**. To reuse: untar into a source tree of the same commit with the v4.30.0 toolchain on PATH.

## Files in `reach/`

`decl_graph.jsonl.gz`, `module_imports.json` (direct project imports per module), `root_closure.txt`, `all_modules.txt`, `unreached.txt`, `importable.txt` (modules that have an olean), `build_times.tsv`, `failed_modules.txt`, `build_root.log.gz` and `build_unreached.log.gz` (full Lake logs, each line prefixed with elapsed seconds), `import_conflicts.tsv`, `extract_passes.tsv`, `roots_axioms.out`, `roots_decls.txt`, `roots_modules.txt` and the scripts listed above.
