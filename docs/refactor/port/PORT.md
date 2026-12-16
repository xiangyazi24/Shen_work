# Port to Lean 4.33.1 / Mathlib 0df444a

The project builds on `leanprover/lean4:v4.33.1` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, the
single environment the Prove2Me platform offers. The 4.30 baseline is the final commit of the refactor,
`f8cfe05b` (Lean 4.30.0, Mathlib `c5ea003`). No theorem statement changed; the remaining differences are
listed in the roots section below.

Toolchain and pin: `lean-toolchain`, `lakefile.toml` (`rev = "0df444a3..."`) and `lake-manifest.json`
(produced by `lake update` on the build stage; `git -C .lake/packages/mathlib rev-parse HEAD` gives
`0df444a360eaa60ab8c11dca51a86af692955474`). Build: `lake exe cache get`, then
`lake build Chemotaxis ShiftingHabitat`.

All Lean runs were cluster jobs (16 CPUs, node-local scratch).
Nothing was built or elaborated on the Mac.

## Warning cleanup

The port commit `8063f0d1` built without errors but with 1237 warning lines (round r87). Each round below is a full
`lake build Chemotaxis ShiftingHabitat` on the stage. A round that stops at an error does not elaborate the modules
that depend on the failed one, so its warning count covers only the modules that were built. Counts are
`warning:` lines in the log.

| Round | Change applied before the round | Errors | Warnings | Note |
|---|---|---:|---:|---|
| r87 | start (previous worker's tree, committed as `9fcde1ea`) | 0 | 1237 | 468 flexible simp, 252 deprecated, 184 unused simp argument, 114 `haveI`/`letI`, 62 long lines, 53 unused or unreachable tactic, 28 proposition-valued `def`, rest misc |
| r88 | deprecated names, unused simp arguments, `haveI`/`letI`, `def` to `theorem`, `show` to `change`, `<;>` to `;` | 1 | 645 | stopped at one error (a class-valued `def` that is used as an explicit argument) |
| r89 | dead `first` branches, `ring` to `ring_nf`, `simp` to `simp?` at flexible sites | 2 | 6 | stopped early (linter suggestion incomplete at two sites) |
| r90 | the two sites redone with `simp?` | 4 | 9 | stopped early (three more such sites) |
| r91 | all 99 sites that took a linter suggestion redone with `simp?` | 0 | 223 | green; 152 suggestions read from the log |
| r92 | suggestions of r91 applied, long lines wrapped | 6 | 198 | two progress lines pasted into suggestions (repaired by hand) |
| r93 | remaining suggestions, deprecated names, unused arguments | 1 | 71 | ambiguous `mem_sdiff` (`Set` and `Filter` both open) |
| r94 | suggestions applied | 1 | 2 | the same ambiguity in a second module |
| r95 | namespaces added to the two `mem_sdiff` lists | 0 | 19 | 18 long lines and one deprecated name |
| clean build | those repaired | 0 | 0 | see below |

Repairs by kind, all inside proofs and all by script from the log positions: 247 flexible `simp ... at hsimpa ⊢;
exact hsimpa` sites became `simp only [...] at ...; exact hsimpa` using the suggestion of a real `simp?` run
(the suggestion carried by the linter message itself was incomplete at 35 sites, which is why the linter
suggestions were not used); 252 deprecated names were replaced by the name the warning gives; 184 unused simp
arguments were deleted; 114 `haveI`/`letI` became `have`/`let`; about 140 lines were wrapped (statements only by
whitespace); 52 dead `first | exact h | (...)` branches or no-op `try` and `change` tactics were removed; 28
proposition-valued definitions became theorems; two deprecated imports were replaced
(`Mathlib.Data.Real.Sqrt` by `Mathlib.Analysis.Real.Sqrt`, `Mathlib.Data.Real.Archimedean` by
`Mathlib.Algebra.Order.Archimedean.Real.Basic`). No `set_option`, `sorry`, `axiom` or `native_decide` was added.
The lakefile options are unchanged. The builds ran with the wrapper options `-DautoImplicit=false
-DmaxHeartbeats=200000` in addition to the lakefile options.

### `def` to `theorem` (every change; statement text unchanged)

`paperLocalHolderSourceBox_trapData`, `PaperLocalFixedStepData.toRotheStepFacts`,
`InLowerPinnedUniformModulusMonotoneTrap.toLowerPinned`, `wholeLineBUCMetricCompleteSpace` (the
`@[implicit_reducible]` attribute and `noncomputable` were dropped: a theorem cannot carry them and its
five uses pass it as an explicit argument), `weightedMovingHeatGradientSchurData`,
`weightedMovingHeatGeneratorSchurData`, `weightedMovingHeatSlopeErrorSchurData`,
`NeumannLinearDriftSubSolutionRegularity.toSubSolution`, `BoundedMeasurableInterval.integrable`,
`squareHeatRestartStripData_of_derivativeData`, `squareHeatRestartStripData_of_semigroup`,
`TruncatedNegativePartMildToWeakRegularData.weakTest`, `conjugateMild_resolverTimeFromJointUTData_direct`,
`uniformTruncatedConjugateMildExistenceCore_of_uniformCore`, `intervalDomainL2UBoundedDatumUniform_of_bounded`,
`intervalDomainClassicalOverlapL2UEnergyCertificate_of_diffIneqCriterion`,
`intervalDomainClassicalUniquenessL2EnergyMethod_of_uCriterion`,
`boundednessHypothesis_of_uniformSupBoundZeroM`, `positiveCriticalOverlapUniqueAt_allExponents`,
`truncatedLimit_standardHeatSemigroupDuhamelFacts_of_nonneg`, `uniformTruncatedJensenStrictPosData_construction`,
`uniformTruncatedConjugateMapCertificate_of_realizedBudgets`,
`uniformTruncatedSourceSupBudgetRealization_of_uniformCore`,
`uniformTruncatedDuhamelDifferenceCertificate_of_uniformCore`,
`paper3WindowedNonlinearCoeff_mass_X2SigmaSummable`, `paper3WindowedNonlinearCoeff_X2SigmaSummable`, and the
two `normCore : NormedSpace.Core ℂ _` instances in `Chemotaxis.Wiener` (`Space K r`, `WA r`).

## Gate

All builds are from a deleted project build directory (`.lake/build`), with the Mathlib cache of the pinned
environment, on 16 CPUs of one allocation.

1. **Clean build**, both libraries, wrapper options on: 10113 jobs, 1371 s wall, 0 errors, 0 warnings
   ([build-clean.log.gz](build-clean.log.gz)). The log holds one information message (`ring` fell back to `ring_nf`
   at `TravelingWaveDefinitions.lean:595`); the `ring` was replaced by `ring_nf`, and the timing build below
   has no message of any kind.
2. **Timing build** with `-D Elab.async=false`, `LEAN_NUM_THREADS=1` per module and the wrapper options
   `-DautoImplicit=false -DmaxHeartbeats=200000` (the lakefile options stay): 1551 s wall, 1406 modules, 0 errors,
   0 warnings, 0 information messages ([build-timing.log.gz](build-timing.log.gz),
   [times-gate-before-split.tsv](times-gate-before-split.tsv)). About 16 modules compile at once, which
   inflates each time; the same modules run alone are quicker (HeatOperator 108.8 s and ApproximateOperator
   103.6 s with two jobs at once, TravelingWaveEstimates 56 s with three).
3. **Modules over 100 s** in that build: `HeatOperator` 194.8 s, `ApproximateOperator` 194.6 s,
   `TravelingWaveEstimates` 102.9 s (`Duhamel` was 99.6 s). Each of the three was split by declaration into two
   modules; nothing else changed except that private declarations of the first part used by the second lost
   `private`, and the second part of `HeatOperator` re-enables the first part's local instances with
   `attribute [local instance 2000]`. The imports and `Chemotaxis.lean` list the new modules.

   | Module | Before (s) | After: first part (s) | After: original module (s) | Cut at |
   |---|---:|---:|---:|---|
   | `Chemotaxis.HigherDim.Existence.HeatOperator` | 194.8 | `HeatOperatorGraph` 37.9 | 89.3 | line 1037, before `ho_point_le` |
   | `Chemotaxis.HigherDim.Existence.ApproximateOperator` | 194.6 | `ApproximateOperatorBounds` 60.4 | 69.4 | line 2509, before `ao_spatial_norm_two` |
   | `Chemotaxis.Paper1.TravelingWaveEstimates` | 102.9 | `TravelingWaveEstimatesBase` 27.5 | 42.0 | line 3500, before `subsolutionK` |

   The split was rebuilt as an incremental build with the same timing settings (10116 jobs, 0 errors, 0 warnings,
   [build-split-incremental.log.gz](build-split-incremental.log.gz), [times-after-split.tsv](times-after-split.tsv)).
   That run compiled fewer modules at once than the full build, so its times are lower than a full-load
   measurement would give. It was not repeated from a clean directory: the allocation was ending.
   [times.tsv](times.tsv) is the 1409-module table (the full-build times, with the six rows above taken
   from the incremental build); [slow.tsv](slow.tsv) is its 30 slowest rows. The slowest remaining module is
   `Duhamel` at 99.6 s (full-load figure; 80.6 s in the incremental build).
4. **Declarations over 60 s.** The twelve modules over 60 s in `times.tsv` were run with
   `-Dprofiler=true -Dprofiler.threshold=60000 -DElab.async=false` and one thread
   ([profile60.tgz](profile60.tgz)): no declaration reached 60 s in any of them, and none printed an error.
   No proof was split into lemmas.

## Roots

`docs/refactor/final/RootTypes.lean` and `docs/refactor/checks/RootAxioms.lean` were run against the final build
([roottypes.out.gz](roottypes.out.gz), [rootaxioms.out](rootaxioms.out)).

* `#print axioms`: 175 roots, each depends on exactly `propext`, `Classical.choice`, `Quot.sound`; the output is
  identical to `final/axioms430.txt`.
* pp.all types against `final/types430.gz` (the 4.30 final commit): 163 of the 175 are identical. Twelve differ,
  all in instance spelling, none in the mathematical content:
  * 11 (`Lemma_2_4_direct`, `Lemma_4_1_strengthened_away_from_interface_direct`,
    `Lemma_5_1_arbitrary_wave_full_conclusion`, `Lemma_5_1_arbitrary_wave`, `dispersion_le_of_lt_turing`,
    `dispersion_pos_of_gt_turing`, `dispersion_attains_at_sqrt`,
    `ChiOnePeriodicEntropySlice.sharp_entropy_production_le`, `ChiOneWeightedEntropySlice.weighted_resolver_le`,
    `ChiOneWeightedEntropySlice.weighted_sharp_entropy_production_le`,
    `M3Counterexample.minimalSensitivitySecondJet_eq`): the natural-power instance on ℝ prints as
    `Monoid.toPow ℝ _` in 4.30 and as `NPow.toPow ℝ (Monoid.toNPow ℝ _)` now. After this one rewrite the type is
    byte-equal. The Mathlib change is the move of the `npow` field out of `Monoid` into the `NPow` class
    (`Monoid.toNPow`).
  * 1 (`wholeLineCauchyGlobalU_weighted_sharp_dissipation`) has that rewrite and in addition a ring-structure
    instance argument on ℝ (inside the `BoundedContinuousFunction` ring instance) found as
    `CommRing.toNonUnitalCommRing ℝ Real.commRing` instead of the chain through `Real.normedCommRing`. Both are the
    same structure (`Real.normedCommRing` is built from `Real.commRing`); the instance search order changed. I did
    not trace this one to a single named Mathlib commit.
* No root statement changed. `check_headline_types.lean` from the shared Lean tools was not run: the pp.all
  comparison above covers all 175 roots against the 4.30 types.

## Counts

Against the 4.30 final commit `f8cfe05b`: 620 Lean files touched under `Chemotaxis/` and `ShiftingHabitat/` (3 new),
10630 insertions and 10227 deletions; the toolchain file, the lakefile and the manifest also changed. Of these,
the port itself (`f8cfe05b` to `8063f0d1`) touched 527 files (4564 insertions, 2761 deletions) and the warning
cleanup (`8063f0d1` to the final commit, including the three splits) 488 files (1757 insertions, 3235 deletions
before the splits). The port repairs followed the classes of `lean433-migration.md` (instance transparency,
`simpa` instance paths, `convert` instance goals, renamed lemmas, private names, binder implicitness); the
warning cleanup classes are the table above.
