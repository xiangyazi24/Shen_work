# Compiler warnings on the pruned tree

## Zero-warning verification

The pass starting at `f5a04cfa` removed both remaining budget overrides and 325 axiom
queries in 54 modules. The independent [root check](../checks/RootAxioms.lean) already
listed exactly the 175 baseline targets in order. The source scan found no remaining
budget settings, diagnostic commands or lines over 100 characters under `ShenWork/`.
Only the Mathlib header check was switched off. The standard set remains enabled.

| Diagnostic | Before | After |
|---|---:|---:|
| `dupNamespace` | 43 | 0 |
| `unusedVariables` | 2 | 0 |
| `flexible` | 79 | 0 |
| `style.cdot` | 2 | 0 |
| `style.emptyLine` | 39 | 0 |
| `style.header` | 63,671 | 0 (disabled) |
| `style.lambdaSyntax` | 2 | 0 |
| `style.longLine` | 434 | 0 |
| `style.maxHeartbeats` | 1 | 0 |
| `style.missingEnd` | 2 | 0 |
| `style.multiGoal` | 86 | 0 |
| `style.setOption` | 1 | 0 |
| `style.show` | 243 | 0 |
| `style.whitespace` | 275 | 0 |
| `unusedDecidableInType` | 1 | 0 |
| **Total** | **64,881** | **0** |

The [rename ledger](../naming/renames.tsv) records the move from `ShenWork.GWA.GWA`
to `ShenWork.GWA.Space` including generated names. Seven unprotected theorem names were
shortened to fit the line limit at their declaration and use sites. Four identifiers alone
exceeded 100 characters. The constructive involution theorem moved to
`Decidable.even_card_of_involution`, retaining its original instance argument and dropping
the local `classical` command. The two unused existential binders became `_src` and `_D`.

Job 21553 checked the two default-budget proofs synchronously with one thread and
`Elab.async=false`. The first integrated build completed with 44 warnings. The
[second build](zero.build.gz) completed all 9,880 tasks with zero errors and warnings.
Both the 175 printed types with sorted axioms and the separate axiom output matched
the original byte streams. The [receipt](zero.txt) records the checks.

The [protected type printer](protected_types.py) imports all 127 protected modules directly.
It selects 4,294 names from the Stage 1 graph, normalizes binder names, and prints each
universe parameter list and type with `pp.all`. All records matched the original compiled
environment from job 21518. The four new private lemmas have no Stage 1 counterpart.
Their types matched separate single-thread compilations of the two budget repairs against
the original imports. The [list of edited protected modules](protected-edits.txt) covers
all 62 protected paths changed since `f5a04cfa`. No protected declaration was removed. The 61 renamed types also matched after mapping
constant names and normalizing whitespace in the printed output.

## Previous pass at `f5a04cfa`

### Scope and evidence

- The starting point was `46d044f6`. The budget pass at `99b041b8` adapted the changes from `84e70bb9` through `6f4a1001`. The energy estimate uses the surviving frontier identity directly. The Picard cone proof uses exponential monotonicity and multiplication of nonnegative bounds.
- The pruned tree had 138 settings. The nine [debt modules](debt.txt) lost all eleven settings and were checked again with `Elab.async=false`. The two remaining settings are unchanged from the pruned tree. Removing them caused deterministic timeouts at 200,000 heartbeats in the protected proofs below. The upstream fixes introduce four new private declarations in these modules, outside the permitted edits.
- [All protected edits](protected.patch) are listed against `46d044f6` by file and hunk. The 15 files contain only budget removals and proof edits.
- The library lost 2,971 active axiom queries and two checks outside the protected modules. Removing the only exit also removed its unreachable experimental tail in `BrouwerNDimFreudenthal`, retained in Git. The 325 queries in 54 protected modules remain. The [independent check](../checks/RootAxioms.lean) prints all 175 roots in baseline order.
- Job 21546 ran the [baseline](baseline.build.gz) and [final build](final.build.gz) with the project options. The [classifier](classify.py) counts each emitted warning, including repetitions. Only the style options and additional linters enabled exclusively by the pinned Mathlib standard set count as style. The default namespace linter counts as non-style.

| Protected proof | Original setting | Default attempt |
|---|---|---|
| `WholeLineChiPosWeightedEntropyDissipation.weighted_sharp_entropy_production_le` | file, 1,000,000 | `isDefEq` at 959, `whnf` at 631 |
| `MinimalSteadyWADirection.minimalSensitivitySecondJet_eq` | local, 1,000,000 | `whnf` at 1511 |

### Verification and remaining diagnostics

The two builds each completed 9,880 tasks. Both runs reproduced the 175 type records with sorted axioms and the separate printed axioms byte for byte. The final run also reproduced both types and axiom sets for the two holder kernel theorems in `WavePaperRotheProducer` after spelling the same named universal binder with a dependent arrow. All 1,405 final source hashes matched the allocated build tree. See the [receipt](verification.txt).

The non-style total fell from 720 to 45. The default `dupNamespace` linter reports 43 declarations including constructors and projections of `ShenWork.GWA.GWA` in `Wiener/GWA/Basic.lean`. Renaming the namespace would change public names. The other two warnings concern existential binders in statements, `src` in `Paper2/IntervalDomainPdeUProducer.lean:88` and `D` in `Paper2/IntervalConjugatePicardFloorCoreInhabit.lean:376`. The latter is the only remaining warning in the nine synchronous module checks. No new linter suppression was added. Where statement hypotheses were redundant, proofs retain the original arguments through anonymous local facts.

## Baseline

69,721 warnings including 720 non-style and 69,001 style warnings.

| Kind | Group | Count | Example |
|---|---|---:|---|
| `#exit` | Compiler | 1 | `ShenWork/Paper1/BrouwerNDimFreudenthal.lean:2166:0` |
| `deprecated` | Compiler | 86 | `ShenWork/PDE/LeibnizRule.lean:78:4` |
| `linter.deprecated.module` | Compiler | 1 | `ShenWork/Paper3/StaticWAProjections.lean:3:7` |
| `linter.dupNamespace` | Compiler | 43 | `ShenWork/Wiener/GWA/Basic.lean:144:10` |
| `linter.unnecessarySeqFocus` | Compiler | 177 | `ShenWork/PDE/LeibnizRule.lean:50:46` |
| `linter.unnecessarySimpa` | Compiler | 52 | `ShenWork/PDE/LeibnizRule.lean:319:14` |
| `linter.unreachableTactic` | Compiler | 24 | `ShenWork/Paper3/IntervalDomainRouteAFluxL2.lean:236:17` |
| `linter.unusedSectionVars` | Compiler | 11 | `ShenWork/Paper1/WholeLineChiPosWeightedEntropyProducer.lean:134:0` |
| `linter.unusedSimpArgs` | Compiler | 94 | `ShenWork/Defs.lean:317:41` |
| `linter.unusedTactic` | Compiler | 33 | `ShenWork/Defs.lean:390:12` |
| `linter.unusedVariables` | Compiler | 192 | `ShenWork/Defs.lean:490:43` |
| `tactic suggestion` | Compiler | 6 | `ShenWork/Paper1/BrouwerCube.lean:490:4` |
| `linter.flexible` | Style | 79 | `ShenWork/Paper1/Statements.lean:1519:2` |
| `linter.style.cdot` | Style | 2 | `ShenWork/Paper1/WholeLinePhysicalMildUniqueness.lean:707:12` |
| `linter.style.emptyLine` | Style | 39 | `ShenWork/PDE/ConditionalBoundedDomain.lean:27:0` |
| `linter.style.header` | Style | 67815 | `ShenWork/Analysis/UniformGronwall.lean:1:1` |
| `linter.style.lambdaSyntax` | Style | 2 | `ShenWork/Paper2/IntervalDuhamelIntegrability.lean:449:24` |
| `linter.style.longLine` | Style | 455 | `ShenWork/Defs.lean:457:100` |
| `linter.style.maxHeartbeats` | Style | 1 | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1511:0` |
| `linter.style.missingEnd` | Style | 2 | `ShenWork/Paper1/WaveRotheStep.lean:369:0` |
| `linter.style.multiGoal` | Style | 86 | `ShenWork/Liang/FiniteBlockSpreading.lean:630:8` |
| `linter.style.setOption` | Style | 1 | `ShenWork/Paper1/WholeLineChiPosWeightedEntropyDissipation.lean:15:0` |
| `linter.style.show` | Style | 243 | `ShenWork/PDE/LeibnizRule.lean:428:6` |
| `linter.style.whitespace` | Style | 275 | `ShenWork/Paper2/IntervalDomainMinPersistenceAtoms.lean:202:39` |
| `linter.unusedDecidableInType` | Style | 1 | `ShenWork/Paper1/BrouwerNDimComplete.lean:71:0` |

### By directory

| Directory | Kind | Count | Example |
|---|---|---:|---|
| `ShenWork` | `linter.style.header` | 27 | `ShenWork/Defs.lean:2:0` |
| `ShenWork` | `linter.style.longLine` | 5 | `ShenWork/Defs.lean:457:100` |
| `ShenWork` | `linter.unusedSimpArgs` | 7 | `ShenWork/Defs.lean:317:41` |
| `ShenWork` | `linter.unusedTactic` | 4 | `ShenWork/Defs.lean:390:12` |
| `ShenWork` | `linter.unusedVariables` | 1 | `ShenWork/Defs.lean:490:43` |
| `ShenWork/Analysis` | `linter.style.header` | 1 | `ShenWork/Analysis/UniformGronwall.lean:1:1` |
| `ShenWork/Liang` | `linter.style.multiGoal` | 5 | `ShenWork/Liang/FiniteBlockSpreading.lean:630:8` |
| `ShenWork/PDE` | `deprecated` | 9 | `ShenWork/PDE/LeibnizRule.lean:78:4` |
| `ShenWork/PDE` | `linter.flexible` | 8 | `ShenWork/PDE/HeatKernelGradientEstimates.lean:342:4` |
| `ShenWork/PDE` | `linter.style.emptyLine` | 13 | `ShenWork/PDE/ConditionalBoundedDomain.lean:27:0` |
| `ShenWork/PDE` | `linter.style.header` | 5640 | `ShenWork/PDE/LeibnizRule.lean:2:0` |
| `ShenWork/PDE` | `linter.style.longLine` | 45 | `ShenWork/PDE/IntervalNeumannFullKernel.lean:506:100` |
| `ShenWork/PDE` | `linter.style.multiGoal` | 4 | `ShenWork/PDE/HeatSemigroup.lean:1973:2` |
| `ShenWork/PDE` | `linter.style.show` | 33 | `ShenWork/PDE/LeibnizRule.lean:428:6` |
| `ShenWork/PDE` | `linter.style.whitespace` | 5 | `ShenWork/PDE/IntervalSourceDecayQuantitative.lean:28:20` |
| `ShenWork/PDE` | `linter.unnecessarySeqFocus` | 4 | `ShenWork/PDE/LeibnizRule.lean:50:46` |
| `ShenWork/PDE` | `linter.unnecessarySimpa` | 11 | `ShenWork/PDE/LeibnizRule.lean:319:14` |
| `ShenWork/PDE` | `linter.unusedSimpArgs` | 11 | `ShenWork/PDE/LeibnizRule.lean:97:27` |
| `ShenWork/PDE` | `linter.unusedTactic` | 2 | `ShenWork/PDE/IntervalFullKernelGradientTiling.lean:115:58` |
| `ShenWork/PDE` | `linter.unusedVariables` | 23 | `ShenWork/PDE/IntervalDomainExistence.lean:1192:25` |
| `ShenWork/Paper1` | `#exit` | 1 | `ShenWork/Paper1/BrouwerNDimFreudenthal.lean:2166:0` |
| `ShenWork/Paper1` | `deprecated` | 15 | `ShenWork/Paper1/Statements.lean:5846:2` |
| `ShenWork/Paper1` | `linter.flexible` | 6 | `ShenWork/Paper1/Statements.lean:1519:2` |
| `ShenWork/Paper1` | `linter.style.cdot` | 1 | `ShenWork/Paper1/WholeLinePhysicalMildUniqueness.lean:707:12` |
| `ShenWork/Paper1` | `linter.style.emptyLine` | 10 | `ShenWork/Paper1/Theorem12RootObstruction.lean:202:0` |
| `ShenWork/Paper1` | `linter.style.header` | 9833 | `ShenWork/Paper1/Statements.lean:2:0` |
| `ShenWork/Paper1` | `linter.style.longLine` | 37 | `ShenWork/Paper1/WaveFrozenEllipticDep.lean:415:100` |
| `ShenWork/Paper1` | `linter.style.missingEnd` | 1 | `ShenWork/Paper1/WaveRotheStep.lean:369:0` |
| `ShenWork/Paper1` | `linter.style.multiGoal` | 66 | `ShenWork/Paper1/BrouwerCube.lean:576:4` |
| `ShenWork/Paper1` | `linter.style.setOption` | 1 | `ShenWork/Paper1/WholeLineChiPosWeightedEntropyDissipation.lean:15:0` |
| `ShenWork/Paper1` | `linter.style.show` | 27 | `ShenWork/Paper1/Statements.lean:6605:8` |
| `ShenWork/Paper1` | `linter.unnecessarySeqFocus` | 85 | `ShenWork/Paper1/Statements.lean:4794:22` |
| `ShenWork/Paper1` | `linter.unnecessarySimpa` | 25 | `ShenWork/Paper1/Statements.lean:4012:8` |
| `ShenWork/Paper1` | `linter.unreachableTactic` | 10 | `ShenWork/Paper1/WholeLineChiPosSharpEntropyDissipation.lean:204:71` |
| `ShenWork/Paper1` | `linter.unusedDecidableInType` | 1 | `ShenWork/Paper1/BrouwerNDimComplete.lean:71:0` |
| `ShenWork/Paper1` | `linter.unusedSectionVars` | 1 | `ShenWork/Paper1/WholeLineChiPosWeightedEntropyProducer.lean:134:0` |
| `ShenWork/Paper1` | `linter.unusedSimpArgs` | 24 | `ShenWork/Paper1/Statements.lean:1519:8` |
| `ShenWork/Paper1` | `linter.unusedTactic` | 12 | `ShenWork/Paper1/WholeLineChiPosSharpEntropyDissipation.lean:204:71` |
| `ShenWork/Paper1` | `linter.unusedVariables` | 59 | `ShenWork/Paper1/Statements.lean:3110:5` |
| `ShenWork/Paper1` | `tactic suggestion` | 3 | `ShenWork/Paper1/BrouwerCube.lean:490:4` |
| `ShenWork/Paper2` | `deprecated` | 34 | `ShenWork/Paper2/Statements.lean:1202:2` |
| `ShenWork/Paper2` | `linter.flexible` | 62 | `ShenWork/Paper2/IntervalDuhamelIntegrability.lean:186:4` |
| `ShenWork/Paper2` | `linter.style.emptyLine` | 16 | `ShenWork/Paper2/IntervalMildPicard.lean:135:0` |
| `ShenWork/Paper2` | `linter.style.header` | 38292 | `ShenWork/Paper2/Defs.lean:2:0` |
| `ShenWork/Paper2` | `linter.style.lambdaSyntax` | 2 | `ShenWork/Paper2/IntervalDuhamelIntegrability.lean:449:24` |
| `ShenWork/Paper2` | `linter.style.longLine` | 263 | `ShenWork/Paper2/IntervalDomainL2UEnergyCombine.lean:1079:100` |
| `ShenWork/Paper2` | `linter.style.missingEnd` | 1 | `ShenWork/Paper2/IntervalPicardLimitCoeffConv.lean:271:0` |
| `ShenWork/Paper2` | `linter.style.multiGoal` | 9 | `ShenWork/Paper2/IntervalChiNegTrajBanachFinal.lean:79:6` |
| `ShenWork/Paper2` | `linter.style.show` | 120 | `ShenWork/Paper2/IntervalDomainSliceMaxDini.lean:97:4` |
| `ShenWork/Paper2` | `linter.style.whitespace` | 270 | `ShenWork/Paper2/IntervalDomainMinPersistenceAtoms.lean:202:39` |
| `ShenWork/Paper2` | `linter.unnecessarySeqFocus` | 60 | `ShenWork/Paper2/IntervalDomainMLpEnergy.lean:532:41` |
| `ShenWork/Paper2` | `linter.unnecessarySimpa` | 7 | `ShenWork/Paper2/IntervalDomainMLpEnergy.lean:235:4` |
| `ShenWork/Paper2` | `linter.unreachableTactic` | 6 | `ShenWork/Paper2/IntervalTruncatedPositiveTimeLipschitz.lean:1235:12` |
| `ShenWork/Paper2` | `linter.unusedSimpArgs` | 39 | `ShenWork/Paper2/IntervalDomainSupNormMaxPrinciple.lean:39:52` |
| `ShenWork/Paper2` | `linter.unusedTactic` | 7 | `ShenWork/Paper2/IntervalMildPicard.lean:166:4` |
| `ShenWork/Paper2` | `linter.unusedVariables` | 86 | `ShenWork/Paper2/Statements.lean:1193:5` |
| `ShenWork/Paper2` | `tactic suggestion` | 2 | `ShenWork/Paper2/IntervalDomainGlueExtension.lean:225:2` |
| `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence` | `linter.style.header` | 14 | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/SingularConvolution.lean:1:1` |
| `ShenWork/Paper3` | `deprecated` | 27 | `ShenWork/Paper3/IntervalDomainTailReactionCoercivity.lean:278:2` |
| `ShenWork/Paper3` | `linter.deprecated.module` | 1 | `ShenWork/Paper3/StaticWAProjections.lean:3:7` |
| `ShenWork/Paper3` | `linter.flexible` | 3 | `ShenWork/Paper3/IntervalDomainClassicalRestartPointwise.lean:236:6` |
| `ShenWork/Paper3` | `linter.style.cdot` | 1 | `ShenWork/Paper3/IntervalDomainPowerSourceMassGap.lean:113:2` |
| `ShenWork/Paper3` | `linter.style.header` | 13848 | `ShenWork/Paper3/Statements.lean:2:0` |
| `ShenWork/Paper3` | `linter.style.longLine` | 105 | `ShenWork/Paper3/IntervalDomainExplicitPositiveTimeC1.lean:465:100` |
| `ShenWork/Paper3` | `linter.style.maxHeartbeats` | 1 | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1511:0` |
| `ShenWork/Paper3` | `linter.style.multiGoal` | 2 | `ShenWork/Paper3/IntervalDomainPowerSourceMassGap.lean:41:2` |
| `ShenWork/Paper3` | `linter.style.show` | 40 | `ShenWork/Paper3/IntervalDomainMRectangleBoundarySlopes.lean:123:6` |
| `ShenWork/Paper3` | `linter.unnecessarySeqFocus` | 28 | `ShenWork/Paper3/IntervalDomainMRectangleInteriorSlopes.lean:186:23` |
| `ShenWork/Paper3` | `linter.unnecessarySimpa` | 8 | `ShenWork/Paper3/IntervalDomainRectangleLogGap.lean:469:6` |
| `ShenWork/Paper3` | `linter.unreachableTactic` | 8 | `ShenWork/Paper3/IntervalDomainRouteAFluxL2.lean:236:17` |
| `ShenWork/Paper3` | `linter.unusedSimpArgs` | 9 | `ShenWork/Paper3/IntervalDomainTailReactionCoercivity.lean:431:30` |
| `ShenWork/Paper3` | `linter.unusedTactic` | 8 | `ShenWork/Paper3/IntervalDomainRouteAFluxL2.lean:236:17` |
| `ShenWork/Paper3` | `linter.unusedVariables` | 19 | `ShenWork/Paper3/IntervalDomainTailReactionCoercivity.lean:187:5` |
| `ShenWork/Paper3` | `tactic suggestion` | 1 | `ShenWork/Paper3/IntervalDomainTailHolderCompactness.lean:79:6` |
| `ShenWork/PaperOne` | `linter.style.header` | 155 | `ShenWork/PaperOne/WholeLineConvolutionDifferentiation.lean:1:1` |
| `ShenWork/PaperOne` | `linter.unnecessarySimpa` | 1 | `ShenWork/PaperOne/WeakRegularity1D.lean:119:4` |
| `ShenWork/Wiener` | `deprecated` | 1 | `ShenWork/Wiener/WeightedL1Eval.lean:163:8` |
| `ShenWork/Wiener` | `linter.style.show` | 20 | `ShenWork/Wiener/WeightedL1Algebra.lean:205:4` |
| `ShenWork/Wiener` | `linter.unusedSimpArgs` | 4 | `ShenWork/Wiener/WeightedL1Eval.lean:457:27` |
| `ShenWork/Wiener` | `linter.unusedVariables` | 4 | `ShenWork/Wiener/WeightedL1Operators.lean:102:54` |
| `ShenWork/Wiener/EWA` | `linter.style.header` | 5 | `ShenWork/Wiener/EWA/CoeffBridge.lean:10:7` |
| `ShenWork/Wiener/GWA` | `linter.dupNamespace` | 43 | `ShenWork/Wiener/GWA/Basic.lean:144:10` |
| `ShenWork/Wiener/GWA` | `linter.style.show` | 3 | `ShenWork/Wiener/GWA/Basic.lean:228:4` |
| `ShenWork/Wiener/GWA` | `linter.unusedSectionVars` | 10 | `ShenWork/Wiener/GWA/Basic.lean:52:0` |
## Input to the zero-warning pass

64,881 warnings including 45 non-style and 64,836 style warnings.

| Kind | Group | Count | Example |
|---|---|---:|---|
| `linter.dupNamespace` | Compiler | 43 | `ShenWork/Wiener/GWA/Basic.lean:154:10` |
| `linter.unusedVariables` | Compiler | 2 | `ShenWork/Paper2/IntervalDomainPdeUProducer.lean:88:23` |
| `linter.flexible` | Style | 79 | `ShenWork/PDE/HeatKernelGradientEstimates.lean:342:4` |
| `linter.style.cdot` | Style | 2 | `ShenWork/Paper3/IntervalDomainPowerSourceMassGap.lean:113:2` |
| `linter.style.emptyLine` | Style | 39 | `ShenWork/PDE/ConditionalBoundedDomain.lean:27:0` |
| `linter.style.header` | Style | 63671 | `ShenWork/Analysis/UniformGronwall.lean:1:1` |
| `linter.style.lambdaSyntax` | Style | 2 | `ShenWork/Paper2/IntervalDuhamelIntegrability.lean:449:24` |
| `linter.style.longLine` | Style | 434 | `ShenWork/PDE/IntervalChemFluxLipschitz.lean:153:100` |
| `linter.style.maxHeartbeats` | Style | 1 | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1509:0` |
| `linter.style.missingEnd` | Style | 2 | `ShenWork/Paper1/WaveRotheStep.lean:370:0` |
| `linter.style.multiGoal` | Style | 86 | `ShenWork/Liang/FiniteBlockSpreading.lean:630:8` |
| `linter.style.setOption` | Style | 1 | `ShenWork/Paper1/WholeLineChiPosWeightedEntropyDissipation.lean:15:0` |
| `linter.style.show` | Style | 243 | `ShenWork/Paper2/IntervalDomainSliceMaxDini.lean:97:4` |
| `linter.style.whitespace` | Style | 275 | `ShenWork/Paper2/IntervalDomainMinPersistenceAtoms.lean:202:39` |
| `linter.unusedDecidableInType` | Style | 1 | `ShenWork/Paper1/BrouwerNDimComplete.lean:71:0` |

### By directory

| Directory | Kind | Count | Example |
|---|---|---:|---|
| `ShenWork` | `linter.style.header` | 27 | `ShenWork/Defs.lean:2:0` |
| `ShenWork` | `linter.style.longLine` | 5 | `ShenWork/Defs.lean:455:100` |
| `ShenWork/Analysis` | `linter.style.header` | 1 | `ShenWork/Analysis/UniformGronwall.lean:1:1` |
| `ShenWork/Liang` | `linter.style.multiGoal` | 5 | `ShenWork/Liang/FiniteBlockSpreading.lean:630:8` |
| `ShenWork/PDE` | `linter.flexible` | 8 | `ShenWork/PDE/HeatKernelGradientEstimates.lean:342:4` |
| `ShenWork/PDE` | `linter.style.emptyLine` | 13 | `ShenWork/PDE/ConditionalBoundedDomain.lean:27:0` |
| `ShenWork/PDE` | `linter.style.header` | 5622 | `ShenWork/PDE/HeatSemigroup.lean:2:0` |
| `ShenWork/PDE` | `linter.style.longLine` | 44 | `ShenWork/PDE/IntervalChemFluxLipschitz.lean:153:100` |
| `ShenWork/PDE` | `linter.style.multiGoal` | 4 | `ShenWork/PDE/HeatSemigroup.lean:1973:2` |
| `ShenWork/PDE` | `linter.style.show` | 33 | `ShenWork/PDE/IntervalTimeSoftClamp.lean:90:2` |
| `ShenWork/PDE` | `linter.style.whitespace` | 5 | `ShenWork/PDE/IntervalFullKernelSecondDerivCtheta.lean:310:60` |
| `ShenWork/Paper1` | `linter.flexible` | 6 | `ShenWork/Paper1/Statements.lean:1516:2` |
| `ShenWork/Paper1` | `linter.style.cdot` | 1 | `ShenWork/Paper1/WholeLinePhysicalMildUniqueness.lean:707:12` |
| `ShenWork/Paper1` | `linter.style.emptyLine` | 10 | `ShenWork/Paper1/Theorem12RootObstruction.lean:202:0` |
| `ShenWork/Paper1` | `linter.style.header` | 8804 | `ShenWork/Paper1/Sperner.lean:2:0` |
| `ShenWork/Paper1` | `linter.style.longLine` | 21 | `ShenWork/Paper1/Statements.lean:4021:100` |
| `ShenWork/Paper1` | `linter.style.missingEnd` | 1 | `ShenWork/Paper1/WaveRotheStep.lean:370:0` |
| `ShenWork/Paper1` | `linter.style.multiGoal` | 66 | `ShenWork/Paper1/BrouwerCube.lean:575:4` |
| `ShenWork/Paper1` | `linter.style.setOption` | 1 | `ShenWork/Paper1/WholeLineChiPosWeightedEntropyDissipation.lean:15:0` |
| `ShenWork/Paper1` | `linter.style.show` | 27 | `ShenWork/Paper1/BrouwerNDimFreudenthal.lean:1165:6` |
| `ShenWork/Paper1` | `linter.unusedDecidableInType` | 1 | `ShenWork/Paper1/BrouwerNDimComplete.lean:71:0` |
| `ShenWork/Paper2` | `linter.flexible` | 62 | `ShenWork/Paper2/IntervalDomainLpEnergyFrontiers.lean:524:4` |
| `ShenWork/Paper2` | `linter.style.emptyLine` | 16 | `ShenWork/Paper2/IntervalMildPicard.lean:136:0` |
| `ShenWork/Paper2` | `linter.style.header` | 36902 | `ShenWork/Paper2/Defs.lean:2:0` |
| `ShenWork/Paper2` | `linter.style.lambdaSyntax` | 2 | `ShenWork/Paper2/IntervalDuhamelIntegrability.lean:449:24` |
| `ShenWork/Paper2` | `linter.style.longLine` | 260 | `ShenWork/Paper2/IntervalChemFluxCosineDivergence.lean:64:100` |
| `ShenWork/Paper2` | `linter.style.missingEnd` | 1 | `ShenWork/Paper2/IntervalPicardLimitCoeffConv.lean:271:0` |
| `ShenWork/Paper2` | `linter.style.multiGoal` | 9 | `ShenWork/Paper2/IntervalDomainMChiNonposBound.lean:164:10` |
| `ShenWork/Paper2` | `linter.style.show` | 120 | `ShenWork/Paper2/IntervalDomainSliceMaxDini.lean:97:4` |
| `ShenWork/Paper2` | `linter.style.whitespace` | 270 | `ShenWork/Paper2/IntervalDomainMinPersistenceAtoms.lean:202:39` |
| `ShenWork/Paper2` | `linter.unusedVariables` | 2 | `ShenWork/Paper2/IntervalDomainPdeUProducer.lean:88:23` |
| `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence` | `linter.style.header` | 14 | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/SingularConvolution.lean:1:1` |
| `ShenWork/Paper3` | `linter.flexible` | 3 | `ShenWork/Paper3/IntervalDomainClassicalRestartPointwise.lean:236:6` |
| `ShenWork/Paper3` | `linter.style.cdot` | 1 | `ShenWork/Paper3/IntervalDomainPowerSourceMassGap.lean:113:2` |
| `ShenWork/Paper3` | `linter.style.header` | 12042 | `ShenWork/Paper3/IntervalDomainSmoothingBound.lean:2:0` |
| `ShenWork/Paper3` | `linter.style.longLine` | 104 | `ShenWork/Paper3/IntervalDomainPersistenceActualLinearBoundaryRight.lean:27:100` |
| `ShenWork/Paper3` | `linter.style.maxHeartbeats` | 1 | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1509:0` |
| `ShenWork/Paper3` | `linter.style.multiGoal` | 2 | `ShenWork/Paper3/IntervalDomainPowerSourceMassGap.lean:41:2` |
| `ShenWork/Paper3` | `linter.style.show` | 40 | `ShenWork/Paper3/IntervalDomainNegativeSensitivityMaxDecay.lean:64:6` |
| `ShenWork/PaperOne` | `linter.style.header` | 239 | `ShenWork/PaperOne/WholeLineDiffusionIBPDecay.lean:2:0` |
| `ShenWork/Wiener` | `linter.style.header` | 13 | `ShenWork/Wiener/WeightedL1Operators.lean:1:1` |
| `ShenWork/Wiener` | `linter.style.show` | 20 | `ShenWork/Wiener/WeightedL1Algebra.lean:205:4` |
| `ShenWork/Wiener/EWA` | `linter.style.header` | 6 | `ShenWork/Wiener/EWA/BinomialCoeffBound.lean:1:1` |
| `ShenWork/Wiener/GWA` | `linter.dupNamespace` | 43 | `ShenWork/Wiener/GWA/Basic.lean:154:10` |
| `ShenWork/Wiener/GWA` | `linter.style.header` | 1 | `ShenWork/Wiener/GWA/Basic.lean:1:1` |
| `ShenWork/Wiener/GWA` | `linter.style.show` | 3 | `ShenWork/Wiener/GWA/Basic.lean:241:4` |
