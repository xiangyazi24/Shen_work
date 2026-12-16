# Chemotaxis and shifting habitat · refactor report

The [statement inventory](ROOTS.md) and [machine-readable list](roots.txt) cover 174 named roots (139 after the dominance audit at the end of this report) and
127 whole modules. The [README](../../README.md) links 114 paper rows and 32 errata rows to the
source and gives the scope of each result. Repeated rows distinguish hypotheses or evidence for the
same paper item.

## Preservation

Every statement was compared at the original `26bc8cb2` baseline by its pretty-printed kernel
type with all implicit arguments. After composing every rename map (425 changed spellings among the
roots), the type of each of the 174 roots equals the mapped baseline byte for byte, and so does
its axiom list (`propext`, `Classical.choice`, `Quot.sound` only). Every declaration of the 127
whole-module roots, 5,183 in all, is alpha-equal to its mapped baseline. Thirteen compiler-generated
`_aux_` and `_proof_` constants differ in their numbering only. The record is in
[final/gate6.log](final/gate6.log). The headline-type audit
(`check_headline_types.lean`) found no suspicious pattern in the 161 theorem roots. The other 13
roots are definitions or an inductive type, to which it does not apply.

## Size and reachability

The [baseline](BASELINE.md) at `26bc8cb2` has 44,670 graph entries in 2,306 compilable modules,
including generated declarations. Its original umbrella missed 31 modules containing roots.
Three cluster jobs supplied the build, dependency graph and axiom baseline.

[Pruning](PRUNE.md) removed 11 attempts and 902 superseded modules, including nine failures and
three blocked dependents. The tag `archive/pre-refactor` points to the original commit.
The retained modules lost 6,965 source commands covering 9,344 positioned graph entries.
Of 946 modules without reached constants, 33 remain as library material. The uncertain case is
`Chemotaxis.PDE.ConditionalBoundedDomain`, whose estimates apply to arbitrary interval skeletons.
Jobs 21524, 21527, 21534, 21538 and 21543 cover span extraction, repairs and acceptance.

| Revision | Modules | Lines | Declaration starts | Budget settings | Diagnostic lines |
|---|---:|---:|---:|---:|---:|
| 26bc8cb2 | 2,318 | 894,266 | 29,039 | 197 + 16 | 7,472 |
| 46d044f6 | 1,405 | 488,598 | 13,638 | 123 + 15 | 3,399 |
| 99b041b8 | 1,405 | 488,727 | 13,661 | 2 + 0 | 3,399 |
| f5a04cfa | 1,405 | 483,633 | 13,551 | 2 + 0 | 325 |
| ae8c4f38 | 1,405 | 482,018 | 13,555 | 0 + 0 | 0 |
| 20bff20c | 1,405 | 483,407 | 13,530 | 0 + 0 | 0 |
| bdd640de | 1,406 | 483,410 | 13,530 | 0 + 0 | 0 |
| final | 1,406 | 482,296 | 13,530 | 0 + 0 | 0 |

Budgets count heartbeat and instance settings respectively. Recursion overrides were zero.
For comparability the census counts physical lines beginning with a declaration keyword
(including common modifiers), or with a diagnostic command. It can include examples in
comments and omit split commands. Generated constants are counted only in the kernel inventories.

| Directory | Original modules | Original lines | Final modules | Final lines |
|---|---:|---:|---:|---:|
| Analysis | 2 | 430 | 2 | 422 |
| HigherDim | 0 | 0 | 43 | 37,394 |
| PDE | 235 | 101,728 | 105 | 39,786 |
| Paper1 | 601 | 258,348 | 470 | 161,924 |
| Paper2 | 900 | 345,434 | 437 | 147,334 |
| Paper3 | 335 | 120,166 | 297 | 77,239 |
| PaperOne | 76 | 20,800 | 3 | 652 |
| ShiftingHabitat | 16 | 10,181 | 16 | 9,999 |
| SlowChemotaxis | 0 | 0 | 11 | 1,876 |
| Top-level files | 7 | 2,822 | 2 | 1,404 |
| Wiener | 146 | 34,357 | 20 | 4,266 |

The habitat row includes the original Liang modules. The two top-level umbrellas import
1,388 and 16 modules respectively. Shifting habitat uses the dispersal kernel and
wave convolution estimates. Its [model guide](../shifting-habitat/README.md) and
audit remain separate from the trilogy. The withdrawn proposal PDF is absent.

## Default budgets and diagnostics

The [budget inventory](BUDGETS.md) classified 213 settings. Pruning eliminated 74 unreached settings
and one on a diagnostic. Of 138 reached settings, the parallel pass removed 106 directly and
restructured proofs for 21. Its 11 deferred settings were removed after pruning. Integration left
two protected proofs that needed further work, `weighted_sharp_entropy_production_le` and
`minimalSensitivitySecondJet_eq`. Both now elaborate at default limits. The Picard cone argument
uses exponential monotonicity and multiplication of nonnegative bounds. The energy estimate uses
the surviving identity directly. No table certificate was replaced or merely shortened.
The source census found zero line-leading unsafe or native decision commands and zero
`decide +kernel` occurrences at both endpoints.

[Warnings](warnings/WARNINGS.md) fell from 69,538 after pruning to 64,881 and then zero.
The intermediate 45 non-style warnings included 43 duplicated namespaces and two unused binders.
The package retains the Mathlib standard linter set with the header linter disabled, accounting
for 63,671 intermediate diagnostics. A separate [axiom printer](checks/RootAxioms.lean)
replaces in-library queries. Jobs 21533, 21546 and 21553 cover these stages.

## Wrappers and names

Of 597 [wrapper candidates](naming/wrappers.tsv), 535 were retained initially. The 128 keep
rows citing roots include whole-module declarations and signature dependencies.
Of 62 [elaborated comparisons](naming/wrapper-results.tsv), 25 redundant wrappers were removed.
The other 37 comprise 21 definitions or records, 15 targets unavailable where needed and one
further type mismatch.

Job 21557 moved 318 modules, changed 59 namespace families and renamed 1,139 declarations.
Job 21565 [split the libraries](naming/LIBRARY.md) using four prefix changes, three explicit
module titles and four explicit theorem renames. The final pass renamed 328 declarations in
128 modules. See the [plan](naming/renames.tsv), [applied rows](naming/applied.tsv) and
[mathematical exceptions](naming/NAMING.md). Six protected Paper 1 modules had name or reference changes, including the associated
comments. They are `Theorem12LogDerivative`, `Theorem12MeanCoefficients`,
`Theorem12RootObstruction`, `Theorem12WeightedEnergy`,
`WholeLineChiPosWeightedEntropyOrbitDeriv` and `WholeLineConvectiveEscapePDE`.
The remaining protected edits were comment changes
in `Chemotaxis.Wiener.WeightedL1Decisive` and `Chemotaxis.Wiener.WeightedL1Deriv`.

| Previous spelling | Current spelling |
|---|---|
| `paper5ConcreteLu` | `concreteLu` |
| `paper5WeightedPopulation` | `weightedPopulation` |
| `paper5MovingFrameHeatOp` | `movingFrameHeatOp` |
| `paper5MovingFrameHeatGradOp` | `movingFrameHeatGradOp` |
| `paper5A` | `meanA` |
| `paper5B1` | `fluxB1` |
| `paper5B2` | `fluxB2` |
| `paper5B3` | `fluxB3` |
| `paper5B4` | `fluxB4` |
| `paper520B1` | `fluxB1Cap` |
| `paper5MeanCoefficient` | `meanCoefficient` |
| `paper5Sigma` | `waveSigma` |
| `paper531Quadratic` | `weightQuadratic` |
| `paper531RootMinus` | `weightRootMinus` |
| `paper531RootPlus` | `weightRootPlus` |
| `Paper531StabilityBudget` | `WaveStabilityBudget` |
| `paper533VisiblePositiveTerm` | `energyVisiblePositiveTerm` |
| `Paper5WaveStaticNaturalData` | `WaveStaticNaturalData` |
| `paper5WeightedHalfEnergy` | `weightedHalfEnergy` |
| `paper5CorrectedCStarStar` | `correctedCStarStar` |

## Statement-level findings

* **Traveling waves.** Proposition 1.1's quotient threshold collapses to zero at γ = 1 for
  m ≥ 1. The division-free characterization and the vacuity witness are separate roots.
  Lemma 2.1 has abstract instances and L¹ to L∞ estimates, without the full printed family.
  Theorem 1.2 assumes the stable regime. Its positive branch requires α = m + γ − 1 and
  0 < χ < min(1/2, χ*). Neither Theorem 1.2 nor 1.3 covers 1/2 ≤ χ < χ*.
* **Boundedness and global existence.** The former `paper2_chiNeg_unconditional` is
  `paper2_chiNeg_of_positive_logistic`. The nonpositive and negative statements assume positive
  a and b and α, γ ≥ 1. They cannot supply the a = b = 0 branch of Theorem 1.1.
  Theorem 1.2 uses a = 0 or b > 0. Theorem 1.3 needs the identification of K and the
  restriction 2 − 2m < Q* in case IV.
* **Persistence and stabilization.** Proposition 1.2 in its own form, Lemmas 3.2, 3.3, 3.5,
  7.1, A.1, A.7 and A.8 and Corollary 5.1 have conditional statements only. Lemma A.5
  shares the Part I Lemma 2.4 statement. Theorem 2.2's abstract constants require the
  critical Neumann spectrum. The concrete specialization supplies that condition.
  Sup-norm stability assumes equilibrium and linear stability.

## Final verification and remaining work

Job 21566 built both libraries from a clean `.lake` with the Mathlib cache of the pinned
environment. The build completed 9,882 jobs in 1,158 s on ten CPUs with zero errors and zero
warnings ([final/build.log.gz](final/build.log.gz)). The library sources contain no budget option,
no `sorry`, `axiom` or native decision, and no diagnostic command. The `paper5` prefix occurs
nowhere in the library. The provenance scan retains only spellings that name mathematics, grouped
with their reasons in [naming/NAMING.md](naming/NAMING.md).

A second build with `-D Elab.async=false` and one thread per module took 1,103 s
([final/times.tsv](final/times.tsv) lists all 1,406 modules and
[final/slow.tsv](final/slow.tsv) the slowest 30). The platform guidelines are about 60 s per
declaration and 100 s per module. Three modules exceed the module figure.

| Module | Seconds |
|---|---:|
| `Chemotaxis.HigherDim.Existence.HeatOperator` | 168.4 |
| `Chemotaxis.HigherDim.Existence.ApproximateOperator` | 154.4 |
| `Chemotaxis.HigherDim.Existence.Duhamel` | 101.7 |

The five modules over 60 s were rerun with `profiler.threshold=60000`. No declaration in them
reached 60 s ([final](final) holds the `.profile` files); typeclass inference accounts for
43 to 80 s of each of the three slowest, so they are split by declaration in the port to the
newer toolchain, where the timing is measured again. The debt list is empty: every budget setting was
removed or restructured and no declaration remains outside the default limits.
The `ring` fallback messages (`Try this: ring_nf`) in `TravelingWaveEstimates` are information, not warnings.

Final source commit: see `git log` on branch `refactor`; the statement and axiom lists above refer
to the source tree at that commit.

## Port to Lean 4.33.1

The Prove2Me platform offers only Lean 4.33.1 with Mathlib `0df444a`, so the sources were ported from the
4.30 final commit `f8cfe05b`. Records, tables and logs are in [port/PORT.md](port/PORT.md). Summary:

* A clean build of both libraries completed 10,113 jobs in 1,371 s with zero errors and zero warnings. A
  single-threaded timing build with `-D Elab.async=false` also had zero messages.
* The warning cleanup changed proofs only. No `set_option`, `sorry`, `axiom` or `native_decide` was added, and
  the lakefile options are unchanged.
* Twenty-eight proposition-valued definitions became theorems; PORT.md lists them.
* The three modules over 100 s were split by declaration: `HeatOperator`, `ApproximateOperator` and
  `TravelingWaveEstimates`. No declaration reaches 60 s.
* All 175 roots depend on exactly `propext`, `Classical.choice` and `Quot.sound`, as on 4.30.
* The pp.all types of 163 roots are byte-equal to the 4.30 types. The other 12 differ only in instance spelling:
  all 12 print the natural power on ℝ through `NPow.toPow`/`Monoid.toNPow` instead of `Monoid.toPow`, and one of
  them also reaches the real ring instance by a different path. No root statement changed.

## Dominance and label audit (after the port)

The refactor had frozen every README and ERRATA row as a root and merged only equivalent statements, so 40 of 65 paper
items carried several roots. The audit in [dominance/AUDIT.md](dominance/AUDIT.md) classified the 143 rows of those
items as headline, dominated, distinct or auxiliary, and checked every root's status label against its Lean statement
and the printed item.

* 35 roots are implied by another root. Each implication is a Lean `example` in
  [dominance/checks.lean](dominance/checks.lean); all 38 examples compiled with no message (one cluster check). The
  35 rows moved to the "Demoted roots" section of ROOTS.md and out of `roots.txt` (174 → 139 named roots); their
  declarations stay, already published, with a docstring naming the implying root.
* 81 labels were corrected in ROOTS.md and the README. Eleven items whose only statement carries no content (the
  conclusion is a hypothesis, a hypothesis is false, or the statement is a tautology) are listed as not formalized.
* Five ERRATA citations were corrected (Part II Theorem 1.2 headline, the case (iv) witness tuple, E8).
* The two encodings of the interval system, `intervalDomain` and `intervalDomainM`, coincide at m = 1; solution
  transports exist in both directions, and the compiled transport examples demote the m = 1 `intervalDomain` rows of
  Part III Theorems 2.3 and 2.4. Part III Theorem 2.5 keeps both encodings because their threshold formulas differ.

Added after the port: the sharp Neumann Poincaré inequality on (0,1), which brings Part III Theorem 2.5(i) to the
printed threshold 2√(μλ*) with λ* = π² (`intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula_sharp`,
`intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula_sharp`), and the parabolic–elliptic form of the m = 3
counterexample (`minimal_equilibrium_global_stability_false_m3_elliptic`); both build with zero warnings and depend
only on `propext`, `Classical.choice` and `Quot.sound`.
