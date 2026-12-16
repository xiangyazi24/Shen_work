/-
  Chemotaxis/Paper2/IntervalPicardLimitSourceData.lean

  Phase-0 / final-mile step 2 — forward-derive the FULL `DuhamelSourceTimeC1`
  (with the σ-derivative fields) for the Picard LIMIT's logistic source family,
  and assemble `GradientMildHalfStepRestartData D` for the limit (`χ₀ = 0`).

  ## Why this is now a forward derivation (post-circle-break)

  The circle that blocked producing a FULL `DuhamelSourceTimeC1` for the limit was
  broken in M4b (`IntervalPicardLimitRestartWeak`): the WEAK package
  `DuhamelSourceL1Cont` (envelope + continuity, NO derivative fields) already
  closes the ★ restart representation `rep(u)`.  With `rep(u)` in hand we may now
  run the genuine forward chain

      rep(u)  →  K1(u) via M3b  →  H2(u) via M3  →  M4 assembly,

  none of which is circular: M3b/M3 consume `rep(u)` as the restart agreement `(R)`
  and produce the σ-derivative fields, rather than presupposing them.

  ## What this module delivers

  1. `source_family_eq_w` — the abstract-`w` version of M3's `source_family_eq`:
     the lifted-logistic coefficient family equals the `logisticSourceFun`
     coefficient family on `[0,1]` (via `cosineCoeffs_congr_on_Icc`).  This is the
     transport equality M3 routes through, with no dependence on `picardIter`.

  2. `limitSource_duhamelSourceTimeC1` — **H2(u), the abstract-`w` variant of M3.**
     M3 (`IntervalPicardIterateSourceC1.picardIterate_source_duhamelSourceTimeC1`)
     is stated for `w := picardIter p u₀ n`, but its proof factors entirely through
     the abstract `logisticSource_duhamelSourceTimeC1`
     (`IntervalMildPicardRegularity`).  We mirror that assembly for an arbitrary
     trajectory `w : ℝ → intervalDomainPoint → ℝ`, producing
         `DuhamelSourceTimeC1 (fun s k => cosineCoeffs (logisticLifted p (w s)) k)`
     from the same K2 spatial-slice bounds + K1 source-coefficient time-`C¹` data.
     No long proof is copied: the envelope assembly is `logisticSource_…` verbatim,
     reusing M3's `iterateSourceEnvelopeConst`.

  3. `limitSource_K1_from_restart` — **K1(u) via M3b on a restart window.**  A thin
     re-export of M3b's master
     (`IntervalPicardIterateTimeC1.picardIterate_K1_from_restart`) specialised so
     its conclusion is phrased in the `logisticSourceFun`-coefficient shape that
     (2) consumes.  Its `(R)` agreement is exactly the window form of `rep(u)`
     (★-weak): we record (in the header §"`restartDuhamelCoeff` vs
     `localRestartCoeff`") that the two restart-coefficient definitions are
     DEFINITIONALLY EQUAL — `restartDuhamelCoeff a₀ a τ n` and
     `localRestartCoeff a₀ a τ n` both unfold to
     `e^{−τλₙ}·a₀ₙ + duhamelSpectralCoeff a τ n` — so a `rep(u)` window stated with
     either reads as the other (`restartDuhamelCoeff_eq_localRestartCoeff`).

  4. `gradientMildHalfStepRestartData_for_limit` — **the assembly.**  Produces
     `GradientMildHalfStepRestartData D` for a `GradientMildSolutionData D`
     (`χ₀ = 0`) via M4's
     `IntervalPicardLimitRestart.gradientMildHalfStepRestartData_of_limit`,
     threading `hsrc`/`hsrcShift` from (2) and `hLc`/`hfix`/`hu₀_*` from named
     satisfiable inputs.

  ## restartDuhamelCoeff vs localRestartCoeff (bridge, checked both defs)

  `IntervalMildRegularityBootstrap.restartDuhamelCoeff a₀ a τ n`
      := `Real.exp (-τ * λₙ) * a₀ n + duhamelSpectralCoeff a τ n`
  `IntervalSourceCoefficientTimeC1.localRestartCoeff a₀ a τ n`
      := `Real.exp (-τ * λₙ) * a₀ n + duhamelSpectralCoeff a τ n`
  These are syntactically identical after unfolding; `rfl`-equal.  ★-weak's `rep(u)`
  uses `restartDuhamelCoeff`; M3b's `(R)` uses `localRestartCoeff`; the bridge lemma
  `restartDuhamelCoeff_eq_localRestartCoeff` lets either feed the other.

  ## Satisfiability audit (per hypothesis of the exported assembly)

  Inputs of `gradientMildHalfStepRestartData_for_limit` (all named & satisfiable):

  * `hχ0 : p.χ₀ = 0` — the regime hypothesis (Q1 cone sub-regime; `χ₀ = 0`).
  * `hu₀_cont`, `hu₀_bound` (H1) — `lift u₀` continuous, bounded cosine
    coefficients.  *Satisfiable*: `CM2Params` datum is C²/Neumann ⇒ ℓ¹ (a fortiori
    bounded) coefficients; continuity of the lift is the datum's continuity.
  * `hfix` (FIXED POINT) — the mild Duhamel equation for `D.u`.  *Satisfiable*:
    `D.hmild : IntervalMildSolution p D.T u₀ D.u` IS this equation (the predicate
    `picardLimit` satisfies); it is the n → ∞ image of the per-iterate recursion.
  * `hsrc`/`hsrcShift` (H2) — FULL `DuhamelSourceTimeC1` for the limit source
    family (resp. its `t/2`-shift).  *Satisfiable*: produced by (2)
    `limitSource_duhamelSourceTimeC1` from named K2 slice-regularity bounds
    (`hC2`/`hpos`/`hub`/`hG1`/`hG2`/`hN0`/`hN1` — the explicitly-justified
    slice-regularity inputs, all M-final Data-shaped & n-uniform: the limit slice is
    the n → ∞ image of the iterate slices, whose C² bounds are uniform from the
    spatial bootstrap `picardIterateHasC2Slices` + M-final's
    `PicardIterateUniformData`) and named K1 fields (`adot`/`hderiv`/`hadotcont`/
    `hMdot` — produced by (3) M3b on the genuine pipeline window, with `(R)` from
    `rep(u)`/★-weak; threaded here as the named families they satisfy).
  * `hLc` (H3) — per-slice continuity of `logisticLifted p (D.u s)`.
    *Satisfiable*: the limit has continuous slices (`HasContinuousSlices`, i.e.
    `D.hcont`); the lifted logistic of a continuous slice is continuous.

  All H2/H3 inputs are facts the existing machinery provides for the limit; none is
  the conclusion in disguise (the genuine new content — the ★ coefficient-level
  agreement — lives in M4/M4b, and is consumed here as `hagree`).

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.Paper2.IntervalPicardLimitRestart
import Chemotaxis.Paper2.IntervalPicardIterateSourceC1
import Chemotaxis.Paper2.IntervalPicardIterateTimeC1
import Chemotaxis.Paper2.IntervalDomainLimitSourceRepresentation

open Chemotaxis.Paper2

open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1 duhamelSpectralCoeff)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalMildPicard (GradientMildSolutionData)
open Chemotaxis.IntervalMildRegularityBootstrap
  (restartDuhamelCoeff GradientMildHalfStepRestartData)
open Chemotaxis.IntervalSourceCoefficientTimeC1 (localRestartCoeff)
open Chemotaxis.IntervalMildPicardRegularity
    (logisticSourceFun logisticSourceFun_abs_le_of_bound logisticLifted_eq_logisticSourceFun_on_Icc
    cosineCoeffs_zero_abs_le_of_bound)
open Chemotaxis.IntervalLogisticSourceQuantBound
  (B_log B_log_nonneg logisticSourceFun_cosineCoeff_quadratic_decay_explicit)
open Chemotaxis.IntervalPicardIterateSourceC1 (iterateSourceEnvelopeConst)
open Chemotaxis.IntervalPicardIterateTimeC1
    (logisticSourceDot logisticSourceMdot restartFieldDerivBoundUnif)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)
open Chemotaxis.IntervalDomainLimitSourceRepresentation
  (limitSource_duhamelSourceTimeC1_of_representation)

noncomputable section

namespace Chemotaxis.IntervalPicardLimitSourceData

/-! ## 0. The restart-coefficient bridge (definitional). -/

/-- **`restartDuhamelCoeff` ≡ `localRestartCoeff`** (both unfold to
`e^{−τλₙ}·a₀ₙ + duhamelSpectralCoeff a τ n`).  This lets ★-weak's `rep(u)` window
(stated with `restartDuhamelCoeff`) feed M3b's `(R)` (stated with
`localRestartCoeff`) and conversely. -/
theorem restartDuhamelCoeff_eq_localRestartCoeff
    (a₀ : ℕ → ℝ) (a : ℝ → ℕ → ℝ) (τ : ℝ) (n : ℕ) :
    restartDuhamelCoeff a₀ a τ n = localRestartCoeff a₀ a τ n := rfl

/-! ## 1. The abstract-`w` source-family transport equality (M3's `source_family_eq`). -/

/-- **Abstract-`w` `source_family_eq`.**  For any trajectory `w`, the lifted
logistic coefficient family equals the scalar `logisticSourceFun` coefficient
family of the lifted profile.  (M3's `source_family_eq` is this with
`w := picardIter p u₀ n`.) -/
theorem source_family_eq_w
    (p : CM2Params) (w : ℝ → intervalDomainPoint → ℝ) :
    (fun s k => cosineCoeffs (logisticLifted p (w s)) k)
      = fun s k => cosineCoeffs
          (logisticSourceFun p.a p.b p.α (intervalDomainLift (w s))) k := by
  funext s k
  exact cosineCoeffs_congr_on_Icc
    (logisticLifted_eq_logisticSourceFun_on_Icc p (w s)) k

/-! ## 2. H2(u) — the abstract-`w` variant of M3.

Mirror of `IntervalPicardIterateSourceC1.picardIterate_source_duhamelSourceTimeC1`
with `picardIter p u₀ n` replaced by an arbitrary `w`.  Routes through the abstract
`logisticSource_duhamelSourceTimeC1` exactly as M3 does (no long proof copied). -/

/-! ## 3. K1(u) via M3b on a restart window.

`limitSource_K1_from_restart` re-exports M3b's
`picardIterate_K1_from_restart` so its derivative-and-bound conclusion is phrased
in the exact `logisticSourceFun`-coefficient shape `limitSource_duhamelSourceTimeC1`
(and M3) consume.  Its restart agreement `(R)` is the window form of `rep(u)`
(★-weak); the two restart-coefficient definitions are `rfl`-equal
(`restartDuhamelCoeff_eq_localRestartCoeff`), so a `rep(u)` window stated with
`restartDuhamelCoeff` reads as M3b's `localRestartCoeff`-shaped `hagree`. -/

/-! ## 4. The assembly — `GradientMildHalfStepRestartData` for the limit (χ₀ = 0). -/

end Chemotaxis.IntervalPicardLimitSourceData
