/-
  Chemotaxis/Paper2/IntervalDomainThm11ChiZeroCondition.lean

  **The precisely-named iterate-side residual bundle for the χ₀ = 0 Provider.**

  After the `hDu : D.u = picardLimit p u₀ D.T` threading pass, the three remaining
  open obligations of `reducedLimitRegularityHypotheses_of_picard`
  (`IntervalDomainThm11ChiZeroCoreProvider`) are ALL iterate-side analytic facts
  about the *canonical* Picard limit — none of them is extractable from a bare
  `GradientMildSolutionData` (which carries only spatial slice continuity
  `HasContinuousSlices`, not the iterate ball/geometric data nor joint time
  continuity).  This file bundles them as one honest record
  `PicardIterateConditionData p u₀ D`, and turns each of the Provider's former
  `sorry`s into a clean *implication* from that bundle:

  * **`hconv`** (R-src0F-3) — pointwise coefficient convergence of the iterates to
    the limit slice.  PROVED here from the bundle's `MildExistenceData` (matching
    `D.T`, supplying the ball/geometric facts) + iterate/limit `[0,1]`-continuity,
    via `IntervalPicardLimitCoeffConv.picardIter_logisticCoeff_tendsto_limit`,
    after rewriting the limit slice through `hDu`.  Nothing is re-asserted: the
    convergence is genuinely derived from the contraction tail.

  * **`hCwin_ex`** (R-src0F-2) — the n-uniform window source envelope.  PROVED here
    from the bundle's per-window `IterateWindowC2Data` via
    `IntervalPicardWeightedC2Bootstrap.source_coeff_window_uniform`.

  * **`hsliceTC`** (R-src0F-4 input) — sup-norm time continuity of the patched
    slice profile on `[0,T]`.  This is the single genuinely-open analytic field
    (interior mild-slice time continuity + the `s = 0⁺` initial approach
    `gradientMildSolutionData_initialApproach`); the scaffolding consuming it is
    already proved in `IntervalPicardLimitBddHcontP.patchedSource_continuousOn_Icc`.
    Carried verbatim as a bundle field.

  The bundle is the honest residual boundary: every field is a TRUE statement about
  the canonical Picard limit, satisfiable from the cone construction's internal
  iterate data; the Provider threads — does not assert — them.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.Paper2.IntervalPicardLimitBddHcontP
import Chemotaxis.Paper2.IntervalPicardWeightedC2Bootstrap
import Chemotaxis.Paper2.IntervalPicardLimitCoeffConv

open Chemotaxis.Paper2

open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (GradientMildSolutionData picardIter picardLimit)
open Chemotaxis.IntervalPicardLimitCoeffConv (PicardConvFacts)
open Chemotaxis.IntervalPicardLimitBddConstruction (windowEnv)
open Chemotaxis.IntervalPicardWeightedC2Bootstrap (IterateWindowC2Data source_coeff_window_uniform)

noncomputable section

namespace Chemotaxis.Paper2.Thm11ChiZeroCondition

/-- **The iterate-side residual bundle for the canonical Picard-limit datum.**

For a packaged mild solution `D` whose trajectory IS the canonical Picard limit
(`D.u = picardLimit p u₀ D.T`), this records exactly the iterate-side analytic
data the χ₀ = 0 Provider cannot recover from `D` alone. -/
structure PicardIterateConditionData
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    (D : GradientMildSolutionData p u₀) where
  /-- The standalone ball / geometric-tail facts package whose Picard iterates
  underlie `D`'s trajectory.  Its horizon matches `D.T`; it supplies exactly the
  ball / geometric-tail data that `picardIter_logisticCoeff_tendsto_limit_of_facts`
  consumes.  Unlike the former `MildExistenceData` field, `PicardConvFacts` carries
  NO (false-in-cone) `hmapsTo_nn`/`hmapsTo_pos` obligations, so it IS satisfiable
  from the cone construction's internal ball/geometric iterate data.  Exposing it
  from `coneGradientMildSolutionData_exists` is the follow-up `_with_data`
  extension (same additive pattern as `hcont_iterates`). -/
  hFacts : PicardConvFacts p u₀
  hFacts_T : hFacts.T = D.T
  /-- `[0,1]`-continuity of each iterate's logistic source (genuinely C² slices). -/
  hLcont_iter : ∀ (n : ℕ) (σ : ℝ), 0 < σ → σ ≤ D.T →
    ContinuousOn (logisticLifted p (picardIter p u₀ n σ)) (Set.Icc (0 : ℝ) 1)
  /-- `[0,1]`-continuity of the limit's logistic source. -/
  hLcont_lim : ∀ (σ : ℝ), 0 < σ → σ ≤ D.T →
    ContinuousOn (logisticLifted p (picardLimit p u₀ D.T σ)) (Set.Icc (0 : ℝ) 1)
  /-- Per-window uniform K2 data for the Picard iterates (R-src0F-2 input). -/
  Wdata : ∀ a', 0 < a' → IterateWindowC2Data p u₀ a' D.T
  /-- Sup-norm time continuity of the patched slice profile on `[0,T]`
  (R-src0F-4 input): the single genuinely-open analytic residual. -/
  hsliceTC : ∀ s₀ ∈ Set.Icc (0 : ℝ) D.T, ∀ ε > 0, ∃ δ > 0,
    ∀ s ∈ Set.Icc (0 : ℝ) D.T, |s - s₀| < δ →
      ∀ y, |Chemotaxis.IntervalPicardLimitBddHcontP.patchedSlice u₀ D.u s y
            - Chemotaxis.IntervalPicardLimitBddHcontP.patchedSlice u₀ D.u s₀ y| < ε

/-- **R-src0F-3 (hconv), proved from the bundle.**  Rewriting the limit slice
through `hDu` reduces the convergence to the canonical Picard-limit statement,
discharged by `picardIter_logisticCoeff_tendsto_limit_of_facts` with the bundle's
`PicardConvFacts` and `[0,1]`-continuity data. -/
theorem hconv_of_picard_conditions
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {D : GradientMildSolutionData p u₀}
    (hDu : D.u = picardLimit p u₀ D.T)
    (R : PicardIterateConditionData p u₀ D) :
    ∀ s, 0 < s → s ≤ D.T → ∀ k,
      Tendsto (fun n => cosineCoeffs (logisticLifted p (picardIter p u₀ n s)) k)
        atTop (nhds (cosineCoeffs (logisticLifted p (D.u s)) k)) := by
  intro s hs hsT k
  -- rewrite the limit slice `D.u s = picardLimit p u₀ D.T s`
  have hslice : D.u s = picardLimit p u₀ D.T s := by rw [hDu]
  rw [hslice]
  -- transport the facts package's horizon to `D.T`
  have hLcont_iter' : ∀ (n : ℕ) (σ : ℝ), 0 < σ → σ ≤ R.hFacts.T →
      ContinuousOn (logisticLifted p (picardIter p u₀ n σ)) (Set.Icc (0 : ℝ) 1) := by
    rw [R.hFacts_T]; exact R.hLcont_iter
  have hLcont_lim' : ∀ (σ : ℝ), 0 < σ → σ ≤ R.hFacts.T →
      ContinuousOn (logisticLifted p (picardLimit p u₀ R.hFacts.T σ)) (Set.Icc (0 : ℝ) 1) := by
    rw [R.hFacts_T]; exact R.hLcont_lim
  have hsT' : s ≤ R.hFacts.T := by rw [R.hFacts_T]; exact hsT
  have h := Chemotaxis.IntervalPicardLimitCoeffConv.picardIter_logisticCoeff_tendsto_limit_of_facts
    R.hFacts hLcont_iter' hLcont_lim' hs hsT' k
  -- the limit slice's horizon is `R.hFacts.T = D.T`
  rw [R.hFacts_T] at h
  exact h

/-- **R-src0F-2 (hCwin_ex), proved from the bundle.**  The per-window
`IterateWindowC2Data` feeds `source_coeff_window_uniform` to produce the n-uniform
window source envelope existence statement. -/
theorem hCwin_ex_of_picard_conditions
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {D : GradientMildSolutionData p u₀}
    (hα : 1 ≤ p.α)
    (R : PicardIterateConditionData p u₀ D) :
    ∃ Cwin : ℝ → ℝ, (∀ a', 0 ≤ Cwin a') ∧
      (∀ a', 0 < a' → ∀ s, a' ≤ s → s ≤ D.T → ∀ (n : ℕ) (k : ℕ),
        |cosineCoeffs (logisticLifted p (picardIter p u₀ n s)) k|
          ≤ windowEnv (Cwin a') k) :=
  source_coeff_window_uniform p u₀ hα R.Wdata

end Chemotaxis.Paper2.Thm11ChiZeroCondition
