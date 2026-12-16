/-
Window estimates for the Picard iteration under the cone hypotheses.
-/
import Chemotaxis.Paper2.IntervalDomainThm11ChiZeroCondition

open Chemotaxis.Paper2

open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (GradientMildSolutionData HasContinuousSlices picardIter
    picardLimit)
open Chemotaxis.IntervalMildPicardRegularity (logisticSourceFun)
open Chemotaxis.IntervalPicardLimitBddHcontP (lift_continuousOn_Icc)
open Chemotaxis.IntervalPicardWeightedC2Bootstrap (IterateWindowC2Data)
open Chemotaxis.IntervalPicardLimitCoeffConv (PicardConvFacts)

noncomputable section

namespace Chemotaxis.Paper2.PicardConditionsFromCone

/-! ## 1. Logistic-source continuity from slice continuity.

The `[0,1]`-continuity of a logistic source `logisticLifted p w` follows from
plain continuity of the spatial profile `w`, via the agreement
`logisticLifted = logisticSourceFun (lift w)` on `[0,1]` and the product/rpow
continuity of `logisticSourceFun`.  This is the exact route used in
`logisticLifted_patchedSlice_continuousOn`, abstracted to any continuous slice. -/

/-- `[0,1]`-continuity of the lifted logistic source of any continuous profile. -/
theorem logisticLifted_continuousOn_of_continuous
    (p : CM2Params) {w : intervalDomainPoint → ℝ} (hw : Continuous w) :
    ContinuousOn (logisticLifted p w) (Set.Icc (0 : ℝ) 1) := by
  have hcontLift : ContinuousOn (intervalDomainLift w) (Set.Icc (0 : ℝ) 1) :=
    lift_continuousOn_Icc hw
  have hcontSrc : ContinuousOn
      (logisticSourceFun p.a p.b p.α (intervalDomainLift w)) (Set.Icc (0 : ℝ) 1) := by
    unfold logisticSourceFun
    apply ContinuousOn.mul hcontLift
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    exact ContinuousOn.rpow_const hcontLift (fun x _ => Or.inr p.hα.le)
  exact hcontSrc.congr
    (fun x hx =>
      Chemotaxis.IntervalMildPicardRegularity.logisticLifted_eq_logisticSourceFun_on_Icc
        p w hx)

/-! ## 2. Horizon-shrink machinery.

The Picard iterates `picardIter p u₀ n t x` carry no horizon parameter; the only
horizon-dependence in `picardLimit` is the membership gate `if 0 < t ∧ t ≤ T`.
Consequently the limit is horizon-stable on any sub-window. -/

/-! ## 3. The producer.

The bundle for the cone-constructed datum.  Discharges `hLcont_iter`/`hLcont_lim`
from slice continuity; threads `hFacts`, `Wdata`, `hsliceTC` as honest residual
hypotheses (see the file header for satisfiability). -/

/-- **`PicardIterateConditionData` for the cone-constructed datum.**

`hDu` ties `D` to the canonical Picard limit.  The iterate slice-continuity
bundle `hcont_iter` is the cone construction's internal `hcont_iterates` (not
exposed by `D`); from it `hLcont_iter` is discharged, while `hLcont_lim` comes
from `D.hcont` + `hDu`.  The remaining fields (`hFacts`/`hFacts_T`, `Wdata`,
`hsliceTC`) are threaded as honest residual hypotheses. -/
def picardIterateConditionData_of_cone
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {D : GradientMildSolutionData p u₀}
    (hDu : D.u = picardLimit p u₀ D.T)
    -- iterate slice continuity (cone-internal `hcont_iterates`; not in `D`)
    (hcont_iter : ∀ n : ℕ, HasContinuousSlices D.T (picardIter p u₀ n))
    -- the internal ball/geometric facts package with matching horizon.
    -- Satisfiable from the cone's internal iterate ball/geometric data (no
    -- false-in-cone `hmapsTo_nn`/`hmapsTo_pos`); exposing it from the cone lemma is
    -- the follow-up `_with_data` extension (same pattern as `hcont_iterates`).
    (hFacts : PicardConvFacts p u₀) (hFacts_T : hFacts.T = D.T)
    -- per-window K2 data (bottoms out in C² step data + uniform bounds + M1)
    (Wdata : ∀ a', 0 < a' → IterateWindowC2Data p u₀ a' D.T)
    -- the single genuinely-open analytic field
    (hsliceTC : ∀ s₀ ∈ Set.Icc (0 : ℝ) D.T, ∀ ε > 0, ∃ δ > 0,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T, |s - s₀| < δ →
        ∀ y, |Chemotaxis.IntervalPicardLimitBddHcontP.patchedSlice u₀ D.u s y
              - Chemotaxis.IntervalPicardLimitBddHcontP.patchedSlice u₀ D.u s₀ y| < ε) :
    Thm11ChiZeroCondition.PicardIterateConditionData p u₀ D where
  hFacts := hFacts
  hFacts_T := hFacts_T
  hLcont_iter := by
    intro n σ hσ hσT
    exact logisticLifted_continuousOn_of_continuous p (hcont_iter n σ hσ hσT)
  hLcont_lim := by
    intro σ hσ hσT
    -- D.u σ = picardLimit p u₀ D.T σ, and D.u has continuous slices
    have hcontσ : Continuous (D.u σ) := D.hcont σ hσ hσT
    have hpl : Continuous (picardLimit p u₀ D.T σ) := by
      have : picardLimit p u₀ D.T σ = D.u σ := by rw [hDu]
      rw [this]; exact hcontσ
    exact logisticLifted_continuousOn_of_continuous p hpl
  Wdata := Wdata
  hsliceTC := hsliceTC

end Chemotaxis.Paper2.PicardConditionsFromCone
