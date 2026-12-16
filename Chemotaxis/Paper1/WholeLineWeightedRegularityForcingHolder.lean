import Chemotaxis.Paper1.WholeLineWeightedRegularityDuhamel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Weight-gap Holder families in whole-line `L2`

This file packages the scalar interpolation estimate from
`WholeLineWeightedRegularityWeightGap` as an honest
`WholeLineRealL2`-valued Holder trajectory.  It is the endpoint interface
consumed by the generator cancellation: no choice of pointwise dominator in
space is required.
-/



/-- A local power modulus on time differences gives a continuous
Banach-valued trajectory.  The unit-radius guard is exactly the one exported
by `exists_expWeightedL2_holder_of_weightGap`. -/
theorem continuous_of_local_rpow_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {theta C : ℝ} (htheta : 0 < theta)
    {Z : ℝ → E}
    (hholder : ∀ s t, |s - t| ≤ 1 →
      ‖Z s - Z t‖ ≤ C * |s - t| ^ theta) :
    Continuous Z := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hmajorTendsto : Tendsto
      (fun s : ℝ => C * |s - t| ^ theta) (nhds t) (nhds 0) := by
    have hcont : Continuous (fun s : ℝ => C * |s - t| ^ theta) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).abs.rpow_const
          (fun _ => Or.inr htheta.le))
    have ht : Tendsto (fun s : ℝ => C * |s - t| ^ theta)
        (nhds t) (nhds (C * |t - t| ^ theta)) := hcont.continuousAt
    simpa only [sub_self, abs_zero, Real.zero_rpow (ne_of_gt htheta),
      mul_zero] using ht
  have hbound : ∀ᶠ s in nhds t,
      ‖Z s - Z t‖ ≤ C * |s - t| ^ theta := by
    filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with s hs
    apply hholder s t
    have hs' : dist s t < 1 := by
      simpa only [Metric.mem_ball, dist_comm] using hs
    simpa only [Real.dist_eq] using hs'.le
  exact squeeze_zero'
    (Eventually.of_forall fun s => norm_nonneg (Z s - Z t))
    hbound hmajorTendsto


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
