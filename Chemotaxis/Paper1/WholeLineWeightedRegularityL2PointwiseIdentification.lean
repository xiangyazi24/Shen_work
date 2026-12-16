import Chemotaxis.Paper1.WholeLineWeightedRegularityTimeClosure
import Mathlib.MeasureTheory.Function.LpOrder

open Filter MeasureTheory Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Identifying strong `L²` limits by pointwise limits

Strong convergence in `WholeLineRealL2` determines the almost-everywhere
representative whenever the same concrete representatives have a pointwise
limit.  This is the endpoint identification needed after analytic-semigroup
maximal regularity: it avoids assuming a spatial pointwise dominator.
-/

/-- A strong `WholeLineRealL2` limit agrees almost everywhere with an
independently known pointwise limit of the chosen representatives. -/
theorem wholeLineRealL2_limit_coe_ae_of_pointwise
    {Q : ℕ → WholeLineRealL2} {V : WholeLineRealL2}
    {q : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hQ : Tendsto Q atTop (𝓝 V))
    (hrep : ∀ n, (((Q n : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] q n))
    (hpoint : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (v x))) :
    (((V : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] v) := by
  obtain ⟨ns, hns, hsub⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae
  have hreps : ∀ᵐ x ∂volume, ∀ n, Q n x = q n x := by
    filter_upwards [countable_iInter_mem.mpr hrep] with x hx
    exact fun n => Set.mem_iInter.mp hx n
  filter_upwards [hsub, hreps] with x hx hrepx
  have hxq : Tendsto (fun i => q (ns i) x) atTop (𝓝 (V x)) := by
    apply hx.congr'
    filter_upwards with i
    exact hrepx (ns i)
  have hxv : Tendsto (fun i => q (ns i) x) atTop (𝓝 (v x)) :=
    (hpoint x).comp hns.tendsto_atTop
  exact tendsto_nhds_unique hxq hxv



section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
