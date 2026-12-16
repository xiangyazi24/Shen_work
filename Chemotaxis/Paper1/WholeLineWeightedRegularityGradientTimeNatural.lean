import Chemotaxis.Paper1.WholeLineWeightedRegularityGradientNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityBUCTimeHolder

open Filter MeasureTheory Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Exact-weight time continuity of the population gradient

Uniform BUC continuity of the unweighted spatial derivative controls the
weighted gradient on every bounded spatial interval.  At the endpoint
exponential weight, however, that local information and a uniform `L²`
bound do not by themselves prevent mass from escaping to the right.  This
file isolates the precise additional input: local uniform tightness of the
same-weight square densities.  No stronger exponential weight, second
spatial derivative, generator, or weighted time derivative is used.
-/




/-- Square integrability is stable under subtraction. -/
theorem integrable_sq_sub_of_integrable_sq
    {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hg_meas : AEStronglyMeasurable g volume)
    (hf : Integrable (fun x => f x ^ 2) volume)
    (hg : Integrable (fun x => g x ^ 2) volume) :
    Integrable (fun x => (f x - g x) ^ 2) volume := by
  have hfMem : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf_meas).2 hf
  have hgMem : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq hg_meas).2 hg
  exact (memLp_two_iff_integrable_sq (hf_meas.sub hg_meas)).1
    (hfMem.sub hgMem)



/-! ## Specialization to the weighted population gradient -/





/-! ## Why tightness is load-bearing -/








section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
