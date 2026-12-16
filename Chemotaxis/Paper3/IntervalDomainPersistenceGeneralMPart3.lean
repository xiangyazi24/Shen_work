import Chemotaxis.Paper3.GeneralMScalarDiniExact
import Chemotaxis.Paper3.IntervalDomainPersistenceGeneralMElliptic

open Chemotaxis.Paper2

open Filter Topology
open Chemotaxis.IntervalDomain

namespace Chemotaxis.Paper3

noncomputable section

/-- Paper 3 Theorem 2.1(3), faithfully using the `u^m` interval flux. -/
theorem intervalDomainM_part3_liminfUV
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 : ℝ}
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (hm : 1 < p.m) (hβ : 1 ≤ p.β)
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hT0 : 0 < T0) :
    theorem21Part3LowerU p ≤ liminfInfValue intervalDomainM u ∧
      p.ν / p.μ * theorem21Part3LowerU p ^ p.γ ≤
        liminfInfValue intervalDomainM v := by
  have hDini : GeneralMSpatialMinimumDini p u :=
    intervalDomainM_generalMSpatialMinimumDini hχ0.le hβ hsol
  have hD : RightLowerDiniGE (intervalDomainSpatialMin u)
      (generalMLogisticRhs p) (Set.Ioi (0 : ℝ)) :=
    hDini.to_RightLowerDiniGE
      (intervalDomainM_spatialMin_slope_isBoundedUnder hsol)
  have huSpatial : theorem21Part3LowerU p ≤
      Filter.liminf (intervalDomainSpatialMin u) atTop :=
    generalM_liminf_ge_of_RightLowerDiniGE
      ha hb hχ0 hm hβ
      (fun T hT0T => intervalDomainM_spatialMin_continuousOn hsol hT0 hT0T)
      hD hT0 (intervalDomainM_spatialMin_pos hsol hT0)
      (by
        have hsimpa := intervalDomainM_infValue_isCoboundedUnder hsol
        simp only [intervalDomainM] at hsimpa ⊢; exact hsimpa)
  have hu : theorem21Part3LowerU p ≤ liminfInfValue intervalDomainM u := by
    have hsimpa := huSpatial
    simp only [liminfInfValue, intervalDomainM, ge_iff_le] at hsimpa ⊢; exact hsimpa
  have hlowerPos : 0 < theorem21Part3LowerU p := by
    simpa [theorem21Part3LowerU] using
      theorem_2_1_part3_lowerU_pos p ha hb hχ0 hm hβ
  exact ⟨hu,
    intervalDomainM_liminf_v_ge_of_u_liminf_lower hsol hlowerPos hu⟩

theorem intervalDomainM_uniformPersistencePart3Raw
    {p : CM2Params} :
    UniformPersistencePart3Raw intervalDomainM p := by
  intro ha hb hχ0 hm hβ u v hsol
  simpa [theorem21Part3LowerU] using
    intervalDomainM_part3_liminfUV
      ha hb hχ0 hm hβ hsol (T0 := 1) one_pos

/-- Implied by `Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM`. -/
theorem Theorem_2_1_part3_intervalDomainM
    (p : CM2Params) :
    Theorem_2_1_part3 intervalDomainM p := by
  exact intervalDomainM_uniformPersistencePart3Raw

end

end Chemotaxis.Paper3
