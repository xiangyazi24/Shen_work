/-
  Chemotaxis/Paper1/WholeLineWeightedRegularityTimeClosure.lean

  Canonical whole-line L² interfaces for differentiating the weighted
  quadratic energy.  The total lift below removes arbitrary choices of L²
  representatives from the positive-time regularity frontier.
-/
import Chemotaxis.Paper1.WholeLineWeightedRegularityDuhamel
import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingTrajectory
import Chemotaxis.Paper1.WholeLineWeightedRegularitySecondDeriv

open Chemotaxis.Paper1

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Chemotaxis.Paper1

/-- The canonical whole-line `L²` lift when a real field is square integrable,
and zero otherwise.  This totalization lets a local-in-time regularity theorem
refer to one fixed Hilbert-valued trajectory. -/
def wholeLineRealL2Total (f : ℝ → ℝ) : WholeLineRealL2 := by
  classical
  exact if h : AEStronglyMeasurable f volume ∧
      Integrable (fun x : ℝ => f x ^ 2) volume then
    wholeLineRealL2OfSqIntegrable f h.1 h.2
  else 0

/-- On every square-integrable measurable field, the total lift is the
canonical lift and hence realizes the field almost everywhere. -/
theorem wholeLineRealL2Total_coe_ae
    (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume) :
    ((wholeLineRealL2Total f : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f := by
  rw [wholeLineRealL2Total, dif_pos ⟨hf_meas, hf_sq⟩]
  exact wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hf_sq




/-- The norm of an `L²` class is the square integral of any real pointwise
representative. -/
theorem wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq
    (Z : WholeLineRealL2) {f : ℝ → ℝ}
    (hrep : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f) :
    ‖Z‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [pow_two] using hinner.symm






/-! ## Closing the material derivative from the spatial generator -/


/-- The classical weighted population equation in the form adapted to the
full conjugated moving-heat generator.  The lower-order forcing on the right
is exactly `weightedGeneratorForcing`; no coefficient package is
introduced. -/
theorem weightedPopulationT_eq_spatialGenerator_add_generatorForcing
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedPopulationT eta
        (coMovingMaterialTime c u) t x =
      (weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x) +
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V t x := by
  have hsource :=
    weightedLowerOrderSource_eq_material_sub_principal_of_classical
      p (eta := eta) hsol ht0 htT hTW hu hu1 hv2 hU1 hV2
  have hforcing :=
    weightedLowerOrderSource_sub_growth_eq_generatorForcing
      p (eta := eta) hsol ht0 htT hTW hu (hTW.U_pos x).le
        hu1 hv2 hU1 hV2
  linarith




section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
