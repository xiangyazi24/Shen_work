import Chemotaxis.Paper1.WholeLineWeightedRegularityGeneratorClosure

open Filter MeasureTheory Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Weighted second-derivative closure

This file packages the last algebraic step from an `L2` bound for the full
conjugated spatial generator to the diffusion data used by the weighted
Henry energy.  The generator input is kept concrete: it is exactly

`Wxx + (c - 2 * eta) * Wx + (eta ^ 2 - c * eta) * W`.

There is no use of a weighted derivative of the chemotaxis flux here.  In
particular, none of the declarations below consumes the desired weighted
first- or second-derivative conclusion through a hidden package field.
-/

/-- A square-integrable concrete conjugated generator, together with the
already-established value and first-derivative estimates, gives both the
weighted second derivative and the diffusion density `W * Wxx` in `L2` and
`L1`, respectively. -/
theorem weightedPopulationXX_and_diffusion_integrable_of_spatialGenerator_sq
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hgenerator2 : Integrable (fun x =>
      (weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x) ^ 2)) :
    Integrable (fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) ∧
      Integrable (fun x =>
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) := by
  have hWxxMeas : AEStronglyMeasurable
      (weightedPopulationXX eta (coMovingPath c u) U t) volume :=
    (weightedPopulationXX_continuous hu2 hU2).aestronglyMeasurable
  have hW2 : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x ^ 2) :=
    weightedPopulation_sq_integrable_of_weighted_difference hclose
  have hWxx2 : Integrable (fun x =>
      weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) := by
    exact weightedPopulationXX_sq_integrable_of_generator
      (G := fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x +
          (c - 2 * eta) *
            weightedPopulationX eta (coMovingPath c u) U t x +
          (eta ^ 2 - c * eta) *
            weightedPopulation eta (coMovingPath c u) U t x)
      hWxxMeas (fun _ => rfl) hgenerator2 hW2 hWx2
  exact ⟨hWxx2,
    weightedPopulation_mul_XX_integrable_of_XX_sq
      hu2 hU2 hclose hWxx2⟩

/-- The companion product `Wx * Wxx` is integrable once both factors are
square integrable.  It is useful for later differentiated estimates, though
the diffusion term in the current Henry energy consumes `W * Wxx`. -/
theorem weightedPopulationX_mul_XX_integrable_of_XX_sq
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hWxx2 : Integrable (fun x =>
      weightedPopulationXX eta (coMovingPath c u) U t x ^ 2)) :
    Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x *
        weightedPopulationXX eta (coMovingPath c u) U t x) := by
  have hWxCont : Continuous
      (weightedPopulationX eta (coMovingPath c u) U t) :=
    continuous_iff_continuousAt.mpr fun x =>
      (weightedPopulationX_space_hasDerivAt
        (η := eta) (t := t) (x := x)
        (u := coMovingPath c u) (U := U) hu2 hU2).continuousAt
  have hWxxCont : Continuous
      (weightedPopulationXX eta (coMovingPath c u) U t) :=
    weightedPopulationXX_continuous hu2 hU2
  exact integrable_mul_of_sq_integrable_of_continuous
    hWxCont hWxxCont hWx2 hWxx2


/-- Complete diffusion data from a concrete conjugated-generator `L2`
estimate.  Besides the two product integrability statements, this records
the exact whole-line integration-by-parts identity consumed in the energy
calculation. -/
theorem weightedPopulation_diffusion_data_of_spatialGenerator_sq
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hgenerator2 : Integrable (fun x =>
      (weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x) ^ 2)) :
    Integrable (fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) ∧
      Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) ∧
      Integrable (fun x =>
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) ∧
      (∫ x, weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) =
        -∫ x, weightedPopulationX eta (coMovingPath c u) U t x ^ 2 := by
  obtain ⟨hWxx2, hWWxx⟩ :=
    weightedPopulationXX_and_diffusion_integrable_of_spatialGenerator_sq
      hu2 hU2 hclose hWx2 hgenerator2
  have hWxWxx := weightedPopulationX_mul_XX_integrable_of_XX_sq
    hu2 hU2 hWx2 hWxx2
  have hW2 : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x ^ 2) :=
    weightedPopulation_sq_integrable_of_weighted_difference hclose
  obtain ⟨_hWxW, hdecayBot, hdecayTop, _hW2Bot, _hW2Top⟩ :=
    weightedPopulation_spatial_product_data
      hu2 hU2 hW2 hWx2 hWWxx
  have hgrad : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x *
        weightedPopulationX eta (coMovingPath c u) U t x) := by
    simpa only [pow_two] using hWx2
  have hibp := weightedPopulation_diffusion_ibp
    hu2 hU2 hWWxx hgrad hdecayBot hdecayTop
  exact ⟨hWxx2, hWxWxx, hWWxx, hibp⟩


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
