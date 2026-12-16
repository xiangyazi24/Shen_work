import Chemotaxis.Paper1.WholeLineWeightedRegularityCoreWindowLocal
import Chemotaxis.Paper1.Theorem12EnergyConstruction
import Chemotaxis.Paper1.WholeLineWeightedRegularityCandidateContinuity
import Chemotaxis.Paper1.WholeLineWeightedRegularityActualRightDerivativeContinuous

open Chemotaxis.Paper1

open Filter MeasureTheory Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Weighted energy from realized state, gradient, and forcing trajectories

Equality with the full mild candidate supplies state continuity, while a
continuous Holder forcing supplies every right generator derivative.  Thus
the two trajectory hypotheses carried by the local energy producer are
consequences rather than inputs.
-/

/-- The four regularity inputs of the weighted-energy calculation, produced
from realized state, gradient, and forcing trajectories on one window. -/
theorem weightedEnergy_regularHypotheses_of_realized_candidate_window
    (p : CMParams) {T eta c a r t theta H K : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {X F : ℝ → WholeLineRealL2}
    (ha0 : 0 < a) (hat : a < t) (htr : t < r) (hrT : r < T)
    (htheta : 0 < theta) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hsol : IsClassicalSolution p T u v)
    (hTW : IsTravelingWave p c U V)
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (hXcont : ContinuousOn X (Set.Icc a r))
    (hFcont : Continuous F)
    (hFbound : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a r, ∀ q ∈ Set.Icc a r,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hactual : ∀ q ∈ Set.Icc a r,
      wholeLineRealL2Total
          (weightedPopulation eta (coMovingPath c u) U q) =
        weightedMovingHeatFullGeneratorCandidate eta c a
          (wholeLineRealL2Total
            (weightedPopulation eta (coMovingPath c u) U a)) F q)
    (hu : ∀ q ∈ Set.Ioo a r, ∀ x, 0 ≤ coMovingPath c u q x)
    (hu2 : ∀ q ∈ Set.Ioo a r,
      ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Ioo a r,
      ContDiff ℝ 2 (coMovingPath c v q))
    (hclose : ∀ q ∈ Set.Ioo a r, Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u q x - U x| ^ 2))
    (hWx2 : ∀ q ∈ Set.Ioo a r, Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U q x ^ 2))
    (hXrep : ∀ q ∈ Set.Ioo a r,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta (coMovingPath c u) U q))
    (hFrep : ∀ q ∈ Set.Ioo a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q))
    (hpoint : ∀ q ∈ Set.Ioo a r, ∀ x,
      HasDerivAt
        (fun s => weightedPopulation eta (coMovingPath c u) U s x)
        (weightedPopulationT eta
          (coMovingMaterialTime c u) q x) q) :
    ContDiff ℝ 2 (coMovingPath c u t) ∧
      HasDerivAt (weightedHalfEnergy eta c u U)
        (∫ x : ℝ,
          weightedPopulation eta (coMovingPath c u) U t x *
            weightedPopulationT eta
              (coMovingMaterialTime c u) t x) t ∧
      Integrable (fun x =>
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) ∧
      Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) U t x ^ 2) := by
  let A : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatFullGeneratorValue eta c a q
      (wholeLineRealL2Total
        (weightedPopulation eta (coMovingPath c u) U a)) F
  have hZcont : ContinuousOn (fun q => wholeLineRealL2Total
      (weightedPopulation eta (coMovingPath c u) U q))
      (Set.Ioo a r) :=
    (weightedPopulation_continuousOn_of_candidate_window_continuous_forcing
      (eta := eta) (c := c) (u := coMovingPath c u) (U := U)
      (a := a) (r := r) (hat.le.trans htr.le) hFcont hactual).mono
        Set.Ioo_subset_Icc_self
  have hZright : ∀ q ∈ Set.Ioo a r,
      HasDerivWithinAt (fun s => wholeLineRealL2Total
        (weightedPopulation eta (coMovingPath c u) U s))
        (A q + F q) (Set.Ici q) q := by
    intro q hq
    exact weightedPopulation_hasDerivWithinAt_right_of_candidate_window_continuous
      (eta := eta) (c := c) (u := coMovingPath c u) (U := U)
      hq.1 hq.2 htheta hH hK hactual
      (fun s hs => hFbound s ⟨hs.1, hs.2.trans hq.2.le⟩)
      (fun s hs z hz => hFholder s
        ⟨hs.1, hs.2.trans hq.2.le⟩ z
        ⟨hz.1, hz.2.trans hq.2.le⟩)
      hFcont
  have hcore :=
    weightedEnergy_coreIntegrability_of_exactGeneratorWindow_local
      p ha0 hat htr hrT hsol hTW hU2 hV2 hZcont
        (hXcont.mono Set.Ioo_subset_Icc_self) hFcont.continuousOn hu hu2
        hv2 hclose hWx2 hXrep hFrep hZright hpoint
  exact ⟨hu2 t ⟨hat, htr⟩, hcore⟩


end Chemotaxis.Paper1
