import Chemotaxis.Paper1.WholeLineWeightedRegularityL2Semigroup
import Chemotaxis.Paper1.WholeLineWeightedRegularityH2
import Chemotaxis.Paper1.WholeLineWeightedRegularityMaximal
import Chemotaxis.Paper1.WholeLineWeightedRegularitySecondDeriv

open Filter MeasureTheory Set Topology
open scoped Interval

noncomputable section

namespace Chemotaxis.Paper1

/-! A concrete specialization of the endpoint-safe generator cancellation to
the weighted whole-line heat operators.  The source hypotheses are explicit:
the theorem is a wiring lemma, not an assumption package hidden in a field. -/

theorem weightedMovingHeatL2_generatorDuhamel_truncated_tendsto
    {eta c h t theta C H : ℝ}
    (htheta : 0 < theta) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    {eps : ℕ → ℝ}
    (heps_pos : ∀ n, 0 < eps n)
    (hepsh : ∀ n, eps n ≤ h)
    (heps : Tendsto eps atTop (𝓝 0))
    {F : ℝ → WholeLineRealL2}
    (hA : ∀ r ∈ Ioc (0 : ℝ) h,
      ‖weightedMovingHeatL2Generator eta c r‖ ≤ C * r ^ (-(1 : ℝ)))
    (hF : ∀ r ∈ Icc (0 : ℝ) h,
      ‖F (t - r) - F t‖ ≤ H * r ^ theta)
    (hmeas : AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r
        (F (t - r) - F t))
      (volume.restrict (uIoc (0 : ℝ) h)))
    (hfull : ∀ n, IntervalIntegrable
      (fun r => weightedMovingHeatL2Generator eta c r (F (t - r)))
      volume (eps n) h)
    (hconst : ∀ n, IntervalIntegrable
      (fun r => weightedMovingHeatL2Generator eta c r (F t))
      volume (eps n) h)
    (horbit : ∀ n, ∀ r ∈ Icc (eps n) h,
      HasDerivAt
        (fun q => weightedMovingHeatL2Semigroup eta c q (F t))
        (weightedMovingHeatL2Generator eta c r (F t)) r)
    (hSzero : Tendsto
      (fun n => weightedMovingHeatL2Semigroup eta c (eps n) (F t))
      atTop (𝓝 (F t))) :
    Tendsto
      (fun n => ∫ r in eps n..h,
        weightedMovingHeatL2Generator eta c r (F (t - r)))
      atTop
      (𝓝 ((∫ r in (0 : ℝ)..h,
        weightedMovingHeatL2Generator eta c r
          (F (t - r) - F t)) +
        (weightedMovingHeatL2Semigroup eta c h - 1) (F t))) := by
  have hrem : IntervalIntegrable
      (fun r => weightedMovingHeatL2Generator eta c r
        (F (t - r) - F t)) volume 0 h := by
    exact intervalIntegrable_generator_holder_remainder
      htheta hh hC hH hA hF hmeas
  exact tendsto_truncated_generator_duhamel_integral
    hh heps_pos hepsh heps hrem hfull hconst horbit hSzero


/-- The final algebraic H² step for a weighted perturbation slice.  Once the
full conjugated generator has been put in L² by the preceding Duhamel
estimate, this turns the classical generator decomposition into the genuine
weighted second-derivative integrability consumed by the Henry energy. -/
theorem weightedPopulationXX_sq_integrable_of_generator
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {G : ℝ → ℝ}
    (hWxx_meas : AEStronglyMeasurable
      (weightedPopulationXX eta (coMovingPath c u) U t) volume)
    (hdecomp : ∀ x, G x =
      weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x)
    (hG2 : Integrable (fun x => G x ^ 2) volume)
    (hW2 : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x ^ 2) volume)
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2) volume) :
    Integrable (fun x =>
      weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) volume := by
  exact secondDerivative_sq_integrable_of_generator_decomposition
    (Wxx := weightedPopulationXX eta (coMovingPath c u) U t)
    (W := weightedPopulation eta (coMovingPath c u) U t)
    (Wx := weightedPopulationX eta (coMovingPath c u) U t)
    hWxx_meas hdecomp hG2 hW2 hWx2


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
