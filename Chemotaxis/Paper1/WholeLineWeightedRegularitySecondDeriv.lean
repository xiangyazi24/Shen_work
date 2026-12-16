import Chemotaxis.Paper1.WholeLineWeightedRegularityGradient
import Chemotaxis.Paper1.Theorem12EnergyConstruction

open Filter MeasureTheory

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Weighted second-derivative reductions on the whole line

As for the first derivative, the cap-exhaustion input must be the raw
unweighted bracket.  The results below isolate that bracket, identify its
single exponential conjugate, and reduce the diffusion pairing required by
the weighted energy identity to square-integrability of the weighted second
derivative.

No estimate of the raw cap energies is asserted here.  Producing a bound
uniform in the cap radius remains the Henry-type analytic step.
-/




/-- The formal weighted second derivative is continuous under the same `C²`
slice hypotheses already consumed by the diffusion identity. -/
theorem weightedPopulationXX_continuous
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U) :
    Continuous (weightedPopulationXX eta u U t) := by
  have hWcont : Continuous (weightedPopulation eta u U t) := by
    unfold weightedPopulation
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        (hu2.continuous.sub hU2.continuous)
  have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hud : Continuous (deriv (u t)) :=
    hu2.continuous_deriv (by norm_num)
  have hUd : Continuous (deriv U) :=
    hU2.continuous_deriv (by norm_num)
  have hu2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (u t) := by
    exact hu2
  have hU2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) U := by
    exact hU2
  have hudd : Continuous (deriv (deriv (u t))) :=
    ((contDiff_succ_iff_deriv.mp hu2').2.2).continuous_deriv (by norm_num)
  have hUdd : Continuous (deriv (deriv U)) :=
    ((contDiff_succ_iff_deriv.mp hU2').2.2).continuous_deriv (by norm_num)
  have hiteru : Continuous (fun x => iteratedDeriv 2 (u t) x) := by
    have hsimpa := hudd; simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ] at hsimpa ⊢;
    exact hsimpa
  have hiterU : Continuous (fun x => iteratedDeriv 2 U x) := by
    have hsimpa := hUdd; simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ] at hsimpa ⊢;
    exact hsimpa
  unfold weightedPopulationXX
  exact ((continuous_const.mul hWcont).add
      (((continuous_const.mul hexp).mul (hud.sub hUd)))).add
    (hexp.mul (hiteru.sub hiterU))

/-- The weighted closeness integral is exactly the square integral of the
formal weighted population perturbation. -/
theorem weightedPopulation_sq_integrable_of_weighted_difference
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2)) :
    Integrable (fun x =>
      (weightedPopulation eta u U t x) ^ 2) := by
  refine hclose.congr (Eventually.of_forall fun x => ?_)
  change Real.exp (2 * eta * x) * |u t x - U x| ^ 2 =
    (Real.exp (eta * x) * (u t x - U x)) ^ 2
  rw [mul_pow, sq_abs]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- **Reduction of `hdiff_int`.**  Weighted closeness supplies the `W²`
factor, while an independently established weighted `Wₓₓ²` estimate supplies
the second factor.  Continuous `C²` representatives then make `W * Wₓₓ`
integrable by the whole-line Young inequality.

The genuinely analytic remaining premise is `hWxx2`; this theorem does not
claim to produce it from unweighted pointwise regularity. -/
theorem weightedPopulation_mul_XX_integrable_of_XX_sq
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2))
    (hWxx2 : Integrable (fun x =>
      (weightedPopulationXX eta u U t x) ^ 2)) :
    Integrable (fun x =>
      weightedPopulation eta u U t x *
        weightedPopulationXX eta u U t x) := by
  have hW2 := weightedPopulation_sq_integrable_of_weighted_difference
    hclose
  have hWcont : Continuous (weightedPopulation eta u U t) := by
    unfold weightedPopulation
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        (hu2.continuous.sub hU2.continuous)
  exact integrable_mul_of_sq_integrable_of_continuous
    hWcont (weightedPopulationXX_continuous hu2 hU2) hW2 hWxx2

end Chemotaxis.Paper1
