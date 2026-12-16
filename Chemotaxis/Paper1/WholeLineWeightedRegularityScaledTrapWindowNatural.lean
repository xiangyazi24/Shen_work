import Chemotaxis.Paper1.WholeLineWeightedRegularityScaledTrapNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityPointwiseEnvelopeNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingWindowNatural

open Filter MeasureTheory Real Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Common scaled traps on compact positive-time windows

The exact-weight `H0` and `H1` producers already choose numerical square
budgets uniformly on a compact positive-time window.  This file keeps those
budgets quantitative through the one-dimensional Agmon estimate.  The result
is one exponentially decaying pointwise envelope, hence one scaled paper trap,
for every slice in the window.  No coefficient-one trap or left-tail
convergence is assumed.
-/

/-- Pointwise identification of the weighted population square with the
physical exponentially weighted error density. -/
theorem weightedPopulation_sq_eq_weighted_difference
    {eta t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ} :
    weightedPopulation eta u U t x ^ 2 =
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2 := by
  unfold weightedPopulation
  rw [mul_pow, sq_abs]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Quantitative whole-line Agmon estimate for one exact-weight slice.  The
two numerical square budgets remain visible in the conclusion, so the same
constant can later be used on a whole time window. -/
theorem weightedDifference_pointwise_envelope_of_H1_budgets
    {eta t F G : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hW2 : Integrable (fun x =>
      weightedPopulation eta u U t x ^ 2))
    (hW2le : (∫ x, weightedPopulation eta u U t x ^ 2) ≤ F ^ 2)
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta u U t x ^ 2))
    (hWx2le : (∫ x, weightedPopulationX eta u U t x ^ 2) ≤ G ^ 2) :
    ∀ x, |u t x - U x| ≤
      Real.sqrt (2 * F ^ 2 + 2 * F * G) * Real.exp (-eta * x) := by
  let W : ℝ → ℝ := weightedPopulation eta u U t
  let Wx : ℝ → ℝ := weightedPopulationX eta u U t
  have hWcont : Continuous W := by
    dsimp only [W]
    unfold weightedPopulation
    fun_prop
  have hWxcont : Continuous Wx := by
    dsimp only [Wx]
    exact weightedPopulationX_continuous hu2 hU2
  have hderiv : ∀ x, HasDerivAt W (Wx x) x := by
    intro x
    dsimp only [W, Wx]
    exact weightedPopulation_space_hasDerivAt
      (hu2.differentiable (by norm_num) x)
      (hU2.differentiable (by norm_num) x)
  have hW2' : Integrable (fun x => W x ^ 2) := by
    simpa only [W] using hW2
  have hWx2' : Integrable (fun x => Wx x ^ 2) := by
    simpa only [Wx] using hWx2
  have hIW0 : 0 ≤ ∫ x, W x ^ 2 :=
    integral_nonneg (fun x => sq_nonneg (W x))
  have hIWx0 : 0 ≤ ∫ x, Wx x ^ 2 :=
    integral_nonneg (fun x => sq_nonneg (Wx x))
  have hsqrtW : Real.sqrt (∫ x, W x ^ 2) ≤ F := by
    calc
      Real.sqrt (∫ x, W x ^ 2) ≤ Real.sqrt (F ^ 2) :=
        Real.sqrt_le_sqrt (by simpa only [W] using hW2le)
      _ = F := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hF]
  have hsqrtWx : Real.sqrt (∫ x, Wx x ^ 2) ≤ G := by
    calc
      Real.sqrt (∫ x, Wx x ^ 2) ≤ Real.sqrt (G ^ 2) :=
        Real.sqrt_le_sqrt (by simpa only [Wx] using hWx2le)
      _ = G := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hG]
  have hK0 : 0 ≤ 2 * F ^ 2 + 2 * F * G := by positivity
  intro x
  have hraw := wholeLine_H1_sq_pointwise_le
    hWcont hWxcont hderiv hW2' hWx2' x
  have hprod :
      2 * Real.sqrt (∫ y, W y ^ 2) * Real.sqrt (∫ y, Wx y ^ 2) ≤
        2 * F * G := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hsqrtW (by norm_num)) hsqrtWx
      (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) hF)
  have hWsq : W x ^ 2 ≤ 2 * F ^ 2 + 2 * F * G := by
    calc
      W x ^ 2 ≤ 2 * (∫ y, W y ^ 2) +
          2 * Real.sqrt (∫ y, W y ^ 2) *
            Real.sqrt (∫ y, Wx y ^ 2) := hraw
      _ ≤ 2 * F ^ 2 + 2 * F * G :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (by simpa only [W] using hW2le) (by norm_num)) hprod
  have hWabs : |W x| ≤ Real.sqrt (2 * F ^ 2 + 2 * F * G) := by
    have hsqrtSq :
        Real.sqrt (2 * F ^ 2 + 2 * F * G) ^ 2 =
          2 * F ^ 2 + 2 * F * G := Real.sq_sqrt hK0
    nlinarith [sq_abs (W x), abs_nonneg (W x),
      Real.sqrt_nonneg (2 * F ^ 2 + 2 * F * G)]
  dsimp only [W] at hWabs
  rw [weightedPopulation, abs_mul,
    abs_of_pos (Real.exp_pos _)] at hWabs
  have hexp : Real.exp (-eta * x) * Real.exp (eta * x) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    |u t x - U x| = Real.exp (-eta * x) *
        (Real.exp (eta * x) * |u t x - U x|) := by
          rw [← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (-eta * x) *
        Real.sqrt (2 * F ^ 2 + 2 * F * G) :=
      mul_le_mul_of_nonneg_left hWabs (Real.exp_pos _).le
    _ = Real.sqrt (2 * F ^ 2 + 2 * F * G) *
        Real.exp (-eta * x) := by ring




section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
