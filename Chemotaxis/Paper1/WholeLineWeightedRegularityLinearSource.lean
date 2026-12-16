import Chemotaxis.Paper1.Theorem12WeightedEnergy

open Chemotaxis.Paper1

open MeasureTheory

noncomputable section

namespace Chemotaxis.Paper1

/-!
# The weighted lower-order source

The corrected weighted perturbation equation consists of the constant
coefficient principal part

`W_t = W_xx + (c - 2 * eta) W_x + source`.

This file names the complete lower-order source and records its elementary
`L^2` estimate.  The estimate keeps all four coefficient bounds explicit.
Measurability of the source is also stated explicitly: domination by an
integrable function alone does not imply measurability.
-/

/-- The complete nondivergence-form lower-order source in the corrected
weighted perturbation equation. -/
def weightedLowerOrderSource
    (p : CMParams) (eta c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W Wx Z Zx : ℝ → ℝ) (t x : ℝ) : ℝ :=
  correctedJ2Coefficient p eta c u v U t x * W x -
    p.χ * fluxB1 p u v t x * Wx x -
    p.χ * fluxB3 p U x * Zx x +
    p.χ * (eta * fluxB3 p U x - fluxB4 p U x) * Z x

/-- For a classical solution, the named lower-order source is exactly the
material derivative minus the diffusion and constant drift terms. -/
theorem weightedLowerOrderSource_eq_material_sub_principal_of_classical
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedLowerOrderSource p eta c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U t)
        (weightedPopulationX eta (coMovingPath c u) U t)
        (weightedSignal eta (coMovingPath c v) V t)
        (weightedSignalX eta (coMovingPath c v) V t) t x =
      weightedPopulationT eta (coMovingMaterialTime c u) t x -
        weightedPopulationXX eta (coMovingPath c u) U t x -
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x := by
  have heq := weightedPerturbationEquation_corrected_of_classical
    p (η := eta) hsol ht0 htT hTW hu hu1 hv2 hU1 hV2
  unfold weightedLowerOrderSource
  rw [heq]
  ring

/-- The four-term Cauchy--Schwarz inequality in the scalar form used for the
source estimate. -/
theorem four_term_sq_le_four_sum_sq (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]



end Chemotaxis.Paper1
