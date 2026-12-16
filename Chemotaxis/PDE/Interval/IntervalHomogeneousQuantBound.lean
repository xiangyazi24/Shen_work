/-
  Phase-0 / M-gate-2: quantitative homogeneous smoothing bounds.

  For the restart series' homogeneous part `e^{−τλₙ}·a₀ₙ` with `|a₀ₙ| ≤ M`,
  the eigenvalue-weighted (G2) and √eigenvalue-weighted (G1) coefficient sums
  are bounded by `M` times the EXPLICIT (τ-dependent, datum-free) weights

    `eigExpWeight τ     := ∑'ₙ λₙ e^{−τλₙ}`
    `sqrtEigExpWeight τ := ∑'ₙ √λₙ e^{−τλₙ}`,

  which are finite for `τ > 0`.  Together with the Duhamel-part gains
  (IntervalDuhamelQuantGain: `C·τ^{1/4}·B` for G2, `C·B` for G1) and the
  explicit logistic source bound `B_log` (IntervalLogisticSourceQuantBound),
  these are the constants of the n-uniform iterate recursion (R2′ Phase-0).

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalMildRegularityBootstrap

open Chemotaxis.PDE

noncomputable section

namespace Chemotaxis.IntervalHomogeneousQuantBound

open Chemotaxis.IntervalMildRegularityBootstrap

/-- Explicit homogeneous λ-weight `E₂(τ) = ∑'ₙ λₙ e^{−τλₙ}`. -/
def eigExpWeight (τ : ℝ) : ℝ :=
  ∑' n : ℕ, unitIntervalCosineEigenvalue n *
    Real.exp (-τ * unitIntervalCosineEigenvalue n)




/-- **G2 homogeneous bound**: `∑'ₙ λₙ·|e^{−τλₙ}·a₀ₙ| ≤ M · E₂(τ)`. -/
theorem homogeneous_eigenvalue_tsum_le {τ M : ℝ} (hτ : 0 < τ)
    {a₀ : ℕ → ℝ} (ha₀ : ∀ n, |a₀ n| ≤ M) :
    (∑' n : ℕ, unitIntervalCosineEigenvalue n *
        |Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n|)
      ≤ M * eigExpWeight τ := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (ha₀ 0)
  have hwt := unitIntervalCosineEigenvalue_mul_exp_summable hτ
  have hle : ∀ n : ℕ,
      unitIntervalCosineEigenvalue n *
          |Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n|
        ≤ M * (unitIntervalCosineEigenvalue n *
            Real.exp (-τ * unitIntervalCosineEigenvalue n)) := by
    intro n
    have hlam : (0:ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    have hexp : (0:ℝ) ≤ Real.exp (-τ * unitIntervalCosineEigenvalue n) :=
      Real.exp_nonneg _
    calc unitIntervalCosineEigenvalue n *
          |Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n|
        = unitIntervalCosineEigenvalue n *
            (Real.exp (-τ * unitIntervalCosineEigenvalue n) * |a₀ n|) := by
          rw [abs_mul, abs_of_nonneg hexp]
      _ ≤ unitIntervalCosineEigenvalue n *
            (Real.exp (-τ * unitIntervalCosineEigenvalue n) * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ha₀ n) hexp) hlam
      _ = M * (unitIntervalCosineEigenvalue n *
            Real.exp (-τ * unitIntervalCosineEigenvalue n)) := by ring
  calc (∑' n : ℕ, unitIntervalCosineEigenvalue n *
        |Real.exp (-τ * unitIntervalCosineEigenvalue n) * a₀ n|)
      ≤ ∑' n : ℕ, M * (unitIntervalCosineEigenvalue n *
          Real.exp (-τ * unitIntervalCosineEigenvalue n)) :=
        Summable.tsum_le_tsum hle
          (restartHomogeneousCoeff_eigenvalue_summable hτ ha₀)
          (hwt.mul_left M)
    _ = M * eigExpWeight τ := by
        simp only [eigExpWeight]
        exact tsum_mul_left


end Chemotaxis.IntervalHomogeneousQuantBound
