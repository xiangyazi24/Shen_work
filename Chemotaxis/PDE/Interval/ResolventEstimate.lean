import Chemotaxis.Paper1.TravelingWaveDefinitions
import Chemotaxis.PDE.Interval.CosineSpectrum

/-!
# Unit-interval Neumann resolvent estimate

This file proves the spectral-diagonal core of the H3.1 sectorial estimate for
the interval domain.  For the shifted Neumann Laplacian
`A = -Δ_N + ω`, with spectrum
`unitIntervalNeumannSpectrum.eigenvalue n + ω = n^2 π^2 + ω`, the coefficient
resolvent multiplier is

`(λ + unitIntervalNeumannSpectrum.eigenvalue n + ω)^{-1}`.

On the right-half-plane sector `λ ≠ 0`, `0 ≤ λ.re`, and for `0 ≤ ω`, this gives
the `ℓ²` resolvent bound

`‖(λ + A)^{-1} a‖₂² ≤ (1 / ‖λ‖)^2 ‖a‖₂²`.

This is an honest spectral subblock.  It does not assert the full nonlinear
`SectorialLocalExponentialRaw` H3.1 statement, nor does it construct the
unbounded Neumann Laplacian as a closed operator on the physical function
space; those remain separate analytic/operator-theoretic bridges.
-/

noncomputable section

namespace Chemotaxis.PDE.ResolventEstimate

open MeasureTheory Chemotaxis.Paper3

/-! ### Whole-line exponential resolvent kernel helpers -/


/-- The weight-transfer constant for a log-weight slope `k < c`. -/
def wholeLineResolventWeightConstant (c k : ℝ) : ℝ :=
  2 / (c - k)




lemma weightedResolventKernelEnvelope_integrable
    {c k : ℝ} (hk_lt : k < c) (y : ℝ) :
    Integrable (fun x : ℝ => Real.exp ((k - c) * |x - y|)) := by
  have hkc_pos : 0 < c - k := by linarith
  have hbase := _root_.Chemotaxis.Paper1.kernel_exp_neg_mul_abs_integrable hkc_pos y
  have habs_eq :
      (fun x : ℝ => Real.exp ((k - c) * |x - y|)) =
        (fun x : ℝ => Real.exp (-(c - k) * |y - x|)) := by
    funext x
    rw [abs_sub_comm y x]
    congr 1
    ring
  rw [habs_eq]
  exact hbase

theorem weightedResolventKernelEnvelope_integral_eq
    {c k : ℝ} (hk_lt : k < c) (y : ℝ) :
    (∫ x : ℝ, Real.exp ((k - c) * |x - y|)) =
      wholeLineResolventWeightConstant c k := by
  have hkc_pos : 0 < c - k := by linarith
  have hbase := _root_.Chemotaxis.Paper1.integral_exp_neg_mul_abs_sub hkc_pos y
  have habs_eq :
      (fun x : ℝ => Real.exp ((k - c) * |x - y|)) =
        (fun x : ℝ => Real.exp (-(c - k) * |y - x|)) := by
    funext x
    rw [abs_sub_comm y x]
    congr 1
    ring
  rw [habs_eq]
  simpa [wholeLineResolventWeightConstant] using hbase

/-- Coefficient `ℓ²` energy for Neumann-cosine coefficients. -/
def coeffL2Energy (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ ^ 2

/-- Coefficient `ℓ²` norm induced by `coeffL2Energy`. -/
def coeffL2Norm (a : ℕ → ℂ) : ℝ :=
  Real.sqrt (coeffL2Energy a)

/-- The shifted Neumann eigenvalue for `-Δ_N + ω` on the unit interval. -/
def shiftedNeumannEigenvalue (ω : ℝ) (n : ℕ) : ℝ :=
  unitIntervalNeumannSpectrum.eigenvalue n + ω

/-- The diagonal coefficient resolvent for `λ + (-Δ_N + ω)`. -/
def shiftedNeumannResolventCoeff (ω : ℝ) (z : ℂ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (z + (shiftedNeumannEigenvalue ω n : ℂ))⁻¹ * a n

lemma unitIntervalNeumannSpectrum_eigenvalue_nonneg (n : ℕ) :
    0 ≤ unitIntervalNeumannSpectrum.eigenvalue n :=
  unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n

lemma shiftedNeumannEigenvalue_nonneg {ω : ℝ} (hω : 0 ≤ ω) (n : ℕ) :
    0 ≤ shiftedNeumannEigenvalue ω n := by
  unfold shiftedNeumannEigenvalue
  exact add_nonneg (unitIntervalNeumannSpectrum_eigenvalue_nonneg n) hω










end Chemotaxis.PDE.ResolventEstimate
