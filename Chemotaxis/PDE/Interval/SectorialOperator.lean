/-
  Chemotaxis/PDE/Interval/SectorialOperator.lean

  Spectral diagonal sectorial infrastructure for the unit-interval Neumann
  cosine basis.

  This file proves the Hilbert-space part of the H3.1 sectorial story: a
  diagonal generator on the complete cosine Hilbert basis has the expected
  semigroup law, real resolvent bound, spectral-bound semigroup estimate, and
  spectral-gap exponential decay in `L²`.

  It deliberately does not claim `SectorialLocalExponentialRaw`: that Paper3
  raw statement is a nonlinear small-data stability assertion for global
  classical solutions and still needs Duhamel/fixed-point estimates plus local
  Cauchy theory.
-/
import Chemotaxis.PDE.Interval.CosineSpectrum
import Chemotaxis.PDE.Interval.HeatKernelGradientEstimates
import Chemotaxis.Paper3.PersistenceAndStabilityCriteria
import Mathlib.Analysis.Complex.RealDeriv

open Chemotaxis.Paper2

open MeasureTheory
open scoped ENNReal lp

noncomputable section

namespace Chemotaxis.PDE.SectorialOperator

open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3

/-! ### Coefficient and cosine-Hilbert reconstruction model -/

/-- Unweighted coefficient `ℓ²` energy. -/
def coeffL2Energy (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ ^ 2

/-- Coefficient energy is nonnegative. -/
theorem coeffL2Energy_nonneg (a : ℕ → ℂ) :
    0 ≤ coeffL2Energy a := by
  exact tsum_nonneg fun n => sq_nonneg _

/-- Coefficient `ℓ²` norm induced by `coeffL2Energy`. -/
def coeffL2Norm (a : ℕ → ℂ) : ℝ :=
  Real.sqrt (coeffL2Energy a)

/-- Coefficient `ℓ²` norm is nonnegative. -/
theorem coeffL2Norm_nonneg (a : ℕ → ℂ) :
    0 ≤ coeffL2Norm a := by
  exact Real.sqrt_nonneg _





/-! ### Diagonal semigroup and resolvent on coefficients -/



/-- Diagonal semigroup multiplier `exp(t g_n)` on coefficients. -/
def diagonalSemigroupCoeff
    (growth : ℕ → ℝ) (t : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.exp (t * growth n) : ℂ) * a n





























/-! ### Unit-interval Paper3 linearized growth rates -/

/-- The scalar growth rate of the Paper3 linearized Neumann mode. -/
def unitIntervalLinearizedGrowth
    (p : CM2Params) (uStar vStar : ℝ) (n : ℕ) : ℝ :=
  sigma p uStar vStar (unitIntervalNeumannSpectrum.eigenvalue n)

/-- Full spectral upper bound for the unit-interval linearized operator. -/
def UnitIntervalLinearSpectralBound
    (p : CM2Params) (uStar vStar omega : ℝ) : Prop :=
  ∀ n : ℕ, unitIntervalLinearizedGrowth p uStar vStar n ≤ omega

/-- Full spectral gap for the unit-interval linearized operator. -/
def UnitIntervalLinearSpectralGap
    (p : CM2Params) (uStar vStar rate : ℝ) : Prop :=
  0 < rate ∧ UnitIntervalLinearSpectralBound p uStar vStar (-rate)

/-- Nonzero-mode spectral upper bound for the mass-constrained interval
linearization.  This is the right linear package for the minimal branch, where
the constant mode is neutral. -/
def UnitIntervalLinearMassSpectralBound
    (p : CM2Params) (uStar vStar omega : ℝ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → unitIntervalLinearizedGrowth p uStar vStar n ≤ omega

/-- Nonzero-mode spectral gap for the mass-constrained interval linearization. -/
def UnitIntervalLinearMassSpectralGap
    (p : CM2Params) (uStar vStar rate : ℝ) : Prop :=
  0 < rate ∧ UnitIntervalLinearMassSpectralBound p uStar vStar (-rate)




/-- If the logistic damping coefficient is zero and the sensitivity is
nonpositive, the linearized growth is bounded above by the Neumann diffusion
rate. -/
theorem sigma_le_neg_lambda_of_chi_nonpos_a_eq_zero
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hχ : p.χ₀ ≤ 0) (ha : p.a = 0)
    (huStar : 0 ≤ uStar) (hvStar : 0 ≤ vStar)
    (hlambda : 0 ≤ lambdaN) :
    sigma p uStar vStar lambdaN ≤ -lambdaN := by
  have hden_pos :
      0 < (1 + vStar) ^ p.β * (p.μ + lambdaN) := by
    exact mul_pos
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
      (by linarith [p.hμ])
  have hfrac_nonneg :
      0 ≤
        (uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN)) := by
    exact div_nonneg
      (mul_nonneg (Real.rpow_nonneg huStar _) hlambda)
      hden_pos.le
  have hchem_nonpos :
      p.χ₀ * p.ν * p.γ *
        ((uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN))) ≤ 0 := by
    have hcoef_nonneg :
        0 ≤ p.ν * p.γ *
          ((uStar ^ (p.m + p.γ - 1) * lambdaN) /
            ((1 + vStar) ^ p.β * (p.μ + lambdaN))) := by
      exact mul_nonneg (mul_pos p.hν p.hγ).le hfrac_nonneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hχ hcoef_nonneg]
  have hchem_nonpos' :
      p.χ₀ * p.ν * p.γ * (uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN)) ≤ 0 := by
    convert hchem_nonpos using 1
    ring
  unfold sigma
  rw [ha]
  nlinarith [hchem_nonpos']



/-- Nonpositive-sensitivity minimal branch: after removing the neutral
constant mode, the unit-interval linearization has the Neumann first-mode gap. -/
theorem UnitIntervalLinearMassSpectralGap.of_chi_nonpos_a_eq_zero
    (p : CM2Params) {uStar vStar : ℝ}
    (hχ : p.χ₀ ≤ 0) (ha : p.a = 0)
    (huStar : 0 ≤ uStar) (hvStar : 0 ≤ vStar) :
    UnitIntervalLinearMassSpectralGap p uStar vStar
      unitIntervalNeumannSpectrum.firstNonzero := by
  refine ⟨unitIntervalNeumannSpectrum_hasNeumannSpectrum.firstNonzero_pos, ?_⟩
  intro n hn
  calc
    unitIntervalLinearizedGrowth p uStar vStar n
        =
          sigma p uStar vStar
            (unitIntervalNeumannSpectrum.eigenvalue n) := rfl
    _ ≤ -unitIntervalNeumannSpectrum.eigenvalue n :=
          sigma_le_neg_lambda_of_chi_nonpos_a_eq_zero
            p hχ ha huStar hvStar
            (unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n)
    _ ≤ -unitIntervalNeumannSpectrum.firstNonzero := by
          have H := unitIntervalNeumannSpectrum_hasNeumannSpectrum
          have hle := H.firstNonzero_le_eigenvalue n hn
          linarith

/-- Minimal-equilibrium nonpositive-sensitivity branch: the nonzero modes have
the first Neumann spectral gap. -/
theorem minimalEquilibrium_UnitIntervalLinearMassSpectralGap_of_chi_nonpos
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : p.a = 0)
    {uStar : ℝ} (huStar : 0 < uStar) :
    let eq := minimalEquilibrium p uStar
    UnitIntervalLinearMassSpectralGap p eq.1 eq.2
      unitIntervalNeumannSpectrum.firstNonzero := by
  dsimp
  exact UnitIntervalLinearMassSpectralGap.of_chi_nonpos_a_eq_zero
    p hχ ha huStar.le
    (minimalEquilibrium_snd_pos p huStar).le













end Chemotaxis.PDE.SectorialOperator

end
