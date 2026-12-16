import Chemotaxis.Paper2.IntervalSharpSpectralCalculus
import Mathlib.Topology.MetricSpace.Holder

/-!
# Sharp Hilbert-to-Hölder embedding for the unit-interval Neumann spectrum

This file fills the fractional exponent gap in the `q = 2` branch of Paper 2,
Lemma 2.2.  The proof is entirely spectral: interpolate the uniform and
Lipschitz bounds of each cosine mode, and then apply weighted Cauchy--Schwarz.
-/

noncomputable section

namespace Chemotaxis.Paper2.IntervalSharpSpectralHolderEmbedding

open Chemotaxis.PDE.FractionalPower
open Chemotaxis.Paper2.IntervalSharpSpectralCalculus

/-- Reciprocal trace for a spatial Hölder exponent `theta`.  Since the
frequency is `sqrt(lambda_n)`, the squared trace weight is
`lambda_n^theta (1 + lambda_n)^(-2 sigma)`. -/
def holderReciprocalFractionalPowerWeight
    (sigma theta : ℝ) (n : ℕ) : ℝ :=
  neumannEigenvalue 1 n ^ theta *
    reciprocalFractionalPowerWeight 1 sigma n

theorem holderReciprocalFractionalPowerWeight_nonneg
    (sigma theta : ℝ) (n : ℕ) :
    0 ≤ holderReciprocalFractionalPowerWeight sigma theta n := by
  exact mul_nonneg
    (Real.rpow_nonneg (neumannEigenvalue_nonneg 1 n) theta)
    (reciprocalFractionalPowerWeight_nonneg 1 sigma n)

/-- The Hölder trace is dominated by the ordinary reciprocal trace at the
reduced fractional order `sigma - theta/2`. -/
theorem holderReciprocalFractionalPowerWeight_le_reduced
    {sigma theta : ℝ} (htheta : 0 ≤ theta) (n : ℕ) :
    holderReciprocalFractionalPowerWeight sigma theta n ≤
      reciprocalFractionalPowerWeight 1 (sigma - theta / 2) n := by
  let lam : ℝ := neumannEigenvalue 1 n
  let b : ℝ := 1 + lam
  have hlam : 0 ≤ lam := neumannEigenvalue_nonneg 1 n
  have hb : 0 < b := by dsimp [b]; linarith
  have hlam_le : lam ≤ b := by dsimp [b]; linarith
  have hpow : lam ^ theta ≤ b ^ theta :=
    Real.rpow_le_rpow hlam hlam_le htheta
  have hrecip : 0 ≤ reciprocalFractionalPowerWeight 1 sigma n :=
    reciprocalFractionalPowerWeight_nonneg 1 sigma n
  calc
    holderReciprocalFractionalPowerWeight sigma theta n =
        lam ^ theta * reciprocalFractionalPowerWeight 1 sigma n := by
      rfl
    _ ≤ b ^ theta * reciprocalFractionalPowerWeight 1 sigma n :=
      mul_le_mul_of_nonneg_right hpow hrecip
    _ = reciprocalFractionalPowerWeight 1 (sigma - theta / 2) n := by
      dsimp [reciprocalFractionalPowerWeight, fractionalPowerWeight, b, lam]
      rw [← Real.rpow_neg (one_add_neumannEigenvalue_pos 1 n).le,
        ← Real.rpow_neg (one_add_neumannEigenvalue_pos 1 n).le,
        ← Real.rpow_add (one_add_neumannEigenvalue_pos 1 n)]
      congr 1
      ring

/-- Exact one-dimensional trace condition for the Hilbert Hölder embedding. -/
theorem holderReciprocalFractionalPowerWeight_summable
    {sigma theta : ℝ} (htheta : 0 ≤ theta)
    (hgap : theta < 2 * sigma - 1 / 2) :
    Summable fun n : ℕ =>
      holderReciprocalFractionalPowerWeight sigma theta n := by
  have hreduced : 1 / 4 < sigma - theta / 2 := by linarith
  exact Summable.of_nonneg_of_le
    (holderReciprocalFractionalPowerWeight_nonneg sigma theta)
    (holderReciprocalFractionalPowerWeight_le_reduced htheta)
    (reciprocalFractionalPowerWeight_summable_of_sigma_gt_quarter
      (L := (1 : ℝ)) (sigma := sigma - theta / 2) (by norm_num) hreduced)

/-- Absolute coefficient weight appropriate for a `theta`-Hölder difference. -/
def holderCoeffNorm (theta : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  neumannEigenvalue 1 n ^ (theta / 2) * ‖a n‖

theorem holderCoeffNorm_nonneg
    (theta : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    0 ≤ holderCoeffNorm theta a n := by
  exact mul_nonneg
    (Real.rpow_nonneg (neumannEigenvalue_nonneg 1 n) (theta / 2))
    (norm_nonneg _)

theorem neumannEigenvalue_rpow_half_sq
    {theta : ℝ} (n : ℕ) :
    (neumannEigenvalue 1 n ^ (theta / 2)) ^ 2 =
      neumannEigenvalue 1 n ^ theta := by
  have hlam : 0 ≤ neumannEigenvalue 1 n := neumannEigenvalue_nonneg 1 n
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hlam]
  congr 1
  ring

theorem sqrt_fractionalEnergy_mul_sqrt_holderTrace_eq_holderCoeffNorm
    (sigma theta : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    Real.sqrt (fractionalPowerEnergyTerm 1 sigma a n) *
        Real.sqrt (holderReciprocalFractionalPowerWeight sigma theta n) =
      holderCoeffNorm theta a n := by
  have henergy : 0 ≤ fractionalPowerEnergyTerm 1 sigma a n :=
    fractionalPowerEnergyTerm_nonneg 1 sigma a n
  rw [← Real.sqrt_mul henergy]
  have hwpos : 0 < fractionalPowerWeight 1 sigma n :=
    fractionalPowerWeight_pos 1 sigma n
  have hprod :
      fractionalPowerEnergyTerm 1 sigma a n *
          holderReciprocalFractionalPowerWeight sigma theta n =
        (holderCoeffNorm theta a n) ^ 2 := by
    unfold fractionalPowerEnergyTerm
      holderReciprocalFractionalPowerWeight holderCoeffNorm
      reciprocalFractionalPowerWeight
    field_simp [hwpos.ne']
    rw [neumannEigenvalue_rpow_half_sq]
  rw [hprod, Real.sqrt_sq (holderCoeffNorm_nonneg theta a n)]

/-- Weighted Cauchy--Schwarz controls the absolute Hölder coefficients by the
fractional graph energy and the sharp Hölder trace. -/
theorem summable_and_tsum_holderCoeffNorm_le
    {sigma theta : ℝ} (a : ℕ → ℂ)
    (henergy : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma a n)
    (htrace : Summable fun n : ℕ =>
      holderReciprocalFractionalPowerWeight sigma theta n) :
    (Summable fun n : ℕ => holderCoeffNorm theta a n) ∧
      (∑' n : ℕ, holderCoeffNorm theta a n) ≤
        (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) ^
            (1 / (2 : ℝ)) *
          (∑' n : ℕ,
            holderReciprocalFractionalPowerWeight sigma theta n) ^
              (1 / (2 : ℝ)) := by
  let f : ℕ → ℝ := fun n =>
    Real.sqrt (fractionalPowerEnergyTerm 1 sigma a n)
  let g : ℕ → ℝ := fun n =>
    Real.sqrt (holderReciprocalFractionalPowerWeight sigma theta n)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => Real.sqrt_nonneg _
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n => Real.sqrt_nonneg _
  have hf_sum : Summable fun n : ℕ => f n ^ (2 : ℝ) := by
    dsimp [f]
    convert henergy using 1
    ext n
    rw [Real.rpow_two,
      Real.sq_sqrt (fractionalPowerEnergyTerm_nonneg 1 sigma a n)]
  have hg_sum : Summable fun n : ℕ => g n ^ (2 : ℝ) := by
    dsimp [g]
    convert htrace using 1
    ext n
    rw [Real.rpow_two,
      Real.sq_sqrt
        (holderReciprocalFractionalPowerWeight_nonneg sigma theta n)]
  have hholder := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    Real.HolderConjugate.two_two hf_nonneg hg_nonneg hf_sum hg_sum
  constructor
  · dsimp [f, g] at hholder
    simpa
      [sqrt_fractionalEnergy_mul_sqrt_holderTrace_eq_holderCoeffNorm]
      using hholder.1
  · dsimp [f, g] at hholder
    simpa
      [sqrt_fractionalEnergy_mul_sqrt_holderTrace_eq_holderCoeffNorm,
        Real.rpow_two, Real.sq_sqrt,
        fractionalPowerEnergyTerm_nonneg,
        holderReciprocalFractionalPowerWeight_nonneg]
      using hholder.2







end Chemotaxis.Paper2.IntervalSharpSpectralHolderEmbedding
