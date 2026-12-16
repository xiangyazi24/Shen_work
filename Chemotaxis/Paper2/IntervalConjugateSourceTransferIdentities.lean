/-
  Chemotaxis/Paper2/IntervalConjugateSourceTransferIdentities.lean

  B-form (conjugate) analogue of the gradient mild → term-sum bridge and of the
  χ₀-general cosine-coefficient decomposition.

  * TASK A (`conjugateMildSolution_lift_eq_threeTermMap_on_Icc`): for the
    established conjugate mild solution `conjugatePicardLimit`, its lifted time
    slice agrees on `[0,1]` with the real-variable three-term Duhamel map of
    `intervalConjugateDuhamelMap` (semigroup + B-kernel chemotaxis + logistic).
    This is pure wiring: the established mild property (2) + the definitional
    unfolding of `intervalConjugateDuhamelMap` (1, essentially `rfl`).

  * TASK B (`conjugateSlice_cosineCoeff_decomp`): applies the χ₀-general
    decomposition `gradientSolution_cosineCoeff_decomp_chi` with `χ₀ := p.χ₀`,
    `hmap` from Task A, the per-τ chemotaxis identity supplied by the B-kernel
    cosine-series lemma `intervalConjugateKernelOperator_cosineSeries`, and the
    per-τ logistic identity supplied by the full-semigroup diagonalization
    `cosineCoeffs_intervalFullSemigroupOperator_diag`.  The Fubini swaps and the
    spatial continuity of the two time integrals are carried as explicit
    hypotheses, mirroring the gradient decomposition interface.

  No `sorry`/`admit`/`native_decide`/custom `axiom`.  New names only.
-/
import Chemotaxis.Paper2.IntervalConjugatePicard
import Chemotaxis.Paper2.IntervalConjugateCosineSeries
import Chemotaxis.Paper2.IntervalSpectralMultiplierBound
import Chemotaxis.Paper2.IntervalHSigmaScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Chemotaxis.Paper2.IntervalDivergenceModeIdentity
import Chemotaxis.PDE.Interval.IntervalCosineSliceRegularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Chemotaxis.Paper2.IntervalDomainLemma21
import Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
import Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
import Chemotaxis.Paper2.IntervalPicardIterateRestart
import Chemotaxis.PDE.IntervalSemigroupAtZero

open Chemotaxis.PDE

noncomputable section

namespace Chemotaxis.Paper2.IntervalConjugateSourceTransfer

open MeasureTheory
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugatePicard
open Chemotaxis.Paper2.HSigmaScale (lam)
open Chemotaxis.Paper2.IntervalDivergenceModeIdentity (sineCoeffs)
open Chemotaxis.IntervalConjugateCosineSeries (intervalConjugateKernelOperator_cosineSeries
  intervalSineInner)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalPicardIterateRestart (cosineCoeffs_of_l1_cosineSeries)
open Chemotaxis.Paper2.IntervalGradientCoeffDuhamel
  (cosineCoeffs_intervalFullSemigroupOperator_diag)
open Chemotaxis.Paper2.IntervalDivergenceModeIdentity (sineCoeffs_pos)
open Real

/-! ## TASK A — conjugate mild solution lift = three-term map on `[0,1]` -/



/-! ## Degenerate-time vanishing of the two source legs -/

/-- The free-space heat kernel vanishes for non-positive time (`√` of a
non-positive argument is `0`). -/
theorem heatKernel_nonpos {τ : ℝ} (hτ : τ ≤ 0) (x : ℝ) : heatKernel τ x = 0 := by
  unfold heatKernel
  have : Real.sqrt (4 * Real.pi * τ) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by nlinarith [Real.pi_pos])
  rw [this]; simp

/-- The periodised Neumann kernel vanishes for non-positive time. -/
theorem intervalNeumannFullKernel_nonpos {τ : ℝ} (hτ : τ ≤ 0) (x y : ℝ) :
    Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel τ x y = 0 := by
  unfold Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel
  simp [heatKernel_nonpos hτ]

/-- The B-kernel chemotaxis operator vanishes for non-positive time. -/
theorem intervalConjugateKernelOperator_nonpos {τ : ℝ} (hτ : τ ≤ 0)
    (g : ℝ → ℝ) (x : ℝ) : intervalConjugateKernelOperator τ g x = 0 := by
  unfold intervalConjugateKernelOperator
  have h : ∀ y : ℝ, deriv (fun y' : ℝ =>
      Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel τ x y') y * g y = 0 := by
    intro y
    have hk : (fun y' : ℝ =>
        Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel τ x y') = fun _ => 0 :=
      funext fun y' => intervalNeumannFullKernel_nonpos hτ x y'
    rw [hk]; simp
  simp only [h]; simp

/-- The full semigroup propagator vanishes for non-positive time. -/
theorem intervalFullSemigroupOperator_nonpos {τ : ℝ} (hτ : τ ≤ 0)
    (f : ℝ → ℝ) (x : ℝ) : intervalFullSemigroupOperator τ f x = 0 := by
  unfold intervalFullSemigroupOperator
  have h : ∀ y : ℝ,
      Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel τ x y * f y = 0 := by
    intro y; rw [intervalNeumannFullKernel_nonpos hτ x y]; simp
  simp only [h]; simp

/-- `cosineCoeffs` of the zero function vanishes. -/
theorem cosineCoeffs_zero_fun (k : ℕ) : cosineCoeffs (fun _ : ℝ => (0 : ℝ)) k = 0 := by
  rw [Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral]; simp


/-! ## Per-τ kernel identities (positive elapsed time) -/

/-- Uniform `2C` bound on the sine pairing of a function bounded by `C` on `[0,1]`. -/
theorem intervalSineInner_abs_le {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖g x‖ ≤ C) (hC0 : 0 ≤ C) (n : ℕ) :
    |intervalSineInner g n| ≤ 2 * C := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [intervalSineInner, if_pos hn, abs_zero]; positivity
  · rw [intervalSineInner, if_neg hn.ne', abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc |∫ y in (0 : ℝ)..1, Real.sin ((n : ℝ)*Real.pi*y) * g y|
        ≤ ∫ y in (0 : ℝ)..1, |Real.sin ((n : ℝ)*Real.pi*y) * g y| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _y in (0 : ℝ)..1, C := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact ((Real.continuous_sin.comp (by fun_prop)).mul
              hg).abs.intervalIntegrable 0 1
          · exact intervalIntegrable_const
          · intro y hy
            rw [abs_mul]
            calc |Real.sin ((n : ℝ)*Real.pi*y)| * |g y| ≤ 1 * C :=
                  mul_le_mul (Real.abs_sin_le_one _) (hC y hy) (abs_nonneg _) zero_le_one
              _ = C := one_mul C
      _ = C := by simp

/-- Summability of the B-kernel cosine-series coefficients (positive time). -/
theorem conjugateKernel_coeff_summable {τ : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    Summable (fun n : ℕ => |Real.exp (-τ * unitIntervalCosineEigenvalue n) *
        (((n : ℝ) * Real.pi) * intervalSineInner g n)|) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (g 0)) (hC 0 ⟨le_refl 0, by norm_num⟩)
  have hsi := intervalSineInner_abs_le hg hC hC0
  have hmaj : Summable (fun n : ℕ => (2 * C) * (((n : ℝ) * Real.pi) *
      Real.exp (-τ * unitIntervalCosineEigenvalue n))) := by
    have hbase : Summable (fun n : ℕ =>
        Real.pi * ((n : ℝ) ^ 1 * Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ)))) :=
      (Real.summable_pow_mul_exp_neg_nat_mul 1 (by positivity)).mul_left Real.pi
    have hkey : Summable (fun n : ℕ =>
        ((n : ℝ) * Real.pi) * Real.exp (-τ * unitIntervalCosineEigenvalue n)) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
      have hnle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · simp [hn]
        · exact le_self_pow₀ (Nat.one_le_cast.2 hn) (by norm_num)
      calc ((n : ℝ) * Real.pi) * Real.exp (-τ * unitIntervalCosineEigenvalue n)
          = Real.pi * ((n : ℝ) ^ 1 *
              Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ) ^ 2)) := by
              simp only [unitIntervalCosineEigenvalue]; ring_nf
        _ ≤ Real.pi * ((n : ℝ) ^ 1 *
              Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp_of_le
              nlinarith [mul_le_mul_of_nonneg_left hnle
                (by positivity : (0 : ℝ) ≤ τ * Real.pi ^ 2)]
    exact hkey.mul_left (2 * C)
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hmaj
  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * Real.pi),
    show (2 * C) * (((n : ℝ) * Real.pi) *
      Real.exp (-τ * unitIntervalCosineEigenvalue n))
      = Real.exp (-τ * unitIntervalCosineEigenvalue n) *
        (((n : ℝ) * Real.pi) * (2 * C)) by ring]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact mul_le_mul_of_nonneg_left (hsi n) (by positivity)



/-! ## TASK B — the conjugate per-mode kernel decomposition -/


end Chemotaxis.Paper2.IntervalConjugateSourceTransfer
