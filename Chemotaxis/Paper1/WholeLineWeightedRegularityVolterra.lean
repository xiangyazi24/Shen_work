import Chemotaxis.Paper1.WholeLineWeightedRegularityDuhamel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set
open scoped Interval

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Scalar Volterra closure for the weighted whole-line Picard scheme

The cap-weighted mild iteration is reduced to a nonnegative scalar history.
This file keeps the scalar induction separate from the spatial Schur estimates.
Every convolution used below carries an explicit `IntervalIntegrable`
hypothesis, so no conclusion relies on the convention for a non-integrable
integral.
-/

/-- Exact mass of the self-convolution of the heat-gradient kernel. -/
theorem intervalIntegral_betaHalf_kernel_eq_pi {r : ℝ} (hr : 0 < r) :
    ∫ s in (0 : ℝ)..r,
        (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) = Real.pi := by
  have htoC :
      ((∫ s in (0 : ℝ)..r,
          (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        ∫ s in (0 : ℝ)..r,
          (s : ℂ) ^ ((1 / 2 : ℂ) - 1) *
            ((r : ℂ) - s) ^ ((1 / 2 : ℂ) - 1) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.le] at hs
    have hs0 : 0 ≤ s := hs.1
    have hrs0 : 0 ≤ r - s := sub_nonneg.mpr hs.2
    have h1 :
        (((r - s : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
          ((r : ℂ) - s) ^ (-(2 : ℂ)⁻¹) := by
      simpa [Complex.ofReal_sub, one_div, neg_div] using
        Complex.ofReal_cpow hrs0 (-(1 / 2 : ℝ))
    have h2 :
        (((s : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
          (s : ℂ) ^ (-(2 : ℂ)⁻¹) := by
      simpa [one_div, neg_div] using
        Complex.ofReal_cpow hs0 (-(1 / 2 : ℝ))
    calc
      (((r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
          (((r - s : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((s : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
        Complex.ofReal_mul _ _
      _ = ((r : ℂ) - s) ^ (-(2 : ℂ)⁻¹) *
            (s : ℂ) ^ (-(2 : ℂ)⁻¹) := by rw [h1, h2]
      _ = (s : ℂ) ^ ((1 / 2 : ℂ) - 1) *
            ((r : ℂ) - s) ^ ((1 / 2 : ℂ) - 1) := by
        norm_num [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
  apply Complex.ofReal_injective
  rw [htoC]
  have hscaled := Complex.betaIntegral_scaled
    (s := (1 / 2 : ℂ)) (t := (1 / 2 : ℂ)) (a := r) hr
  rw [show ((1 / 2 : ℂ) + (1 / 2 : ℂ) - 1) = 0 by norm_num,
    Complex.cpow_zero, one_mul] at hscaled
  rw [hscaled, Complex.betaIntegral_eq_Gamma_mul_div]
  · rw [show ((1 / 2 : ℂ) + (1 / 2 : ℂ)) = 1 by norm_num,
      Complex.Gamma_one, Complex.Gamma_one_half_eq, div_one,
      ← Complex.cpow_add]
    · norm_num
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  · norm_num
  · norm_num

/-- The beta-half kernel is explicitly integrable; this hypothesis is kept
available to every later monotonicity estimate. -/
theorem intervalIntegrable_betaHalf_kernel {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable
      (fun s : ℝ =>
        (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) volume 0 r := by
  have hmid_pos : 0 < r / 2 := by linarith
  have h0mid : (0 : ℝ) ≤ r / 2 := hmid_pos.le
  have hmidr : r / 2 ≤ r := by linarith
  have hs_left :
      IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 (r / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hrsub_left_cont :
      ContinuousOn (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)))
        (Set.uIcc (0 : ℝ) (r / 2)) := by
    refine (continuous_const.sub continuous_id).continuousOn.rpow_const ?_
    intro s hs
    left
    rw [Set.uIcc_of_le h0mid] at hs
    have hrs : 0 < r - s := by nlinarith [hs.2, hr]
    simpa using ne_of_gt hrs
  have hleft :
      IntervalIntegrable
        (fun s : ℝ =>
          (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
        volume 0 (r / 2) := by
    simpa [mul_comm] using
      hs_left.mul_continuousOn hrsub_left_cont
  have hrsub_right :
      IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)))
        volume (r / 2) r := by
    refine intervalIntegrable_invSqrt_sub.mono_set (c := r / 2) (d := r) ?_
    intro x hx
    rw [Set.uIcc_of_le hmidr] at hx
    rw [Set.uIcc_of_le hr.le]
    exact ⟨h0mid.trans hx.1, hx.2⟩
  have hs_right_cont :
      ContinuousOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ)))
        (Set.uIcc (r / 2) r) := by
    refine continuous_id.continuousOn.rpow_const ?_
    intro s hs
    left
    rw [Set.uIcc_of_le hmidr] at hs
    exact ne_of_gt (hmid_pos.trans_le hs.1)
  have hright :
      IntervalIntegrable
        (fun s : ℝ =>
          (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
        volume (r / 2) r :=
    hrsub_right.mul_continuousOn hs_right_cont
  exact hleft.trans hright

/-- Convolution with the gradient kernel preserves the inverse-square-root
profile, with the exact beta-half constant. -/
theorem intervalIntegral_invSqrt_mul_le_of_invSqrt_majorant
    {r A : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : IntervalIntegrable
      (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)) * f s) volume 0 r)
    (hmajor : ∀ s ∈ Set.Icc (0 : ℝ) r,
      f s ≤ A * s ^ (-(1 / 2 : ℝ))) :
    (∫ s in (0 : ℝ)..r, (r - s) ^ (-(1 / 2 : ℝ)) * f s) ≤
      A * Real.pi := by
  let beta : ℝ → ℝ := fun s =>
    (r - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))
  have hbeta : IntervalIntegrable beta volume 0 r := by
    simpa only [beta] using intervalIntegrable_betaHalf_kernel hr
  have hupper : IntervalIntegrable (fun s => A * beta s) volume 0 r :=
    hbeta.const_mul A
  calc
    (∫ s in (0 : ℝ)..r, (r - s) ^ (-(1 / 2 : ℝ)) * f s) ≤
        ∫ s in (0 : ℝ)..r, A * beta s := by
      apply intervalIntegral.integral_mono_on hr.le hf hupper
      intro s hs
      calc
        (r - s) ^ (-(1 / 2 : ℝ)) * f s ≤
            (r - s) ^ (-(1 / 2 : ℝ)) *
              (A * s ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hmajor s hs)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        _ = A * beta s := by simp only [beta]; ring
    _ = A * (∫ s in (0 : ℝ)..r, beta s) := by
      rw [intervalIntegral.integral_const_mul]
    _ = A * Real.pi := by
      rw [show (∫ s in (0 : ℝ)..r, beta s) = Real.pi by
        simpa only [beta] using intervalIntegral_betaHalf_kernel_eq_pi hr]



/-- The constant-plus-gradient kernel is integrable on every forward time
interval. -/
theorem intervalIntegrable_const_add_mul_invSqrt_sub
    {t C0 C1 : ℝ} :
    IntervalIntegrable
      (fun s : ℝ => C0 + C1 * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
  exact intervalIntegrable_const.add
    (intervalIntegrable_invSqrt_sub.const_mul C1)



section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
