import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingHolderWindowNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityFourProfilePower

open Chemotaxis.Paper1

open Filter MeasureTheory Real Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Natural power modulus for the exact-weight generator forcing

The scalar coefficients in the expanded forcing inherit the canonical
positive-time square-root modulus of the population.  When `1 < m < 2`,
the coefficient multiplying the weighted population is only
`(m - 1) / 2`-Holder in time.  The apparently singular secant in `b₂` is
removed by pairing it with the positive reference wave.
-/

/-- The unit-power secant is identically one. -/
theorem meanCoefficient_one (s r : ℝ) :
    meanCoefficient 1 s r = 1 := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr]
    simp only [Real.rpow_one]
    exact div_self (sub_ne_zero.mpr hsr)

/-- For `1 < beta < 2`, the fixed-reference secant of `s ↦ s^beta` is
`(beta-1)`-Holder in its moving endpoint, uniformly up to the origin. -/
theorem meanCoefficient_sub_abs_le_rpow_of_one_lt_of_lt_two
    {beta M s t r : ℝ}
    (hbeta1 : 1 < beta) (hbeta2 : beta < 2) (hM : 0 ≤ M)
    (hs : s ∈ Set.Icc (0 : ℝ) M)
    (ht : t ∈ Set.Icc (0 : ℝ) M)
    (hr : r ∈ Set.Icc (0 : ℝ) M) :
    |meanCoefficient beta s r -
        meanCoefficient beta t r| ≤
      beta * |s - t| ^ (beta - 1) := by
  have _ := hM
  let as : ℝ → ℝ := fun tau => tau * s + (1 - tau) * r
  let bt : ℝ → ℝ := fun tau => tau * t + (1 - tau) * r
  let C : ℝ := beta * |s - t| ^ (beta - 1)
  have hbeta : 1 ≤ beta := hbeta1.le
  have hq0 : 0 ≤ beta - 1 := by linarith
  have hq1 : beta - 1 ≤ 1 := by linarith
  have hbeta0 : 0 ≤ beta := le_trans zero_le_one hbeta
  have hC0 : 0 ≤ C :=
    mul_nonneg hbeta0 (Real.rpow_nonneg (abs_nonneg _) _)
  have hseg (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
      as tau ∈ Set.Icc (0 : ℝ) M ∧ bt tau ∈ Set.Icc (0 : ℝ) M := by
    have has := (convex_Icc (0 : ℝ) M).add_smul_sub_mem hr hs htau
    have hat := (convex_Icc (0 : ℝ) M).add_smul_sub_mem hr ht htau
    constructor
    · have heq : as tau = r + tau * (s - r) := by
        dsimp [as]
        ring
      rw [heq]
      exact has
    · have heq : bt tau = r + tau * (t - r) := by
        dsimp [bt]
        ring
      rw [heq]
      exact hat
  have hpoint (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
      |beta * (as tau ^ (beta - 1) - bt tau ^ (beta - 1))| ≤ C := by
    rcases hseg tau htau with ⟨has, hat⟩
    have hp := abs_nonneg_rpow_sub_rpow_le_abs_sub_rpow
      has.1 hat.1 hq0 hq1
    have htau0 : 0 ≤ tau := htau.1
    have htau1 : tau ≤ 1 := htau.2
    have hdiff : |as tau - bt tau| = tau * |s - t| := by
      rw [show as tau - bt tau = tau * (s - t) by
        dsimp [as, bt]
        ring]
      rw [abs_mul, abs_of_nonneg htau0]
    have htaupow : tau ^ (beta - 1) ≤ 1 := by
      simpa using Real.rpow_le_one htau0 htau1 hq0
    rw [abs_mul, abs_of_nonneg hbeta0]
    calc
      beta * |as tau ^ (beta - 1) - bt tau ^ (beta - 1)| ≤
          beta * |as tau - bt tau| ^ (beta - 1) :=
        mul_le_mul_of_nonneg_left hp hbeta0
      _ = beta * (tau ^ (beta - 1) * |s - t| ^ (beta - 1)) := by
        rw [hdiff, Real.mul_rpow htau0 (abs_nonneg _)]
      _ ≤ beta * (1 * |s - t| ^ (beta - 1)) := by
        gcongr
      _ = C := by simp [C]
  have hintS : IntervalIntegrable
      (fun tau : ℝ => beta * as tau ^ (beta - 1)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    apply Continuous.rpow_const
    · dsimp [as]
      fun_prop
    · intro _
      exact Or.inr hq0
  have hintT : IntervalIntegrable
      (fun tau : ℝ => beta * bt tau ^ (beta - 1)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    apply Continuous.rpow_const
    · dsimp [bt]
      fun_prop
    · intro _
      exact Or.inr hq0
  have hcoef :
      meanCoefficient beta s r - meanCoefficient beta t r =
        ∫ tau : ℝ in 0..1,
          beta * (as tau ^ (beta - 1) - bt tau ^ (beta - 1)) := by
    rw [← integralMeanCoefficient_eq hbeta,
      ← integralMeanCoefficient_eq hbeta]
    unfold integralMeanCoefficient
    rw [← intervalIntegral.integral_sub hintS hintT]
    apply intervalIntegral.integral_congr
    intro tau _
    dsimp [as, bt]
    ring
  rw [hcoef]
  simpa [Real.norm_eq_abs, abs_of_nonneg hC0] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := C)
      (f := fun tau : ℝ =>
        beta * (as tau ^ (beta - 1) - bt tau ^ (beta - 1)))
      (fun tau htau => by
        rw [Real.norm_eq_abs]
        exact hpoint tau (by
          simpa [Set.uIcc_of_le zero_le_one] using
            (Set.uIoc_subset_uIcc htau))))

/-- Pairing the sublinear secant with its positive reference removes the
singularity at zero.  This identity is valid for every `m ≥ 1`. -/
theorem meanCoefficient_mul_positive_reference
    {m s r : ℝ} (hm : 1 ≤ m) (hs : 0 ≤ s) (hr : 0 < r) :
    r * meanCoefficient (m - 1) s r =
      meanCoefficient m s r - s ^ (m - 1) := by
  have hr0 : 0 ≤ r := hr.le
  by_cases hsr : s = r
  · subst s
    rw [meanCoefficient, if_pos rfl,
      meanCoefficient, if_pos rfl]
    have hmul : r * r ^ (m - 2) = r ^ (m - 1) := by
      calc
        r * r ^ (m - 2) = r ^ (1 : ℝ) * r ^ (m - 2) := by
          rw [Real.rpow_one]
        _ = r ^ ((1 : ℝ) + (m - 2)) :=
          (Real.rpow_add hr 1 (m - 2)).symm
        _ = r ^ (m - 1) := by ring_nf
    calc
      r * ((m - 1) * r ^ (m - 1 - 1)) =
          (m - 1) * (r * r ^ (m - 2)) := by
        rw [show m - 1 - 1 = m - 2 by ring]
        ring
      _ = (m - 1) * r ^ (m - 1) := by rw [hmul]
      _ = m * r ^ (m - 1) - r ^ (m - 1) := by ring
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hsr)
    rw [mul_assoc, meanCoefficient_mul_sub, sub_mul,
      meanCoefficient_mul_sub]
    have hpow : s ^ m = s ^ (m - 1) * s := by
      calc
        s ^ m = s ^ ((m - 1) + 1) := by congr 1; ring
        _ = s ^ (m - 1) * s ^ (1 : ℝ) :=
          Real.rpow_add_of_nonneg hs (by linarith) (by norm_num)
        _ = s ^ (m - 1) * s := by rw [Real.rpow_one]
    have hrpow : r ^ m = r ^ (m - 1) * r := by
      calc
        r ^ m = r ^ ((m - 1) + 1) := by congr 1; ring
        _ = r ^ (m - 1) * r ^ (1 : ℝ) :=
          Real.rpow_add_of_nonneg hr0 (by linarith) (by norm_num)
        _ = r ^ (m - 1) * r := by rw [Real.rpow_one]
    rw [hpow, hrpow]
    ring

/-- Uniform continuous dependence of the resolver value on a bounded
nonnegative profile. -/
theorem frozenElliptic_diff_uniform_abs_le
    (p : CMParams) {M D : ℝ} {u w : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hu : IsCUnifBdd u) (hw : IsCUnifBdd w)
    (huM : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hwM : ∀ x, w x ∈ Set.Icc (0 : ℝ) M)
    (hD : ∀ x, |u x - w x| ≤ D) (x : ℝ) :
    |frozenElliptic p u x - frozenElliptic p w x| ≤
      rpowLip p.γ M * D := by
  have hL0 : 0 ≤ rpowLip p.γ M := rpowLip_nonneg p.hγ hM
  have hpower : ∀ y,
      |(u y) ^ p.γ - (w y) ^ p.γ| ≤ rpowLip p.γ M * D := by
    intro y
    calc
      |(u y) ^ p.γ - (w y) ^ p.γ| ≤
          rpowLip p.γ M * |u y - w y| := by
        simpa only [rpowLip] using
          abs_rpow_sub_rpow_le_of_mem_Icc p.hγ hM (huM y) (hwM y)
      _ ≤ rpowLip p.γ M * D :=
        mul_le_mul_of_nonneg_left (hD y) hL0
  have hkernel :
      (∫ y, Real.exp (-|x - y|) *
          |(u y) ^ p.γ - (w y) ^ p.γ|) ≤
        ∫ y, Real.exp (-|x - y|) * (rpowLip p.γ M * D) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun y =>
        mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
    · exact (exp_neg_abs_sub_integrable x).mul_const _
    · exact Filter.Eventually.of_forall fun y =>
        mul_le_mul_of_nonneg_left (hpower y) (Real.exp_nonneg _)
  have hbase := frozenElliptic_diff_abs_le p hu
    (fun y => (huM y).1) hw (fun y => (hwM y).1) x
  calc
    |frozenElliptic p u x - frozenElliptic p w x| ≤
        1 / 2 * ∫ y, Real.exp (-|x - y|) *
          |(u y) ^ p.γ - (w y) ^ p.γ| := hbase
    _ ≤ 1 / 2 * ∫ y,
        Real.exp (-|x - y|) * (rpowLip p.γ M * D) := by
      exact mul_le_mul_of_nonneg_left hkernel (by norm_num)
    _ = rpowLip p.γ M * D := by
      rw [integral_mul_const, exp_neg_abs_sub_integral_eq]
      ring

/-- Time exponent forced by the least regular sensitivity coefficient. -/
def forcingTimeExponent (p : CMParams) : ℝ :=
  if p.m = 1 then 1 / 2 else min 1 (p.m - 1) / 2

theorem forcingTimeExponent_pos (p : CMParams) :
    0 < forcingTimeExponent p := by
  unfold forcingTimeExponent
  by_cases hm : p.m = 1
  · rw [if_pos hm]
    norm_num
  · rw [if_neg hm]
    have hm1 : 1 < p.m := lt_of_le_of_ne p.hm (Ne.symm hm)
    have hmin : 0 < min (1 : ℝ) (p.m - 1) :=
      lt_min zero_lt_one (by linarith)
    positivity

theorem forcingTimeExponent_le_half (p : CMParams) :
    forcingTimeExponent p ≤ 1 / 2 := by
  unfold forcingTimeExponent
  by_cases hm : p.m = 1
  · rw [if_pos hm]
  · rw [if_neg hm]
    have hmin : min (1 : ℝ) (p.m - 1) ≤ 1 := min_le_left _ _
    linarith

/-- On a unit time scale, every square-root modulus is also a modulus with
the natural forcing exponent. -/
theorem rpow_half_le_rpow_forcingTimeExponent
    (p : CMParams) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    d ^ (1 / 2 : ℝ) ≤ d ^ forcingTimeExponent p := by
  exact Real.rpow_le_rpow_of_exponent_ge' hd0 hd1
    (forcingTimeExponent_pos p).le
    (forcingTimeExponent_le_half p)



/-- Every secant with exponent at least two is Lipschitz in its moving
endpoint, hence has the weaker natural forcing modulus. -/
theorem meanCoefficient_sub_abs_le_forcingTimeExponent_of_two_le
    (p : CMParams) {beta M Hu d s t r : ℝ}
    (hbeta : 2 ≤ beta) (hM : 0 ≤ M) (hHu : 0 ≤ Hu)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) M)
    (ht : t ∈ Set.Icc (0 : ℝ) M)
    (hr : r ∈ Set.Icc (0 : ℝ) M)
    (hHolder : |s - t| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    |meanCoefficient beta s r - meanCoefficient beta t r| ≤
      (beta * (beta - 1) * M ^ (beta - 2) * Hu) *
        d ^ forcingTimeExponent p := by
  have hsec := four_profile_secant_difference_bound_of_two_le
    (m := beta) (M := M) (a2 := s) (b2 := t) (a1 := r) (b1 := r)
      hbeta hM hs ht hr hr
  have hhalf := rpow_half_le_rpow_forcingTimeExponent p hd0 hd1
  calc
    |meanCoefficient beta s r - meanCoefficient beta t r| ≤
        beta * (beta - 1) * M ^ (beta - 2) * |s - t| := by
      simpa using hsec
    _ ≤ beta * (beta - 1) * M ^ (beta - 2) *
        (Hu * d ^ (1 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hHolder
        (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (Real.rpow_nonneg hM _))
    _ = (beta * (beta - 1) * M ^ (beta - 2) * Hu) *
        d ^ (1 / 2 : ℝ) := by ring
    _ ≤ (beta * (beta - 1) * M ^ (beta - 2) * Hu) *
        d ^ forcingTimeExponent p := by
      exact mul_le_mul_of_nonneg_left hhalf
        (mul_nonneg
          (mul_nonneg (mul_nonneg (by linarith) (by linarith))
            (Real.rpow_nonneg hM _)) hHu)



/-- Rewriting `b₂` through the logarithmic derivative removes the
sublinear secant `a_(m-1)` from the formula. -/
theorem fluxB2_eq_logDerivative_mul_regular_difference
    (p : CMParams) {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {q x : ℝ}
    (hu0 : 0 ≤ u q x) (hUpos : 0 < U x) :
    fluxB2 p u v U q x =
      p.m * (deriv U x / U x) * deriv (v q) x *
        (meanA p.m u U q x - (u q x) ^ (p.m - 1)) := by
  have hid := meanCoefficient_mul_positive_reference
    p.hm hu0 hUpos
  unfold fluxB2 meanA
  calc
    p.m * deriv U x * deriv (v q) x *
        meanCoefficient (p.m - 1) (u q x) (U x) =
      p.m * (deriv U x / U x) * deriv (v q) x *
        (U x * meanCoefficient (p.m - 1) (u q x) (U x)) := by
      field_simp [ne_of_gt hUpos]
    _ = p.m * (deriv U x / U x) * deriv (v q) x *
        (meanCoefficient p.m (u q x) (U x) -
          (u q x) ^ (p.m - 1)) := by rw [hid]






end Chemotaxis.Paper1
