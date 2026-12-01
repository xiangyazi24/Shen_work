/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.UpperBound

/-!
# The solution stays small near `0`

If `u` starts below `2ε` on `[0,1/2]` and `u ≤ 3`, then `u ≤ 2ε + L t` on
`[0,1/4]`, where `L` depends only on the parameters.  The barrier is
`2ε + L t + 4 (4x - 1)₊^j` with `j m ≥ 1`.
-/

open ShenWork.IntervalDomain ShenWork.Paper2 Filter Topology Set
open ShenWork.Paper2.IntervalDomainMMinPersistence

noncomputable section

namespace ShenWork.SlowChemotaxis

/-- For `n ≥ 2`, the derivative of `(z₊)^n` is `n (z₊)^(n-1)`. -/
theorem hasDerivAt_max_zero_pow {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    HasDerivAt (fun z : ℝ => max 0 z ^ n) (n * max 0 y ^ (n - 1)) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [max_eq_left hy.le, zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with z hz
    rw [max_eq_left (le_of_lt hz), zero_pow (by omega)]
  · rw [max_self, zero_pow (by omega), mul_zero]
    have hl : HasDerivWithinAt (fun z : ℝ => max 0 z ^ n) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr ?_ ?_
      · intro z hz
        rw [max_eq_left hz, zero_pow (by omega)]
      · rw [max_self, zero_pow (by omega)]
    have hr : HasDerivWithinAt (fun z : ℝ => max 0 z ^ n) 0 (Ici 0) 0 := by
      have h := (hasDerivAt_pow n (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
      rw [zero_pow (by omega : n - 1 ≠ 0), mul_zero] at h
      refine h.congr ?_ ?_
      · intro z hz
        rw [max_eq_right hz]
      · rw [max_self]
    have h := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  · rw [max_eq_right hy.le]
    refine (hasDerivAt_pow n y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    rw [max_eq_right (le_of_lt hz)]

/-- The ramp `(4x - 1)₊`, which is `0` on `[0,1/4]` and `1` at `1/2`. -/
def ramp (x : ℝ) : ℝ := max 0 (4 * x - 1)

/-- The ramp is nonnegative. -/
theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _

/-- The ramp is at most `1` on `(-∞, 1/2]`. -/
theorem ramp_le_one {x : ℝ} (hx : x ≤ 1 / 2) : ramp x ≤ 1 :=
  max_le zero_le_one (by linarith)

/-- The derivative of `ramp^n` for `n ≥ 2`. -/
theorem hasDerivAt_ramp_pow {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun z => ramp z ^ n) (4 * n * ramp x ^ (n - 1)) x := by
  have hin : HasDerivAt (fun z : ℝ => 4 * z - 1) 4 x := by
    simpa using ((hasDerivAt_id x).const_mul 4).sub_const 1
  have h := (hasDerivAt_max_zero_pow hn (4 * x - 1)).comp x hin
  refine h.congr_deriv ?_
  unfold ramp
  ring

/-- The bound for `u^(m-1) Y_x` at a contact point. -/
def driftBound (p : CM2Params) (j : ℕ) : ℝ := 4 ^ (p.m - 1) * (16 * j)

/-- The drift bound is nonnegative. -/
theorem driftBound_nonneg (p : CM2Params) (j : ℕ) : 0 ≤ driftBound p j :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)

/-- If `j m ≥ 1` and `U ≥ 4 ramp^j`, then `U^(m-1)` times the derivative of `4 ramp^j` is
bounded on `(-∞, 1/2]`.  This controls the drift term for either sign of `v_x`. -/
theorem rpow_mul_ramp_deriv_le {p : CM2Params} {j : ℕ} {U x : ℝ}
    (hm : p.m < 1) (hj : 2 ≤ j) (hjm : 1 ≤ j * p.m) (hx : x ≤ 1 / 2)
    (hU : 4 * ramp x ^ j ≤ U) :
    U ^ (p.m - 1) * (16 * j * ramp x ^ (j - 1)) ≤ driftBound p j := by
  rcases (ramp_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by omega), mul_zero, mul_zero]
    exact driftBound_nonneg p j
  · have hθ : 0 < 4 * ramp x ^ j := by positivity
    have hexp : ramp x ^ ((j : ℝ) * (p.m - 1)) * ramp x ^ (j - 1) =
        ramp x ^ ((j : ℝ) * p.m - 1) := by
      rw [← Real.rpow_natCast (ramp x) (j - 1), ← Real.rpow_add hpos,
        Nat.cast_sub (by omega : 1 ≤ j)]
      congr 1
      push_cast
      ring
    calc U ^ (p.m - 1) * (16 * j * ramp x ^ (j - 1))
        ≤ (4 * ramp x ^ j) ^ (p.m - 1) * (16 * j * ramp x ^ (j - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos hθ hU (by linarith)
      _ = driftBound p j *
            (ramp x ^ ((j : ℝ) * (p.m - 1)) * ramp x ^ (j - 1)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast (ramp x) j, ← Real.rpow_mul hpos.le]
          unfold driftBound
          ring
      _ = driftBound p j * ramp x ^ ((j : ℝ) * p.m - 1) := by rw [hexp]
      _ ≤ driftBound p j * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (driftBound_nonneg p j)
          exact Real.rpow_le_one hpos.le (ramp_le_one hx) (by linarith)
      _ = driftBound p j := mul_one _

/-- The growth rate of the barrier near `0`. -/
def nearZeroRate (p : CM2Params) (j : ℕ) : ℝ :=
  64 * j * ((j - 1 : ℕ) : ℝ) + lowerOrderBound p (driftBound p j) + 1

/-- The growth rate of the barrier is positive. -/
theorem nearZeroRate_pos {p : CM2Params} (hχ : 0 ≤ p.χ₀) (j : ℕ) :
    0 < nearZeroRate p j := by
  have h := lowerOrderBound_nonneg (p := p) hχ (driftBound_nonneg p j)
  unfold nearZeroRate
  positivity

/-- If `u` starts below `2ε` on `[0,1/2]` and `u ≤ 3`, then `u < 2ε + L t` on `[0,1/4]`, where
`L = nearZeroRate p j` depends only on the parameters and `j`. -/
theorem lt_near_zero {p : CM2Params} {T T₁ ε : ℝ} {j : ℕ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hχ : 0 ≤ p.χ₀) (hm : p.m < 1)
    (hj : 3 ≤ j) (hjm : 1 ≤ j * p.m) (hε : 0 < ε)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) (hT₁ : T₁ ≤ T)
    (h3 : ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x ≤ 3)
    (hinit : ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T₁ →
      ∀ x ∈ Icc (0 : ℝ) (1 / 2), intervalDomainLift (u t) x < 2 * ε) :
    ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc (0 : ℝ) (1 / 4),
      intervalDomainLift (u t) x < 2 * ε + nearZeroRate p j * t := by
  set L : ℝ := nearZeroRate p j with hL
  have hL0 : 0 < L := nearZeroRate_pos hχ j
  have hcont : Continuous ramp := by unfold ramp; fun_prop
  have hcmp := lt_barrier (d := 1 / 2)
    (Y := fun t x => 2 * ε + L * t + 4 * ramp x ^ j) (Yt := fun _ _ => L)
    (Y₁ := fun _ x => 16 * j * ramp x ^ (j - 1))
    (Y₂ := fun _ x => 64 * j * ((j - 1 : ℕ) : ℝ) * ramp x ^ (j - 1 - 1))
    hsol hT₁ (by norm_num) (by norm_num)
    (by
      apply Continuous.continuousOn
      unfold Function.uncurry
      fun_prop)
    (fun t _ x _ => by
      simpa using (((hasDerivAt_id t).const_mul L).const_add (2 * ε)).add_const
        (4 * ramp x ^ j))
    (fun t _ y =>
      (((hasDerivAt_ramp_pow (by omega : 2 ≤ j) y).const_mul 4).const_add
        (2 * ε + L * t)).congr_deriv (by ring))
    (fun t _ y =>
      ((hasDerivAt_ramp_pow (by omega : 2 ≤ j - 1) y).const_mul
        (16 * (j : ℝ))).congr_deriv (by ring))
    (fun _ _ => by fun_prop)
    (fun _ _ => by
      have : ramp 0 = 0 := by unfold ramp; norm_num
      beta_reduce
      rw [this, zero_pow (by omega), mul_zero])
    (Or.inl fun t ht => by
      have h := h3 t ht (1 / 2) (by norm_num)
      have hr : ramp (1 / 2) = 1 := by unfold ramp; norm_num
      have := mul_pos hL0 ht.1
      beta_reduce
      rw [hr, one_pow]
      linarith)
    (by
      obtain ⟨δ, hδ, h⟩ := hinit
      refine ⟨δ, hδ, fun t ht0 htδ htT x hx => ?_⟩
      have h1 := mul_pos hL0 ht0
      have h2 : 0 ≤ 4 * ramp x ^ j := by
        have := ramp_nonneg x
        positivity
      linarith [h t ht0 htδ htT x hx])
    (by
      intro t ht x hx _ heq hslope
      have hr0 := ramp_nonneg x
      have hr1 := ramp_le_one hx.2
      have hbase : 4 * ramp x ^ j ≤ intervalDomainLift (u t) x := by
        have := mul_pos hL0 ht.1
        rw [heq]
        linarith
      have h := lowerOrder_le (D := driftBound p j) hχ hsol
        ⟨ht.1, ht.2.trans_le hT₁⟩ ⟨hx.1, hx.2.trans (by norm_num)⟩ (h3 t ht)
        (by rw [hslope]; positivity)
        (by
          rw [hslope]
          exact rpow_mul_ramp_deriv_le hm (by omega) hjm hx.2 hbase)
      have hsecond : 64 * j * ((j - 1 : ℕ) : ℝ) * ramp x ^ (j - 1 - 1) ≤
          64 * j * ((j - 1 : ℕ) : ℝ) :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0 hr1)
      have hLdef : L = 64 * j * ((j - 1 : ℕ) : ℝ) +
          lowerOrderBound p (driftBound p j) + 1 := rfl
      linarith)
  intro t ht x hx
  have h := hcmp t ht x ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hr : ramp x = 0 := max_eq_left (by linarith [hx.2])
  simp only [hr, zero_pow (by omega : j ≠ 0), mul_zero, add_zero] at h
  exact h

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.lt_near_zero
