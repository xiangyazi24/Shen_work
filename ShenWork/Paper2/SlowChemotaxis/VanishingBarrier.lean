/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.UpperBound

/-!
# The barrier that forces vanishing at `0`

For `k = 1/(1-m)` the function `A (x² + τ - t)^k` vanishes at `(τ, 0)`.  If the
chemotaxis term is at least `c u^m` near `0`, and `A` is small compared with
`c`, it is a strict supersolution, so `u(t,0) < A (τ - t)^k`.
-/

open ShenWork.IntervalDomain ShenWork.Paper2 Filter Topology Set
open ShenWork.Paper2.IntervalDomainMMinPersistence

noncomputable section

namespace ShenWork.SlowChemotaxis

/-- The second space derivative of `A (x² + r)^k`, bounded by its value in
terms of `s = x² + r`, where `r ≥ 0`. -/
theorem barrier_second_deriv_le {A k s x : ℝ} (hA : 0 ≤ A) (hk : 1 ≤ k)
    (hs : 0 < s) (hxs : x ^ 2 ≤ s) :
    2 * A * k * s ^ (k - 1) + 4 * A * k * (k - 1) * x ^ 2 * s ^ (k - 1 - 1) ≤
      A * k * (4 * k - 2) * s ^ (k - 1) := by
  have hpow : x ^ 2 * s ^ (k - 1 - 1) ≤ s ^ (k - 1) := by
    calc x ^ 2 * s ^ (k - 1 - 1) ≤ s * s ^ (k - 1 - 1) :=
          mul_le_mul_of_nonneg_right hxs (Real.rpow_nonneg hs.le _)
      _ = s ^ (k - 1) := by
          rw [Real.rpow_sub_one hs.ne' (k - 1)]
          field_simp
  have hcoef : 0 ≤ 4 * A * k * (k - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h := mul_le_mul_of_nonneg_left hpow hcoef
  linarith

/-- Let `k m = k - 1` and `A (k (4k - 1) + a) < χ₀ c A^m`.  If the chemotaxis term is at least
`c u^m` on `[0,d]` whenever `u_x ≥ 0`, and `A (x² + τ - t)^k` is above `u` at small times and
at `x = d`, then it stays above `u` on `(0,τ) × [0,d]`. -/
theorem lt_vanishing_barrier {p : CM2Params} {T τ d A k c : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) (hτ : τ ≤ T)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hdτ : d ^ 2 + τ ≤ 1)
    (hA : 0 < A) (hk : 1 ≤ k) (hkm : k * p.m = k - 1)
    (hAc : A * (k * (4 * k - 1) + p.a) < p.χ₀ * (A ^ p.m * c))
    (hflux : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Icc 0 d,
      0 ≤ deriv (intervalDomainLift (u t)) x →
      intervalDomainLift (u t) x ^ p.m * c ≤ classicalChemDivMPhysicalRep p u v t x)
    (hlateral : ∀ t ∈ Ioo 0 τ, intervalDomainLift (u t) d < A * (d ^ 2) ^ k)
    (hinit : ∃ δ > 0, ∀ t, 0 < t → t < δ → t < τ →
      ∀ x ∈ Icc 0 d, intervalDomainLift (u t) x < A * (x ^ 2 + τ - t) ^ k) :
    ∀ t ∈ Ioo 0 τ, ∀ x ∈ Icc 0 d,
      intervalDomainLift (u t) x < A * (x ^ 2 + τ - t) ^ k := by
  have hk0 : 0 < k := one_pos.trans_le hk
  have hspos : ∀ t ∈ Ioo 0 τ, ∀ x : ℝ, 0 < x ^ 2 + τ - t := by
    intro t ht x
    have := sq_nonneg x
    linarith [ht.2]
  have hsx : ∀ t x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 + τ - t) (2 * x) x := by
    intro t x
    simpa using ((hasDerivAt_pow 2 x).add_const τ).sub_const t
  refine lt_barrier (d := d) (Y := fun t x => A * (x ^ 2 + τ - t) ^ k)
    (Yt := fun t x => -(A * k * (x ^ 2 + τ - t) ^ (k - 1)))
    (Y₁ := fun t x => 2 * A * k * (x * (x ^ 2 + τ - t) ^ (k - 1)))
    (Y₂ := fun t x => 2 * A * k * (x ^ 2 + τ - t) ^ (k - 1) +
      4 * A * k * (k - 1) * x ^ 2 * (x ^ 2 + τ - t) ^ (k - 1 - 1))
    hsol hτ hd0 hd1 ?_ ?_ ?_ ?_ ?_ ?_ (Or.inl ?_) hinit ?_
  · apply Continuous.continuousOn
    unfold Function.uncurry
    exact continuous_const.mul
      ((by fun_prop : Continuous fun q : ℝ × ℝ => q.2 ^ 2 + τ - q.1).rpow_const
        fun _ => Or.inr hk0.le)
  · intro t ht x _
    have hin : HasDerivAt (fun r : ℝ => x ^ 2 + τ - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (x ^ 2 + τ)
    exact ((hin.rpow_const (p := k) (Or.inl (hspos t ht x).ne')).const_mul
      A).congr_deriv (by ring)
  · intro t ht y
    exact (((hsx t y).rpow_const (p := k) (Or.inl (hspos t ht y).ne')).const_mul
      A).congr_deriv (by ring)
  · intro t ht y
    have h := ((hasDerivAt_id y).mul ((hsx t y).rpow_const (p := k - 1)
      (Or.inl (hspos t ht y).ne'))).const_mul (2 * A * k)
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  · intro t ht
    have hc : Continuous fun y : ℝ => y ^ 2 + τ - t := by fun_prop
    exact (continuous_const.mul
        (hc.rpow_const fun y => Or.inl (hspos t ht y).ne')).add
      ((by fun_prop : Continuous fun y : ℝ => 4 * A * k * (k - 1) * y ^ 2).mul
        (hc.rpow_const fun y => Or.inl (hspos t ht y).ne'))
  · intro t _
    simp
  · intro t ht
    refine (hlateral t ht).trans_le ?_
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    exact Real.rpow_le_rpow (sq_nonneg d) (by linarith [ht.2]) hk0.le
  · intro t ht x hx _ heq hslope
    beta_reduce at heq hslope ⊢
    set s : ℝ := x ^ 2 + τ - t with hs
    have hs0 : 0 < s := hspos t ht x
    have hxs : x ^ 2 ≤ s := by linarith [ht.2]
    have hs1 : s ≤ 1 := by
      have : x ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      linarith [ht.1]
    set P : ℝ := s ^ (k - 1) with hP
    have hP0 : 0 < P := Real.rpow_pos_of_pos hs0 _
    have hslope0 : 0 ≤ deriv (intervalDomainLift (u t)) x := by
      rw [hslope]
      exact mul_nonneg (by positivity) (mul_nonneg hx.1 hP0.le)
    have hfl := hflux t ht x hx hslope0
    have hUm : intervalDomainLift (u t) x ^ p.m = A ^ p.m * P := by
      rw [heq, Real.mul_rpow hA.le (Real.rpow_nonneg hs0.le _),
        ← Real.rpow_mul hs0.le, hkm]
    have hsk : s ^ k ≤ P := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
    have hreact := reaction_le p (U := intervalDomainLift (u t) x) (M := A * P)
      (by rw [heq]; positivity)
      (by rw [heq]; exact mul_le_mul_of_nonneg_left hsk hA.le)
    have hsecond := barrier_second_deriv_le hA.le hk hs0 hxs
    rw [hUm] at hfl
    have hflχ := mul_le_mul_of_nonneg_left hfl hχ
    have hmain := mul_lt_mul_of_pos_right hAc hP0
    linarith

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.lt_vanishing_barrier
