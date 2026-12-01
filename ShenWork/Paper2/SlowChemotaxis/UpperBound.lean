/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.Barrier
import ShenWork.Paper2.SlowChemotaxis.FluxBounds
import ShenWork.Paper2.SlowChemotaxis.SignalBounds

/-!
# A short-time upper bound

A solution that starts below `2` stays below `3` for a time that depends only
on the parameters.
-/

open ShenWork.IntervalDomain ShenWork.Paper2 Filter Topology Set
open ShenWork.Paper2.IntervalDomainMMinPersistence

noncomputable section

namespace ShenWork.SlowChemotaxis

/-- The closed-interval form of the chemotaxis term is `fluxDivergence`. -/
theorem physicalRep_eq_fluxDivergence (p : CM2Params)
    (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) :
    classicalChemDivMPhysicalRep p u v t x =
      fluxDivergence p.m p.β p.μ p.ν p.γ
        (intervalDomainLift (u t) x) (deriv (intervalDomainLift (u t)) x)
        (intervalDomainLift (v t) x) (deriv (intervalDomainLift (v t)) x) := rfl

/-- If `0 ≤ U ≤ M`, then `U (a - b U^α) ≤ a M`. -/
theorem reaction_le (p : CM2Params) {U M : ℝ} (hU : 0 ≤ U) (hUM : U ≤ M) :
    U * (p.a - p.b * U ^ p.α) ≤ p.a * M := by
  have h1 : 0 ≤ U * (p.b * U ^ p.α) :=
    mul_nonneg hU (mul_nonneg p.hb (Real.rpow_nonneg hU _))
  have h2 : p.a * U ≤ p.a * M := mul_le_mul_of_nonneg_left hUM p.ha
  calc U * (p.a - p.b * U ^ p.α) = p.a * U - U * (p.b * U ^ p.α) := by ring
    _ ≤ p.a * M := by linarith

/-- The bound for `|v_x|` when `u ≤ 3`. -/
def signalSlope (p : CM2Params) : ℝ := p.ν * 3 ^ p.γ

/-- The slope bound is nonnegative. -/
theorem signalSlope_nonneg (p : CM2Params) : 0 ≤ signalSlope p :=
  mul_nonneg p.hν.le (Real.rpow_nonneg (by norm_num) _)

/-- A bound for the terms of the `u` equation other than `u_xx` when `u ≤ 3`
and `u^(m-1) u_x ≤ D`. -/
def lowerOrderBound (p : CM2Params) (D : ℝ) : ℝ :=
  p.χ₀ * (p.m * D * signalSlope p + 3 ^ p.m * signalSlope p +
    p.β * 3 ^ p.m * signalSlope p ^ 2) + p.a * 3

/-- If `u ≤ 3`, `u_x ≥ 0` and `u^(m-1) u_x ≤ D`, the terms of the `u` equation other than
`u_xx` are at most `lowerOrderBound p D`. -/
theorem lowerOrder_le {p : CM2Params} {T t x D : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo 0 T) (hx : x ∈ Icc (0 : ℝ) 1)
    (h3 : ∀ y ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≤ 3)
    (hslope : 0 ≤ deriv (intervalDomainLift (u t)) x)
    (hD : intervalDomainLift (u t) x ^ (p.m - 1) *
      deriv (intervalDomainLift (u t)) x ≤ D) :
    -(p.χ₀ * classicalChemDivMPhysicalRep p u v t x) +
      intervalDomainLift (u t) x *
        (p.a - p.b * intervalDomainLift (u t) x ^ p.α) ≤ lowerOrderBound p D := by
  have hU := ShenWork.Paper2.IntervalDomainM.lift_u_pos_Icc hsol ht.1 ht.2 x hx
  have hV := ShenWork.Paper2.IntervalDomainM.lift_v_nonneg_Icc hsol ht.1 ht.2 x hx
  have hVx : |deriv (intervalDomainLift (v t)) x| ≤ signalSlope p :=
    (abs_deriv_signal_le hsol ht.1 ht.2 h3 x hx).trans
      (mul_le_of_le_one_right (signalSlope_nonneg p) hx.2)
  have hflux := neg_fluxDivergence_le p.hm p.hβ p.hμ.le p.hν.le p.hγ.le
    hU (h3 x hx) hV hVx hslope hD
  have hmul := mul_le_mul_of_nonneg_left hflux hχ
  have hreact := reaction_le p hU.le (h3 x hx)
  rw [physicalRep_eq_fluxDivergence]
  unfold lowerOrderBound
  have hS : p.ν * (3 : ℝ) ^ p.γ = signalSlope p := rfl
  rw [hS] at hmul
  linarith

/-- The bound for the lower-order terms is nonnegative. -/
theorem lowerOrderBound_nonneg {p : CM2Params} {D : ℝ} (hχ : 0 ≤ p.χ₀)
    (hD : 0 ≤ D) : 0 ≤ lowerOrderBound p D := by
  have h3 : (0 : ℝ) ≤ 3 ^ p.m := Real.rpow_nonneg (by norm_num) _
  have hS := signalSlope_nonneg p
  have := p.hm
  have := p.hβ
  have := p.ha
  unfold lowerOrderBound
  positivity

/-- A solution that starts below `2` stays below `3` on `(0,T₁)` if
`(lowerOrderBound p 0 + 1) T₁ ≤ 1`. -/
theorem lt_three {p : CM2Params} {T T₁ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} (hχ : 0 ≤ p.χ₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) (hT₁ : T₁ ≤ T)
    (hinit : ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T₁ →
      ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x < 2)
    (hrate : (lowerOrderBound p 0 + 1) * T₁ ≤ 1) :
    ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x < 3 := by
  set K : ℝ := lowerOrderBound p 0 + 1 with hK
  have hK0 : 0 < K := by
    have := lowerOrderBound_nonneg (p := p) hχ le_rfl
    linarith
  have hKt : ∀ t ∈ Ioo 0 T₁, 2 + K * t ≤ 3 := by
    intro t ht
    have := mul_le_mul_of_nonneg_left ht.2.le hK0.le
    linarith
  have hcmp := lt_barrier (d := 1) (Y := fun t _ => 2 + K * t) (Yt := fun _ _ => K)
    (Y₁ := fun _ _ => 0) (Y₂ := fun _ _ => 0) hsol hT₁ one_pos le_rfl
    (by fun_prop)
    (fun t _ _ _ => by
      simpa using ((hasDerivAt_id t).const_mul K).const_add 2)
    (fun t _ y => hasDerivAt_const y _) (fun _ _ y => hasDerivAt_const y _)
    (fun _ _ => continuous_const) (fun _ _ => rfl) (Or.inr ⟨rfl, fun _ _ => rfl⟩)
    (by
      obtain ⟨δ, hδ, h⟩ := hinit
      refine ⟨δ, hδ, fun t ht0 htδ htT x hx => ?_⟩
      have := mul_pos hK0 ht0
      linarith [h t ht0 htδ htT x hx])
    (by
      intro t ht x hx hle _ hslope
      have h := lowerOrder_le (D := 0) hχ hsol ⟨ht.1, ht.2.trans_le hT₁⟩ hx
        (fun y hy => (hle y hy).trans (hKt t ht)) hslope.ge (by rw [hslope, mul_zero])
      linarith)
  intro t ht x hx
  exact (hcmp t ht x hx).trans_le (hKt t ht)

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.lt_three
