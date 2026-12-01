/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.IntervalDomainMMass
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A short-time lower bound for the mass
-/

open ShenWork.IntervalDomain ShenWork.Paper2 Filter Topology Set
open ShenWork.Paper2.IntervalDomainM

noncomputable section

namespace ShenWork.SlowChemotaxis

/-- If `u ≤ 3` on `(0,T₁)`, the initial mass is at least `g₀`, and
`b 3^(1+α) T₁ ≤ g₀ / 4`, then the mass stays at least `g₀ / 2` on `(0,T₁)`. -/
theorem half_mass_le {p : CM2Params} {T T₁ g₀ : ℝ}
    {u₀ : intervalDomainPoint → ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) (hT₁ : T₁ ≤ T)
    (h3 : ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) x ≤ 3)
    (hg₀ : 0 < g₀) (hmass : g₀ ≤ intervalDomain.integral u₀)
    (hrate : p.b * 3 ^ (1 + p.α) * T₁ ≤ g₀ / 4) :
    ∀ t ∈ Ioo 0 T₁, g₀ / 2 ≤ intervalDomain.integral (u t) := by
  intro t ht
  set K : ℝ := p.b * 3 ^ (1 + p.α) with hK
  have hK0 : 0 ≤ K := mul_nonneg p.hb (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨δ, hδ, hclose⟩ := mass_tendsto_initial hu₀ hsol htrace (g₀ / 4) (by linarith)
  obtain ⟨s, hs0, hsmin⟩ := exists_between (lt_min hδ ht.1)
  have hsδ : s < δ := hsmin.trans_le (min_le_left _ _)
  have hst : s < t := hsmin.trans_le (min_le_right _ _)
  have hmem : ∀ r ∈ Icc s t, r ∈ Ioo 0 T₁ :=
    fun r hr => ⟨hs0.trans_le hr.1, hr.2.trans_lt ht.2⟩
  have hder : ∀ r ∈ Icc s t, HasDerivAt (fun τ => intervalDomain.integral (u τ))
      (p.a * intervalDomain.integral (u r) -
        p.b * intervalDomain.integral (fun x => (u r x) ^ (1 + p.α))) r :=
    fun r hr => mass_logistic_hasDerivAt hsol (hmem r hr).1
      ((hmem r hr).2.trans_le hT₁)
  have hlow : ∀ r ∈ interior (Icc s t),
      -K ≤ deriv (fun τ => intervalDomain.integral (u τ)) r := by
    intro r hr
    have hr' := interior_subset hr
    have hrT := hmem r hr'
    rw [(hder r hr').deriv]
    have hpos : 0 < intervalDomain.integral (u r) :=
      mass_pos hsol ⟨hrT.1, hrT.2.trans_le hT₁⟩
    have hpow : intervalDomain.integral (fun x => (u r x) ^ (1 + p.α)) ≤
        3 ^ (1 + p.α) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := (3 : ℝ) ^ (1 + p.α))
        (f := intervalDomainLift fun x => (u r x) ^ (1 + p.α)) (by
          intro y hy
          rw [uIoc_of_le zero_le_one] at hy
          have hyI : y ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hy
          have hu0 := (solution_lift_pos_Icc hsol ⟨hrT.1, hrT.2.trans_le hT₁⟩ y hyI).le
          have hu3 := h3 r hrT y hyI
          simp only [intervalDomainLift, dif_pos hyI] at hu0 hu3 ⊢
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0 _)]
          exact Real.rpow_le_rpow hu0 hu3 (by linarith [p.hα]))
      rw [sub_zero, abs_one, mul_one] at hnorm
      exact (Real.le_norm_self _).trans hnorm
    have h1 := mul_nonneg p.ha hpos.le
    have h2 := mul_le_mul_of_nonneg_left hpow p.hb
    linarith
  have hmvt := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv
    (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hder r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    hlow s (left_mem_Icc.mpr hst.le) t (right_mem_Icc.mpr hst.le) hst.le
  have hs := (abs_lt.mp (hclose s hs0 hsδ (hst.trans (ht.2.trans_le hT₁)))).1
  have htime : K * (t - s) ≤ g₀ / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - s ≤ T₁) hK0).trans hrate
  simp only at hmvt
  linarith

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.half_mass_le
