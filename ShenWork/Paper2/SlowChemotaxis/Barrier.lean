/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.Contact
import ShenWork.Paper2.SlowChemotaxis.FirstContact

/-!
# Comparison with a barrier on `[0,d]`

A strict supersolution `Y` of the scalar `u` equation that lies above `u` at
small times and on the right side of `[0,d]` stays above `u`.  The strict
inequality is only needed at points where `Y` touches `u` from above.
-/

open ShenWork.IntervalDomain ShenWork.Paper2 Filter Topology Set
open ShenWork.Paper2.IntervalDomainMMinPersistence

noncomputable section

namespace ShenWork.SlowChemotaxis

/-- If `g` is nonnegative on `(0,t]` and `g t = 0`, then `g'(t) ≤ 0`. -/
theorem deriv_nonpos_of_nonneg_left {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivAt g g' t) (ht0 : 0 < t) (hzero : g t = 0)
    (hnonneg : ∀ s ∈ Ioc 0 t, 0 ≤ g s) : g' ≤ 0 := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio t) (by simp)).mp
    hg.hasDerivWithinAt
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
  rw [slope_def_field, hzero, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hnonneg s ⟨hs.1, hs.2.le⟩)
    (sub_nonpos.mpr hs.2.le)

/-- At each point of `[0,1]`, a classical solution is differentiable in time. -/
theorem lift_time_differentiableAt {p : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo 0 T) (hx : x ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun s => intervalDomainLift (u s) x) t := by
  have h := (hsol.regularity.2.1 ⟨x, hx⟩ t ht).1.1
  have he : (fun s => intervalDomainLift (u s) x) = fun s => u s ⟨x, hx⟩ := by
    funext s
    rw [intervalDomainLift, dif_pos hx]
  rw [he]
  exact h

/-- Comparison principle.  If `Y` is above `u` at small times and on the right side of
`[0,d]` (or `d = 1` and `Y_x = 0` there), `Y_x = 0` at `0`, and `Y` is a strict
supersolution wherever it touches `u` from above, then `u < Y`. -/
theorem lt_barrier {p : CM2Params} {T T₁ d : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} {Y Yt Y₁ Y₂ : ℝ → ℝ → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hT₁ : T₁ ≤ T) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hY : ContinuousOn (Function.uncurry Y) (Ioo 0 T₁ ×ˢ Icc 0 d))
    (hYt : ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc 0 d, HasDerivAt (fun s => Y s x) (Yt t x) t)
    (hY₁ : ∀ t ∈ Ioo 0 T₁, ∀ y, HasDerivAt (Y t) (Y₁ t y) y)
    (hY₂ : ∀ t ∈ Ioo 0 T₁, ∀ y, HasDerivAt (Y₁ t) (Y₂ t y) y)
    (hY₂c : ∀ t ∈ Ioo 0 T₁, Continuous (Y₂ t))
    (hleft : ∀ t ∈ Ioo 0 T₁, Y₁ t 0 = 0)
    (hright : (∀ t ∈ Ioo 0 T₁, intervalDomainLift (u t) d < Y t d) ∨
      (d = 1 ∧ ∀ t ∈ Ioo 0 T₁, Y₁ t 1 = 0))
    (hinit : ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T₁ →
      ∀ x ∈ Icc 0 d, intervalDomainLift (u t) x < Y t x)
    (hstrict : ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc 0 d,
      (∀ y ∈ Icc 0 d, intervalDomainLift (u t) y ≤ Y t y) →
      intervalDomainLift (u t) x = Y t x →
      deriv (intervalDomainLift (u t)) x = Y₁ t x →
      Y₂ t x - p.χ₀ * classicalChemDivMPhysicalRep p u v t x +
        intervalDomainLift (u t) x *
          (p.a - p.b * intervalDomainLift (u t) x ^ p.α) < Yt t x) :
    ∀ t ∈ Ioo 0 T₁, ∀ x ∈ Icc 0 d, intervalDomainLift (u t) x < Y t x := by
  intro t₁ ht₁ x₁ hx₁
  by_contra hcon
  have hsub : Ioo 0 T₁ ×ˢ Icc 0 d ⊆ Ioo 0 T ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (Ioo_subset_Ioo_right hT₁) (Icc_subset_Icc_right hd1)
  have hUcont : ContinuousOn
      (Function.uncurry fun t x => intervalDomainLift (u t) x)
      (Ioo 0 T₁ ×ˢ Icc 0 d) := hsol.regularity.2.2.2.2.2.2.1.mono hsub
  obtain ⟨δ, hδ, hinit⟩ := hinit
  obtain ⟨t, ht, x, hx, hzero, hnonneg⟩ :=
    exists_first_contact (F := fun t x => Y t x - intervalDomainLift (u t) x)
      (hY.sub hUcont) hδ
      (fun s hs hsδ hsT y hy => sub_pos.mpr (hinit s hs hsδ hsT y hy))
      ht₁ hx₁ (sub_nonpos.mpr (not_lt.mp hcon))
  have htT₁ : t ∈ Ioo 0 T₁ := ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have htT : t ∈ Ioo 0 T := ⟨ht.1, htT₁.2.trans_le hT₁⟩
  have hle : ∀ y ∈ Icc 0 d, intervalDomainLift (u t) y ≤ Y t y :=
    fun y hy => sub_nonneg.mp (hnonneg t (right_mem_Ioc.mpr ht.1) y hy)
  have heq : intervalDomainLift (u t) x = Y t x := (sub_eq_zero.mp hzero).symm
  have hend : x = d → d = 1 ∧ Y₁ t 1 = 0 := by
    intro hxd
    rcases hright with h | h
    · rw [hxd] at heq
      exact absurd heq (h t htT₁).ne
    · exact ⟨h.1, h.2 t htT₁⟩
  obtain ⟨hslope, htime⟩ := deriv_le_of_contact_above hsol ht.1 htT.2 hd0 hd1
    (hY₁ t htT₁) (hY₂ t htT₁) (hY₂c t htT₁) (hleft t htT₁) hend hx hle heq
  have hg : HasDerivAt (fun s => Y s x - intervalDomainLift (u s) x)
      (Yt t x - deriv (fun s => intervalDomainLift (u s) x) t) t :=
    (hYt t htT₁ x hx).sub
      (lift_time_differentiableAt hsol htT ⟨hx.1, hx.2.trans hd1⟩).hasDerivAt
  have hsign := deriv_nonpos_of_nonneg_left hg ht.1 hzero
    (fun s hs => hnonneg s hs x hx)
  have := hstrict t htT₁ x hx hle heq hslope
  linarith

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.lt_barrier
