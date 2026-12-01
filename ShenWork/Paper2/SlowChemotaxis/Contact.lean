/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.IntervalDomainMChemDivBoundaryLimit
import ShenWork.Paper2.IntervalLemma31Closure

/-!
# Differential inequality at a contact point

Let `(u, v)` be a classical solution of the general-`m` system on `[0,1]` and
let `Y` be a `C²` function that touches `u(t, ·)` from above on `[0,d]` at `x`.
Then `u_x = Y'` at `x`, and `u_t` is at most the right side of the equation
with `u_xx` replaced by `Y''`.  The contact point may be an endpoint of `[0,1]`
if `Y'` vanishes there.
-/

open ShenWork.IntervalDomain ShenWork.Paper2 Filter Topology Set
open ShenWork.MaxPrincipleAtoms ShenWork.MinPersistenceAtoms
open ShenWork.Paper2.IntervalDomainMMinPersistence
open ShenWork.Paper2.Lemma31Closure

noncomputable section

namespace ShenWork.SlowChemotaxis

/-- On `(0,1)` the extension by zero agrees with the function itself. -/
theorem lift_eq_of_mem_Ioo (f : intervalDomainPoint → ℝ) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hy)]

/-- The second space derivative that the equation prescribes. -/
def prescribedSecondDeriv (p : CM2Params)
    (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun r => intervalDomainLift (u r) x) t -
    intervalDomainLift (u t) x * (p.a - p.b * intervalDomainLift (u t) x ^ p.α) +
    p.χ₀ * classicalChemDivMPhysicalRep p u v t x

/-- On `(0,1)`, `u_xx` equals the value prescribed by the `u` equation. -/
theorem deriv_deriv_lift_eq {p : CM2Params} {T t y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (intervalDomainLift (u t))) y = prescribedSecondDeriv p u v t y := by
  have hpu := hsol.pde_u ht0 htT
    (show (⟨y, Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) ∈
      intervalDomainM.inside from hy)
  have e_td : intervalDomainM.timeDeriv u t ⟨y, Ioo_subset_Icc_self hy⟩ =
      deriv (fun r => intervalDomainLift (u r) y) t := by
    change deriv (fun r => u r ⟨y, Ioo_subset_Icc_self hy⟩) t = _
    congr 1
    funext r
    rw [lift_eq_of_mem_Ioo (u r) hy]
  have e_lap : intervalDomainM.laplacian (u t) ⟨y, Ioo_subset_Icc_self hy⟩ =
      deriv (deriv (intervalDomainLift (u t))) y := rfl
  have e_cd : intervalDomainM.chemotaxisDiv p (u t) (v t)
      ⟨y, Ioo_subset_Icc_self hy⟩ = classicalChemDivMPhysicalRep p u v t y :=
    intervalDomainMChemotaxisDiv_eq_physicalRep_interior hsol ht0 htT hy
  rw [e_td, e_lap, e_cd, ← lift_eq_of_mem_Ioo (u t) hy] at hpu
  unfold prescribedSecondDeriv
  linarith

/-- The prescribed second derivative is continuous on `[0,1]`, endpoints included. -/
theorem prescribedSecondDeriv_continuousOn {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (prescribedSecondDeriv p u v t) (Icc 0 1) := by
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨_, _, _, _, hClosed, hJDt, _⟩ := hsol.regularity
  have hU : ContinuousOn (intervalDomainLift (u t)) (Icc 0 1) :=
    (hClosed t ht).1.1.continuousOn
  have hG : ContinuousOn (fun x => deriv (fun r => intervalDomainLift (u r) x) t)
      (Icc 0 1) :=
    hJDt.1.comp (by fun_prop : Continuous fun x : ℝ => (t, x)).continuousOn
      (fun x hx => ⟨ht, hx⟩)
  have hR : ContinuousOn (fun x => intervalDomainLift (u t) x *
      (p.a - p.b * intervalDomainLift (u t) x ^ p.α)) (Icc 0 1) :=
    hU.mul (continuousOn_const.sub (continuousOn_const.mul
      (hU.rpow_const fun _ _ => Or.inr p.hα.le)))
  exact (hG.sub hR).add (continuousOn_const.mul
    (classicalChemDivMPhysicalRep_continuousOn_Icc hsol ht0 htT))

/-- Contact inequality.  If a `C²` function `Y` touches `u(t, ·)` from above on `[0,d]` at `x`,
then `u_x = Y'` at `x` and `u_t ≤ Y'' - χ₀ (u^m v_x / (1+v)^β)_x + u (a - b u^α)`.  The
contact point may be `0` or `1` if `Y'` vanishes there. -/
theorem deriv_le_of_contact_above {p : CM2Params} {T t d x : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} {Y Y₁ Y₂ : ℝ → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hY : ∀ y, HasDerivAt Y (Y₁ y) y) (hY₁ : ∀ y, HasDerivAt Y₁ (Y₂ y) y)
    (hY₂ : Continuous Y₂) (hleft : Y₁ 0 = 0) (hright : x = d → d = 1 ∧ Y₁ 1 = 0)
    (hx : x ∈ Icc 0 d)
    (hle : ∀ y ∈ Icc 0 d, intervalDomainLift (u t) y ≤ Y y)
    (heq : intervalDomainLift (u t) x = Y x) :
    deriv (intervalDomainLift (u t)) x = Y₁ x ∧
      deriv (fun r => intervalDomainLift (u r) x) t ≤
        Y₂ x - p.χ₀ * classicalChemDivMPhysicalRep p u v t x +
          intervalDomainLift (u t) x *
            (p.a - p.b * intervalDomainLift (u t) x ^ p.α) := by
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨hC2, _, _, hNeu, hClosed, _, _⟩ := hsol.regularity
  set U : ℝ → ℝ := intervalDomainLift (u t) with hU
  set H : ℝ → ℝ := prescribedSecondDeriv p u v t with hH
  set W : ℝ → ℝ := fun y => U y - Y y with hW
  have hHcont : ContinuousOn H (Icc 0 1) :=
    prescribedSecondDeriv_continuousOn hsol ht0 htT
  have hUcont : ContinuousOn U (Icc 0 1) := (hClosed t ht).1.1.continuousOn
  have hYcont : Continuous Y :=
    continuous_iff_continuousAt.mpr fun y => (hY y).continuousAt
  have hY₁cont : Continuous Y₁ :=
    continuous_iff_continuousAt.mpr fun y => (hY₁ y).continuousAt
  have hWcont : ContinuousOn W (Icc 0 1) := hUcont.sub hYcont.continuousOn
  have hWx : W x = 0 := sub_eq_zero.mpr heq
  have hWle : ∀ y ∈ Icc 0 d, W y ≤ W x := fun y hy => by
    rw [hWx]; exact sub_nonpos.mpr (hle y hy)
  have hpair : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt U (deriv U y) y ∧ HasDerivAt (deriv U) (deriv (deriv U) y) y :=
    fun y hy => contDiffOn_two_hasDerivAt_pair isOpen_Ioo (hC2 t ht).1 hy
  have hW1 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt W (deriv U y - Y₁ y) y :=
    fun y hy => (hpair y hy).1.sub (hY y)
  have hW2 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv W) (H y - Y₂ y) y := by
    intro y hy
    have h := (hpair y hy).2.sub (hY₁ y)
    rw [deriv_deriv_lift_eq hsol ht0 htT hy] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (hW1 z hz).deriv
  have hd1W : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt W (deriv W y) y :=
    fun y hy => (hW1 y hy).differentiableAt.hasDerivAt
  have hd2W : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (deriv W) (deriv (deriv W) y) y :=
    fun y hy => (hW2 y hy).differentiableAt.hasDerivAt
  have key : deriv U x = Y₁ x ∧ H x - Y₂ x ≤ 0 := by
    have h01 : (0 : ℝ) < 1 := one_pos
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · -- the left endpoint
      subst h0
      have hfil : 𝓝[Ioo (0 : ℝ) 1] 0 = 𝓝[>] 0 := nhdsWithin_Ioo_eq_nhdsGT h01
      refine ⟨(hClosed t ht).1.2.1.trans hleft.symm, ?_⟩
      refine boundary_max_deriv2_rlimit_nonpos (w := W) hd0 ?_
        (fun y hy => hWle y (Ioo_subset_Icc_self hy))
        (fun y hy => hd1W y ⟨hy.1, hy.2.trans_le hd1⟩)
        (fun y hy => hd2W y ⟨hy.1, hy.2.trans_le hd1⟩) ?_ ?_
      · refine (hWcont 0 (left_mem_Icc.mpr h01.le)).mono_of_mem_nhdsWithin ?_
        exact Icc_mem_nhdsGE h01
      · have h := (hNeu t ht).1.1.sub
          (hY₁cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
        rw [hleft, sub_zero] at h
        refine h.congr' ?_
        rw [← hfil]
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hW1 y hy).deriv.symm
      · have h := ((hHcont 0 (left_mem_Icc.mpr h01.le)).sub
          hY₂.continuousWithinAt).tendsto.mono_left
            (nhdsWithin_mono (0 : ℝ) Ioo_subset_Icc_self)
        rw [← hfil]
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hW2 y hy).deriv.symm
    · rcases eq_or_lt_of_le hx.2 with hxd | hxd
      · -- the right endpoint
        obtain ⟨hd, hY₁1⟩ := hright hxd
        obtain rfl : x = 1 := hxd.trans hd
        have hfil : 𝓝[Ioo (0 : ℝ) 1] 1 = 𝓝[<] 1 := nhdsWithin_Ioo_eq_nhdsLT h01
        refine ⟨(hClosed t ht).1.2.2.trans hY₁1.symm, ?_⟩
        have hsub : Ioo (1 - 1 : ℝ) 1 ⊆ Ioo 0 1 := by simp
        refine boundary_max_deriv2_llimit_nonpos (w := W) h01 ?_
          (fun y hy => hWle y (hd ▸ Ioo_subset_Icc_self (hsub hy)))
          (fun y hy => hd1W y (hsub hy)) (fun y hy => hd2W y (hsub hy)) ?_ ?_
        · refine (hWcont 1 (right_mem_Icc.mpr h01.le)).mono_of_mem_nhdsWithin ?_
          exact Icc_mem_nhdsLE h01
        · have h := (hNeu t ht).1.2.sub
            (hY₁cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
          rw [hY₁1, sub_zero] at h
          refine h.congr' ?_
          rw [← hfil]
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (hW1 y hy).deriv.symm
        · have h := ((hHcont 1 (right_mem_Icc.mpr h01.le)).sub
            hY₂.continuousWithinAt).tendsto.mono_left
              (nhdsWithin_mono (1 : ℝ) Ioo_subset_Icc_self)
          rw [← hfil]
          refine h.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (hW2 y hy).deriv.symm
      · -- an interior point
        have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨h0, hxd.trans_le hd1⟩
        have hmax : IsLocalMax W x := by
          filter_upwards [Ioo_mem_nhds h0 hxd] with y hy
          exact hWle y (Ioo_subset_Icc_self hy)
        refine ⟨sub_eq_zero.mp ((hW1 x hx1).deriv.symm.trans hmax.deriv_eq_zero), ?_⟩
        refine deriv2_nonpos_of_isLocalMax hmax ?_ (hW2 x hx1)
        filter_upwards [isOpen_Ioo.mem_nhds hx1] with y hy
        exact (hW1 y hy).differentiableAt
  refine ⟨key.1, ?_⟩
  have h := key.2
  rw [hH, prescribedSecondDeriv, ← hU] at h
  linarith

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.deriv_le_of_contact_above
