/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.IntervalDomainMMinPointSolution
import ShenWork.Paper2.IntervalDomainMFlux
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pointwise bounds for the signal

If `0 < u(t, ·) ≤ M`, then `0 ≤ v ≤ ν M^γ / μ` and `|v_x| ≤ ν M^γ x`.  Near `0`,
if `v` is bounded below and `u` is small, then `v_x ≥ 0`.
-/

open ShenWork.IntervalDomain ShenWork.Paper2 Filter Topology Set
open ShenWork.MinPersistenceAtoms

noncomputable section

namespace ShenWork.SlowChemotaxis

section

variable {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}

/-- On `(0,1)`, `v_xx = μ v - ν u^γ`. -/
theorem deriv_deriv_signal (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (intervalDomainLift (v t))) y =
      p.μ * intervalDomainLift (v t) y - p.ν * intervalDomainLift (u t) y ^ p.γ := by
  have hpv := hsol.pde_v ht0 htT
    (show (⟨y, Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) ∈
      intervalDomainM.inside from hy)
  have hlap : intervalDomainM.laplacian (v t) ⟨y, Ioo_subset_Icc_self hy⟩ =
      deriv (deriv (intervalDomainLift (v t))) y := rfl
  have hu : intervalDomainLift (u t) y = u t ⟨y, Ioo_subset_Icc_self hy⟩ := by
    rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hy)]
  have hv : intervalDomainLift (v t) y = v t ⟨y, Ioo_subset_Icc_self hy⟩ := by
    rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hy)]
  rw [hlap] at hpv
  rw [hu, hv]
  linarith

/-- `v_x` is continuous on `[0,1]`. -/
theorem deriv_signal_continuousOn
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Icc 0 1) :=
  (ShenWork.Paper2.IntervalDomainM.deriv_lift_contDiffOn_one_Icc
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).2.1
    (ShenWork.Paper2.IntervalDomainM.derivWithin_left_zero hsol ht0 htT v (Or.inr rfl))
    (ShenWork.Paper2.IntervalDomainM.derivWithin_right_zero
      hsol ht0 htT v (Or.inr rfl))).continuousOn

/-- `v_x` is differentiable in space on `(0,1)`. -/
theorem deriv_signal_differentiableAt
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y :=
  (contDiffOn_two_hasDerivAt_pair isOpen_Ioo
    (hsol.regularity.1 t ⟨ht0, htT⟩).2 hy).2.differentiableAt

/-- If `u ≤ M`, then `v ≤ ν M^γ / μ`. -/
theorem signal_le (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) {M : ℝ}
    (hM : ∀ y ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1, intervalDomainLift (v t) x ≤ p.ν * M ^ p.γ / p.μ := by
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hreg := hsol.regularity
  refine elliptic_sup_bound (w := intervalDomainLift (v t))
    (Src := fun y => p.ν * intervalDomainLift (u t) y ^ p.γ) p.hμ
    (hreg.2.2.2.2.1 t ht).2.1.continuousOn
    (fun y hy => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo
      (hreg.1 t ht).2 hy).1.differentiableAt)
    (fun y hy => deriv_signal_differentiableAt hsol ht0 htT hy)
    (fun y hy => deriv_deriv_signal hsol ht0 htT hy) ?_
    (hreg.2.2.2.1 t ht).2.1 (hreg.2.2.2.1 t ht).2.2
  intro y hy
  have hu := (ShenWork.Paper2.IntervalDomainM.lift_u_pos_Icc hsol ht0 htT y
    (Ioo_subset_Icc_self hy)).le
  rw [abs_of_nonneg (mul_nonneg p.hν.le (Real.rpow_nonneg hu _))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hu (hM y (Ioo_subset_Icc_self hy)) p.hγ.le) p.hν.le

/-- If `u ≤ M`, then `|v_x| ≤ ν M^γ x`. -/
theorem abs_deriv_signal_le (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) {M : ℝ}
    (hM : ∀ y ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      |deriv (intervalDomainLift (v t)) x| ≤ p.ν * M ^ p.γ * x := by
  intro x hx
  have hcont := deriv_signal_continuousOn hsol ht0 htT
  have hdiff : DifferentiableOn ℝ (deriv (intervalDomainLift (v t)))
      (interior (Icc 0 1)) := by
    rw [interior_Icc]
    exact fun y hy =>
      (deriv_signal_differentiableAt hsol ht0 htT hy).differentiableWithinAt
  have hzero : deriv (intervalDomainLift (v t)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).2.2.1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hsecond : ∀ y ∈ interior (Icc (0 : ℝ) 1),
      -(p.ν * M ^ p.γ) ≤ deriv (deriv (intervalDomainLift (v t))) y ∧
        deriv (deriv (intervalDomainLift (v t))) y ≤ p.ν * M ^ p.γ := by
    intro y hy
    rw [interior_Icc] at hy
    have hyI := Ioo_subset_Icc_self hy
    have hu := (ShenWork.Paper2.IntervalDomainM.lift_u_pos_Icc hsol ht0 htT y hyI).le
    have hv := ShenWork.Paper2.IntervalDomainM.lift_v_nonneg_Icc hsol ht0 htT y hyI
    have hsrc : p.ν * intervalDomainLift (u t) y ^ p.γ ≤ p.ν * M ^ p.γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu (hM y hyI) p.hγ.le) p.hν.le
    have hsrc0 : 0 ≤ p.ν * intervalDomainLift (u t) y ^ p.γ :=
      mul_nonneg p.hν.le (Real.rpow_nonneg hu _)
    have hvle : p.μ * intervalDomainLift (v t) y ≤ p.ν * M ^ p.γ := by
      rw [mul_comm]
      exact (le_div_iff₀ p.hμ).mp (signal_le hsol ht0 htT hM y hyI)
    have hv0 : 0 ≤ p.μ * intervalDomainLift (v t) y := mul_nonneg p.hμ.le hv
    rw [deriv_deriv_signal hsol ht0 htT hy]
    constructor <;> linarith
  have hlow := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun y hy => (hsecond y hy).1) 0 h0 x hx hx.1
  have hup := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le hcont hdiff
    (fun y hy => (hsecond y hy).2) 0 h0 x hx hx.1
  rw [hzero, sub_zero, sub_zero] at hlow hup
  rw [abs_le]
  exact ⟨by linarith, hup⟩

/-- If `ν u^γ ≤ μ v` on `[0,d]`, then `v_x ≥ 0` on `[0,d]`. -/
theorem deriv_signal_nonneg_near_zero
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) {d : ℝ} (hd : d ≤ 1)
    (hsource : ∀ y ∈ Icc (0 : ℝ) d,
      p.ν * intervalDomainLift (u t) y ^ p.γ ≤ p.μ * intervalDomainLift (v t) y) :
    ∀ x ∈ Icc (0 : ℝ) d, 0 ≤ deriv (intervalDomainLift (v t)) x := by
  intro x hx
  have hsub : Icc (0 : ℝ) d ⊆ Icc 0 1 := Icc_subset_Icc_right hd
  have hzero : deriv (intervalDomainLift (v t)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).2.2.1
  have h := (convex_Icc (0 : ℝ) d).mul_sub_le_image_sub_of_le_deriv (C := 0)
    ((deriv_signal_continuousOn hsol ht0 htT).mono hsub)
    (by
      rw [interior_Icc]
      exact fun y hy => (deriv_signal_differentiableAt hsol ht0 htT
        ⟨hy.1, hy.2.trans_le hd⟩).differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro y hy
      rw [deriv_deriv_signal hsol ht0 htT ⟨hy.1, hy.2.trans_le hd⟩]
      exact sub_nonneg.mpr (hsource y (Ioo_subset_Icc_self hy)))
    0 (left_mem_Icc.mpr (hx.1.trans hx.2)) x hx hx.1
  rw [hzero] at h
  linarith

end

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.abs_deriv_signal_le
#print axioms ShenWork.SlowChemotaxis.deriv_signal_nonneg_near_zero
