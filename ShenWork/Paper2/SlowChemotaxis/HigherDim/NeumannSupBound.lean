/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.DomainGeometry

/-!
# A supremum bound for the Neumann problem

If `w` satisfies the Neumann condition and `|μ w - Δw| ≤ F`, then `|w| ≤ F / μ`.  The proof
applies the maximum principle to `w - δ φ`, whose maximum is interior.
-/

open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators

namespace ShenWork.HigherDim

/-- The trace of a Hessian is bounded above by the dimension times its operator norm bound. -/
lemma laplacian_le_hessian_bound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {H : ℝ} (hH : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H) :
    Δ f x ≤ (n : ℝ) * H := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hΔ : Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp [iteratedFDeriv_two_apply]
  have hi : ∀ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) ≤ H := by
    intro i
    have hb := (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ (b i) (b i)
    rw [b.norm_eq_one i, mul_one, mul_one, Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans (hb.trans hH)
  rw [hΔ]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_euclideanSpace_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i)

/-- A minimum of the outward barrier minus a Neumann function is an interior point. -/
lemma penalized_min_mem_domain {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbc : NeumannBC Ω φ w)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω)
    (hmin : ∀ z ∈ closure Ω, δ * φ x - w x ≤ δ * φ z - w z) :
    x ∈ Ω := by
  by_contra hin
  have hU : HasFDerivWithinAt w (fderivWithin ℝ w (closure Ω) x) (closure Ω) x :=
    ((hw x hx).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hφ : HasFDerivAt φ (fderiv ℝ φ x) x :=
    ((hΩ.smooth.differentiable (by simp)) x).hasFDerivAt
  have hG : HasFDerivWithinAt (fun z => δ * φ z - w z)
      (δ • fderiv ℝ φ x - fderivWithin ℝ w (closure Ω) x) (closure Ω) x :=
    (hφ.hasFDerivWithinAt.const_mul δ).fun_sub hU
  have hb := boundary_deriv_nonpos hΩ hx hin hG hmin
  have hfr : x ∈ frontier Ω := by
    rw [hΩ.isOpen.frontier_eq]
    exact ⟨hx, hin⟩
  have hpos : 0 < δ * ‖gradient φ x‖ ^ 2 :=
    mul_pos hδ (pow_pos (norm_pos_iff.2
      (hΩ.gradient_ne_zero x (phi_eq_zero hΩ hx hin))) 2)
  have hnonpos : δ * ‖gradient φ x‖ ^ 2 ≤ 0 := by
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        fderiv_gradient_self,
      hbc x hfr, sub_zero] using hb
  linarith

/-- The barrier maximum gives a one-sided resolvent bound with an arbitrarily small error. -/
lemma neumann_upper_mul_eps {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {μ F H P : ℝ} (hμ : 0 < μ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbc : NeumannBC Ω φ w)
    (hF : ∀ z ∈ Ω, μ * w z - Δ w z ≤ F)
    (hH : ∀ z ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ H)
    (hP : ∀ z ∈ closure Ω, |φ z| ≤ P)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω) :
    μ * w x ≤ F + δ * ((n : ℝ) * H + μ * P) := by
  have hcompact : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hcont : ContinuousOn (fun z => δ * φ z - w z) (closure Ω) :=
    (((contDiff_infty.1 hΩ.smooth 2).contDiffOn.const_smul δ).sub hw).continuousOn
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn ⟨x, hx⟩ hcont
  have hpΩ : p ∈ Ω := penalized_min_mem_domain hΩ hw hbc hδ hp
    (fun z hz => hmin hz)
  have hnhds : closure Ω ∈ 𝓝 p :=
    mem_of_superset (hΩ.isOpen.mem_nhds hpΩ) subset_closure
  have hwp : ContDiffAt ℝ 2 w p := (hw p hp).contDiffAt hnhds
  have hφp : ContDiffAt ℝ 2 φ p := contDiffAt_two_of_smooth hΩ.smooth p
  have hδφp : ContDiffAt ℝ 2 (δ • φ) p := hφp.const_smul δ
  have hlocal : IsLocalMin (fun z => δ * φ z - w z) p := by
    filter_upwards [hnhds] with z hz using hmin hz
  have hLap : 0 ≤ Δ ((δ • φ) - w) p :=
    laplacian_nonneg_of_isLocalMin (hδφp.sub hwp) hlocal
  rw [hδφp.laplacian_sub hwp, laplacian_smul δ hφp] at hLap
  change 0 ≤ δ * Δ φ p - Δ w p at hLap
  have hφLap : Δ φ p ≤ (n : ℝ) * H := laplacian_le_hessian_bound (hH p hp)
  have hδLap := mul_le_mul_of_nonneg_left hφLap hδ.le
  have hpF : μ * w p ≤ F + δ * ((n : ℝ) * H) := by
    linarith [hF p hpΩ]
  have hvalue : w x ≤ w p + δ * P := by
    have hminx : δ * φ p - w p ≤ δ * φ x - w x := hmin hx
    have hpφ := (abs_le.1 (hP p hp)).1
    have hxφ := phi_nonpos hΩ hx
    have hmul₁ := mul_le_mul_of_nonneg_left hpφ hδ.le
    have hmul₂ : δ * φ x ≤ 0 := by
      simpa only [mul_zero] using
        (mul_le_mul_of_nonneg_left hxφ hδ.le)
    nlinarith
  have hvalue' := mul_le_mul_of_nonneg_left hvalue hμ.le
  nlinarith

/-- The one-sided Neumann resolvent bound, requiring no sign hypothesis on the forcing bound. -/
lemma neumann_upper_mul {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {μ F : ℝ} (hμ : 0 < μ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbc : NeumannBC Ω φ w)
    (hF : ∀ z ∈ Ω, μ * w z - Δ w z ≤ F) :
    ∀ x ∈ closure Ω, μ * w x ≤ F := by
  obtain ⟨κ, G, H, P, hκ, hG, hH0, hP0, hκbd, hGbd, hH, hP, hquad⟩ :=
    exists_geometry_constants hΩ
  intro x hx
  let K : ℝ := (n : ℝ) * H + μ * P
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  by_contra hnot
  have hgap : 0 < μ * w x - F := by linarith
  have hden : 0 < K + 1 := by linarith
  let δ : ℝ := (μ * w x - F) / (K + 1)
  have hδ : 0 < δ := div_pos hgap hden
  have heq : δ * (K + 1) = μ * w x - F := by
    dsimp [δ]
    exact div_mul_cancel₀ _ hden.ne'
  have hbound := neumann_upper_mul_eps hΩ hμ hw hbc hF hH hP hδ hx
  change μ * w x ≤ F + δ * K at hbound
  nlinarith

/-- The sharp supremum bound for the positive Neumann resolvent on the closed domain. -/
theorem neumann_abs_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {μ F : ℝ} (hμ : 0 < μ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbc : NeumannBC Ω φ w)
    (hF : ∀ x ∈ Ω, |μ * w x - Δ w x| ≤ F) :
    ∀ x ∈ closure Ω, |w x| ≤ F / μ := by
  have hbcneg : NeumannBC Ω φ (fun z => -w z) := by
    intro z hz
    have hzcl : z ∈ closure Ω := frontier_subset_closure hz
    rw [fderivWithin_fun_neg (uniqueDiffOn_closure hΩ z hzcl)]
    change -(fderivWithin ℝ w (closure Ω) z (gradient φ z)) = 0
    rw [hbc z hz, neg_zero]
  have hFneg : ∀ z ∈ Ω, μ * (-w z) - Δ (fun y => -w y) z ≤ F := by
    intro z hz
    have hΔ : Δ (fun y => -w y) z = -(Δ w z) :=
      congrFun (laplacian_neg (f := w)) z
    rw [hΔ]
    have hb := (abs_le.1 (hF z hz)).1
    nlinarith
  intro x hx
  have hplus := neumann_upper_mul hΩ hμ hw hbc
    (fun z hz => (abs_le.1 (hF z hz)).2) x hx
  have hminus := neumann_upper_mul hΩ hμ hw.neg hbcneg hFneg x hx
  apply (le_div_iff₀ hμ).2
  rcases le_total 0 (w x) with hw0 | hw0
  · simpa only [abs_of_nonneg hw0, mul_comm] using hplus
  · simpa only [abs_of_nonpos hw0, mul_comm] using hminus

end ShenWork.HigherDim
