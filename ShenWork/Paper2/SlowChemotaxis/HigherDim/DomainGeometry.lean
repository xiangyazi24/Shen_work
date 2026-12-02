/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Divergence

/-!
# Smooth bounded domains and derivative tests

One-sided and second-order derivative tests, derivatives along lines, and the facts about a
smooth bounded domain `{φ < 0}` that the maximum principle arguments use: inward directions
at the boundary, the sign of boundary derivatives at an extremum, and uniform constants for
the defining function.
-/

open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators

namespace ShenWork.HigherDim

/-- One-dimensional second-derivative test at a local minimum. -/
lemma deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ} (hmin : IsLocalMin f x₀)
    (hc : ContinuousAt f x₀) : 0 ≤ deriv (deriv f) x₀ := by
  by_contra hneg'
  have hneg : deriv (deriv f) x₀ < 0 := lt_of_not_ge hneg'
  have hd0 : deriv f x₀ = 0 := hmin.deriv_eq_zero
  have hmax : IsLocalMax f x₀ := isLocalMax_of_deriv_deriv_neg hneg hd0 hc
  have hconst : f =ᶠ[𝓝 x₀] (fun _ => f x₀) :=
    eventuallyEq_of_isMinFilter_of_isMaxFilter hmin hmax
  have hderiv_const : deriv f =ᶠ[𝓝 x₀] deriv (fun _ : ℝ => f x₀) := hconst.deriv
  have hderiv_zero : deriv f =ᶠ[𝓝 x₀] (fun _ : ℝ => (0 : ℝ)) := by
    refine hderiv_const.trans ?_
    filter_upwards with x using deriv_const x _
  have : deriv (deriv f) x₀ = deriv (fun _ : ℝ => (0 : ℝ)) x₀ := hderiv_zero.deriv_eq
  rw [this, deriv_const] at hneg
  exact lt_irrefl 0 hneg

/-- n-dimensional second-derivative test: the Laplacian is nonnegative at a local minimum. -/
lemma laplacian_nonneg_of_isLocalMin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ Δ f x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_nonneg fun i _ => ?_
  set v := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) i
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set h : ℝ → ℝ := fun s => f (x + s • v) with hh
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hcont : Continuous (fun s : ℝ => x + s • v) := by fun_prop
  have hminh : IsLocalMin h 0 := by
    have h0 : IsLocalMin f ((fun s : ℝ => x + s • v) 0) := by
      simp only [zero_smul, add_zero]; exact hmin
    exact IsLocalMin.comp_continuous (g := fun s : ℝ => x + s • v) h0 hcont.continuousAt
  have hch : ContinuousAt h 0 := by
    have h0 : ContinuousAt f ((fun s : ℝ => x + s • v) 0) := by
      simp only [zero_smul, add_zero]; exact hf.continuousAt
    exact ContinuousAt.comp (g := f) (f := fun s : ℝ => x + s • v) h0 hcont.continuousAt
  have key := deriv_deriv_nonneg_of_isLocalMin hminh hch
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev' : deriv h =ᶠ[𝓝 (0 : ℝ)] fun s => fderiv ℝ f (x + s • v) v := by
    have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using hcont.tendsto 0
    filter_upwards [ht.eventually hev] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hpath s)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
        ((fun s : ℝ => x + s • v) 0) := by simpa using hfd.hasFDerivAt
    have hc := hfd'.comp_hasDerivAt (0 : ℝ) (hpath 0)
    simpa using hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [hev'.deriv_eq, h2.deriv] at key
  exact key

section Geometry

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {φ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The negative boundary gradient belongs to the positive tangent cone of the closure. -/
lemma inward_cone (hΩ : IsSmoothBoundedDomain Ω φ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω) :
    -(gradient φ x₀) ∈ posTangentConeAt (closure Ω) x₀ := by
  set v := gradient φ x₀ with hvdef
  have hφ0 := phi_eq_zero hΩ hx₀ hx₀'
  have hv : v ≠ 0 := hΩ.gradient_ne_zero x₀ hφ0
  have hdiff : DifferentiableAt ℝ φ x₀ := hΩ.smooth.differentiable (by simp) x₀
  have hψ : HasDerivAt (fun t : ℝ => φ (x₀ + t • (-v))) (fderiv ℝ φ x₀ (-v)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => x₀ + t • (-v)) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add x₀
    have hd' : HasFDerivAt φ (fderiv ℝ φ x₀) ((fun t : ℝ => x₀ + t • (-v)) 0) := by
      simp only [zero_smul, add_zero]
      exact hdiff.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) hpath
  have hval : fderiv ℝ φ x₀ (-v) = -‖v‖ ^ 2 := by
    rw [map_neg, hvdef, fderiv_gradient_self]
  have hneg : fderiv ℝ φ x₀ (-v) < 0 := by
    rw [hval]
    have := norm_pos_iff.2 hv
    nlinarith
  have hslope := hψ.tendsto_slope_zero_right
  have hev := hslope (Iio_mem_nhds hneg)
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  simp only [Set.mem_preimage, Set.mem_Iio, zero_add, zero_smul, add_zero, hφ0, sub_zero,
    smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  apply subset_closure
  rw [hΩ.eq_sublevel]
  change φ (x₀ + t • -v) < 0
  by_contra h
  push Not at h
  have := mul_nonneg (inv_nonneg.2 htpos'.le) h
  linarith

/-- A minimum on the closure has nonpositive outward directional derivative. -/
lemma boundary_deriv_nonpos (hΩ : IsSmoothBoundedDomain Ω φ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω)
    (hg : HasFDerivWithinAt g L (closure Ω) x₀) (hmin : ∀ y ∈ closure Ω, g x₀ ≤ g y) :
    L (gradient φ x₀) ≤ 0 := by
  have hm : IsLocalMinOn g (closure Ω) x₀ := (isMinOn_iff.2 hmin).localize
  have := hm.hasFDerivWithinAt_nonneg hg (inward_cone hΩ hx₀ hx₀')
  rw [map_neg] at this
  linarith

end Geometry

/-- A function with a left-sided minimum at `t₀ > 0` has nonpositive derivative there. -/
lemma deriv_nonpos_of_left_min {f : ℝ → ℝ} {t₀ f' : ℝ} (ht₀ : 0 < t₀)
    (hf : HasDerivAt f f' t₀) (hmin : ∀ t ∈ Icc 0 t₀, f t₀ ≤ f t) : f' ≤ 0 := by
  have hseg : segment ℝ t₀ 0 ⊆ Icc 0 t₀ :=
    (convex_Icc 0 t₀).segment_subset (right_mem_Icc.2 ht₀.le) (left_mem_Icc.2 ht₀.le)
  have htan := sub_mem_posTangentConeAt_of_segment_subset hseg
  have hm : IsLocalMinOn f (Icc 0 t₀) t₀ := (isMinOn_iff.2 hmin).localize
  have := hm.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt htan
  simp at this
  nlinarith

/-- A twice differentiated function has nonpositive second derivative at a local maximum. -/
lemma second_deriv_nonpos_of_isLocalMax {m m' : ℝ → ℝ} {m'' : ℝ} (hmax : IsLocalMax m 0)
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt m (m' s) s) (h2 : HasDerivAt m' m'' 0) : m'' ≤ 0 := by
  have hc : ContinuousAt (fun s => -m s) 0 := h1.self_of_nhds.continuousAt.neg
  have h := deriv_deriv_nonneg_of_isLocalMin (f := fun s => -m s) hmax.neg hc
  have h3 : deriv (fun s => -m s) =ᶠ[𝓝 0] fun s => -m' s := by
    filter_upwards [h1] with s hs using hs.fun_neg.deriv
  rw [h3.deriv_eq, h2.fun_neg.deriv] at h
  linarith

/-- First and second derivatives of a C² function along a line. -/
lemma line_derivs {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (v : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (x + s • v))
      (fderiv ℝ f (x + s • v) v) s) ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hcont : Continuous (fun s : ℝ => x + s • v) := by fun_prop
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using hcont.tendsto 0
  refine ⟨?_, ?_⟩
  · filter_upwards [ht.eventually hev] with s hs
    exact hs.hasFDerivAt.comp_hasDerivAt s (hpath s)
  · have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
        ((fun s : ℝ => x + s • v) 0) := by simpa using hfd.hasFDerivAt
    have hc := hfd'.comp_hasDerivAt (0 : ℝ) (hpath 0)
    simpa using hc.clm_apply (hasDerivAt_const (0 : ℝ) v)

/-- Uniform constants describing the geometry of the domain. -/
theorem exists_geometry_constants {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ κ G H P : ℝ, 0 < κ ∧ 0 ≤ G ∧ 0 ≤ H ∧ 0 ≤ P ∧
      (∀ x ∈ closure Ω, x ∉ Ω → κ ≤ ‖gradient φ x‖ ^ 2) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ φ x‖ ≤ G) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H) ∧
      (∀ x ∈ closure Ω, |φ x| ≤ P) ∧
      ∀ x ∈ closure Ω, x ∉ Ω → ∀ y ∈ closure Ω,
        -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y) := by
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hD1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
    (contDiff_infty.1 hΩ.smooth 2).fderiv_right (by norm_num)
  obtain ⟨P, hP⟩ := hcl.exists_bound_of_continuousOn hΩ.smooth.continuous.continuousOn
  obtain ⟨G, hG⟩ := hcl.exists_bound_of_continuousOn hD1.continuous.continuousOn
  obtain ⟨ρ, hρ⟩ := hcl.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hD2c : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ φ) z‖)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
    (continuous_norm.comp (hD1.continuous_fderiv (by norm_num))).continuousOn
  obtain ⟨H, hHn⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
    |>.exists_bound_of_continuousOn hD2c
  have hH : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ H := fun z hz => (le_abs_self _).trans (hHn z hz)
  have hH' : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ |H| := fun z hz => (hH z hz).trans (le_abs_self H)
  have hgradcont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hD1.continuous
  have hbd : IsCompact (closure Ω \ Ω) := hcl.diff hΩ.isOpen
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ closure Ω \ Ω, κ ≤ ‖gradient φ x‖ ^ 2 := by
    rcases (closure Ω \ Ω).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, hmin⟩ := hbd.exists_isMinOn h (hgradcont.norm.pow 2).continuousOn
      refine ⟨‖gradient φ z‖ ^ 2, ?_, fun x hx => hmin hx⟩
      exact pow_pos (norm_pos_iff.2
        (hΩ.gradient_ne_zero z (phi_eq_zero hΩ hz.1 hz.2))) 2
  refine ⟨κ, |G|, |H|, |P|, hκ0, abs_nonneg _, abs_nonneg _, abs_nonneg _,
    fun x hx hx' => hκ x ⟨hx, hx'⟩, fun x hx => (hG x hx).trans (le_abs_self G),
    fun x hx => hH' x (hρ hx), fun x hx => (hP x hx).trans (le_abs_self P), ?_⟩
  intro x hx hx' y hy
  -- Taylor's estimate on the convex set cut out by the two balls
  set s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ∩ Metric.closedBall x ‖y - x‖
    with hs
  have hsconv : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hxs : x ∈ s := ⟨hρ hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hys : y ∈ s := ⟨hρ hy, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  have hgradbd : ∀ z ∈ s, ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ |H| * ‖y - x‖ := by
    intro z hz
    have h1 := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fderiv ℝ φ)
      (f' := fderiv ℝ (fderiv ℝ φ)) (C := |H|)
      (fun w _ => ((hD1.differentiable (by norm_num)) w).hasFDerivAt.hasFDerivWithinAt)
      hH' hxs.1 hz.1
    have h2 : ‖z - x‖ ≤ ‖y - x‖ := by
      have := hz.2
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg H))
  have hT := hsconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := φ)
    (f' := fderiv ℝ φ) (φ := fderiv ℝ φ x) (C := |H| * ‖y - x‖)
    (fun z _ => ((hΩ.smooth.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt)
    hgradbd hxs hys
  rw [phi_eq_zero hΩ hx hx', sub_zero, Real.norm_eq_abs] at hT
  have h1 := (abs_le.1 hT).1
  have h2 := phi_nonpos hΩ hy
  have h3 : fderiv ℝ φ x (x - y) = -fderiv ℝ φ x (y - x) := by
    rw [← map_neg, neg_sub]
  rw [h3, norm_sub_rev x y]
  have h4 : |H| * ‖y - x‖ * ‖y - x‖ = |H| * ‖y - x‖ ^ 2 := by ring
  linarith

end ShenWork.HigherDim
