/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.DomainGeometry

/-!
# The reflection trace for a weighted quadratic modulus

Doubling of variables with the penalty `A exp(lam (φ x + φ y)) (r - r² / (4 D))`, where
`r = |x - y|`.  At an interior maximum of the doubled function, summing second derivatives
along reflected lines bounds `Δf x - Δf y` from above by a negative term plus an error that
is linear in `r`.
-/

open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators

namespace ShenWork.HigherDim

/-- The quadratic modulus used in the Lipschitz doubling argument. -/
noncomputable def lipModulus (D r : ℝ) : ℝ := r - r ^ 2 / (4 * D)

/-- The exponentially weighted quadratic doubling penalty. -/
noncomputable def lipPen {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A lam D : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  A * (lipModulus D ‖x - y‖ * Real.exp (lam * (φ x + φ y)))

/-- The Lipschitz doubling penalty is symmetric in its two arguments. -/
lemma lipPen_comm {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A lam D : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    lipPen φ A lam D x y = lipPen φ A lam D y x := by
  rw [lipPen, lipPen, norm_sub_rev, add_comm (φ x)]

/-- The penalty is continuous, including on the diagonal. -/
lemma continuous_lipPen {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Continuous φ) (A lam D : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      lipPen φ A lam D p.1 p.2) := by
  unfold lipPen lipModulus
  fun_prop

/-- Bounds for the quadratic modulus and its first derivative on the relevant interval. -/
lemma lipModulus_bounds {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (hrD : r ≤ D) :
    (3 / 4 : ℝ) * r ≤ lipModulus D r ∧ lipModulus D r ≤ r ∧
      0 ≤ 1 - r / (2 * D) ∧ 1 - r / (2 * D) ≤ 1 := by
  have hq0 : 0 ≤ r ^ 2 / (4 * D) := div_nonneg (sq_nonneg r) (by positivity)
  have hq : r ^ 2 / (4 * D) ≤ r / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * D)).2
    nlinarith [mul_nonneg hr (sub_nonneg.2 hrD)]
  have ht0 : 0 ≤ r / (2 * D) := div_nonneg hr (by positivity)
  have ht : r / (2 * D) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * D)).2
    nlinarith
  dsimp [lipModulus]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Geometry constants also control differences of the first derivative and the diameter.
The derivative estimate is taken on an enclosing ball, without assuming convexity of the domain. -/
theorem exists_lip_geometry_constants {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ κ G H P D : ℝ, 0 < κ ∧ 0 ≤ G ∧ 0 ≤ H ∧ 0 ≤ P ∧ 1 ≤ D ∧
      (∀ x ∈ closure Ω, x ∉ Ω → κ ≤ ‖gradient φ x‖ ^ 2) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ φ x‖ ≤ G) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H) ∧
      (∀ x ∈ closure Ω, |φ x| ≤ P) ∧
      (∀ x ∈ closure Ω, x ∉ Ω → ∀ y ∈ closure Ω,
        -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y)) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ H * ‖x - y‖) ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := by
  obtain ⟨κ, G, H, P, hκ, hG, hH, hP, hκb, hGb, hHb, hPb, hquad⟩ :=
    exists_geometry_constants hΩ
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨ρ, hρ⟩ :=
    hcl.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hD1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
    (contDiff_infty.1 hΩ.smooth 2).fderiv_right (by norm_num)
  obtain ⟨J, hJ⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).exists_bound_of_continuousOn
      (hD1.continuous_fderiv (by norm_num)).continuousOn
  have hJb : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ |J| :=
    fun z hz => (hJ z hz).trans (le_abs_self J)
  have hnorm : ∀ x ∈ closure Ω, ‖x‖ ≤ |ρ| := by
    intro x hx
    have h := hρ hx
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_abs_self ρ)
  refine ⟨κ, G, H + |J|, P, 2 * (|ρ| + 1), hκ, hG,
    add_nonneg hH (abs_nonneg J), hP, by nlinarith [abs_nonneg ρ],
    hκb, hGb, ?_, hPb, ?_, ?_, ?_⟩
  · intro x hx
    exact (hHb x hx).trans (le_add_of_nonneg_right (abs_nonneg J))
  · intro x hx hx' y hy
    have hle : H * ‖x - y‖ ^ 2 ≤ (H + |J|) * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg J)) (sq_nonneg _)
    exact (neg_le_neg hle).trans (hquad x hx hx' y hy)
  · intro x hx y hy
    have h := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
        (f := fderiv ℝ φ) (f' := fderiv ℝ (fderiv ℝ φ)) (C := |J|)
        (fun z _ => ((hD1.differentiable (by norm_num)) z).hasFDerivAt.hasFDerivWithinAt)
        hJb (hρ hy) (hρ hx)
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hH) (norm_nonneg _))
  · intro x hx y hy
    have h := norm_sub_le x y
    have hx' := hnorm x hx
    have hy' := hnorm y hy
    nlinarith

/-- First and second derivatives of the quadratic penalty along a reflected line pair. -/
lemma lipPenalty_line_derivs {A lam D r c h₂ : ℝ} (hD : 0 < D)
    {h h₁ : ℝ → ℝ}
    (hh : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt h (h₁ s) s)
    (hh₁ : HasDerivAt h₁ h₂ 0) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt
      (fun s => A * (lipModulus D (r + 2 * c * s) * Real.exp (lam * h s)))
      (A * (2 * c * (1 - (r + 2 * c * s) / (2 * D)) * Real.exp (lam * h s) +
        lipModulus D (r + 2 * c * s) * (Real.exp (lam * h s) * (lam * h₁ s)))) s) ∧
    HasDerivAt
      (fun s => A * (2 * c * (1 - (r + 2 * c * s) / (2 * D)) * Real.exp (lam * h s) +
        lipModulus D (r + 2 * c * s) * (Real.exp (lam * h s) * (lam * h₁ s))))
      (A * Real.exp (lam * h 0) *
        (-2 * c ^ 2 / D + 4 * lam * (1 - r / (2 * D)) * (c * h₁ 0) +
          lipModulus D r * (lam * h₂ + lam ^ 2 * h₁ 0 ^ 2))) 0 := by
  have hD0 : D ≠ 0 := hD.ne'
  have hρ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => r + 2 * c * s) (2 * c) s := by
    intro s
    simpa using ((hasDerivAt_id s).const_mul (2 * c)).const_add r
  have hω : ∀ s : ℝ, HasDerivAt (fun s => lipModulus D (r + 2 * c * s))
      (2 * c * (1 - (r + 2 * c * s) / (2 * D))) s := by
    intro s
    unfold lipModulus
    refine ((hρ s).fun_sub (((hρ s).pow 2).div_const (4 * D))).congr_deriv ?_
    field_simp [hD0]
    ring
  have hI : HasDerivAt
      (fun s : ℝ => 2 * c * (1 - (r + 2 * c * s) / (2 * D)))
      (-2 * c ^ 2 / D) 0 := by
    refine (((hasDerivAt_const (0 : ℝ) 1).fun_sub
      ((hρ 0).div_const (2 * D))).const_mul (2 * c)).congr_deriv ?_
    field_simp [hD0]
    ring
  have hE : ∀ s : ℝ, HasDerivAt h (h₁ s) s →
      HasDerivAt (fun s => Real.exp (lam * h s))
        (Real.exp (lam * h s) * (lam * h₁ s)) s :=
    fun s hs => (hs.const_mul lam).exp
  refine ⟨?_, ?_⟩
  · filter_upwards [hh] with s hs
    exact ((hω s).fun_mul (hE s hs)).const_mul A
  · refine (((hI.fun_mul (hE 0 hh.self_of_nhds)).fun_add
      ((hω 0).fun_mul ((hE 0 hh.self_of_nhds).fun_mul
        (hh₁.const_mul lam)))).const_mul A).congr_deriv ?_
    simp only [mul_zero, add_zero]
    unfold lipModulus
    field_simp [hD0]
    ring

/-- Summing the mixed terms of the reflected line pairs gives the difference of derivatives. -/
lemma reflected_mixed_sum {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {e : EuclideanSpace ℝ (Fin n)} (hen : ‖e‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hR : ∀ v, -(R v) = v - (2 * inner ℝ e v) • e)
    (P Q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    (∑ i, inner ℝ e (b i) * (P (b i) + Q (-(R (b i))))) = (P - Q) e := by
  have hrep : (∑ i, (inner ℝ e (b i)) • b i) = e := by
    simpa only [real_inner_comm] using b.sum_repr' e
  have heval : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      (∑ i, inner ℝ e (b i) * L (b i)) = L e := by
    intro L
    have h := congrArg L hrep
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  have hsq : (∑ i, (inner ℝ e (b i)) ^ 2) = 1 := by
    have h := b.sum_sq_norm_inner_left e
    simpa only [Real.norm_eq_abs, sq_abs, hen, one_pow] using h
  have hQ : (∑ i, inner ℝ e (b i) * Q (-(R (b i)))) = -(Q e) := by
    calc
      _ = ∑ i, (inner ℝ e (b i) * Q (b i) -
          (2 * Q e) * (inner ℝ e (b i)) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hR, map_sub, map_smul, smul_eq_mul]
        ring
      _ = Q e - (2 * Q e) * 1 := by
        rw [Finset.sum_sub_distrib, heval Q, ← Finset.mul_sum, hsq]
      _ = -(Q e) := by ring
  calc
    _ = (∑ i, inner ℝ e (b i) * P (b i)) +
        (∑ i, inner ℝ e (b i) * Q (-(R (b i)))) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ = (P - Q) e := by
      rw [heval P, hQ, ContinuousLinearMap.sub_apply]
      ring

/-- The quadratic doubling penalty gives a negative reflection trace, with errors linear
in the separation. The mixed exponential terms are summed before they are estimated. -/
theorem lip_laplacian_sub_le_of_doubled_max {n : ℕ}
    {f φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {A lam D G H : ℝ}
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hφx : ContDiffAt ℝ 2 φ x) (hφy : ContDiffAt ℝ 2 φ y)
    (hD : 0 < D) (hrD : ‖x - y‖ ≤ D) (hxy : x ≠ y)
    (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hGx : ‖fderiv ℝ φ x‖ ≤ G) (hGy : ‖fderiv ℝ φ y‖ ≤ G)
    (hHx : ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H)
    (hHy : ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ H)
    (hgrad : ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ H * ‖x - y‖)
    (hmax : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      in 𝓝 (x, y),
      f p.1 - f p.2 - lipPen φ A lam D p.1 p.2 ≤
        f x - f y - lipPen φ A lam D x y) :
    Δ f x - Δ f y ≤ A * Real.exp (lam * (φ x + φ y)) *
      (-2 / D + (((4 + 2 * (n : ℝ)) * lam * H +
        4 * (n : ℝ) * lam ^ 2 * G ^ 2) * ‖x - y‖)) := by
  set r : ℝ := ‖x - y‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hrD' : r ≤ D := hrD
  have hG : 0 ≤ G := (norm_nonneg _).trans hGx
  have hH : 0 ≤ H := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ φ) x)) hHx
  obtain ⟨hωlow, hωr, hslope0, hslope1⟩ := lipModulus_bounds hD hr.le hrD'
  have hω0 : 0 ≤ lipModulus D r := by
    have hlow : 0 ≤ (3 / 4 : ℝ) * r := by positivity
    exact hlow.trans hωlow
  set e : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x - y) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
      ← hrdef, inv_mul_cancel₀ hr.ne']
  have hxye : x - y = r • e := by
    rw [he, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  set b := EuclideanSpace.basisFun (Fin n) ℝ with hb
  set R := (ℝ ∙ e).reflection with hR
  have hRapp : ∀ v, -(R v) = v - (2 * inner ℝ e v) • e := by
    intro v
    rw [hR, Submodule.reflection_singleton_apply]
    simp only [hen, RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
    module
  have hnb : ∀ i : Fin n, ‖b i‖ = 1 := fun i => b.norm_eq_one i
  have hnR : ∀ i : Fin n, ‖-(R (b i))‖ = 1 := fun i => by
    rw [norm_neg, LinearIsometryEquiv.norm_map, hnb]
  let c : Fin n → ℝ := fun i => inner ℝ e (b i)
  let k : Fin n → ℝ := fun i =>
    fderiv ℝ φ x (b i) + fderiv ℝ φ y (-(R (b i)))
  let J : ℝ := 2 * lam * H + 4 * lam ^ 2 * G ^ 2
  have hJ : 0 ≤ J := by
    dsimp [J]
    positivity
  have hAe : 0 ≤ A * Real.exp (lam * (φ x + φ y)) :=
    mul_nonneg hA (Real.exp_pos _).le
  have hi : ∀ i : Fin n,
      fderiv ℝ (fderiv ℝ f) x (b i) (b i) -
        fderiv ℝ (fderiv ℝ f) y (R (b i)) (R (b i)) ≤
      A * Real.exp (lam * (φ x + φ y)) *
        (-2 * (c i) ^ 2 / D +
          4 * lam * (1 - r / (2 * D)) * ((c i) * (k i)) +
          lipModulus D r * J) := by
    intro i
    set v := b i with hv
    set v' := -(R v) with hv'
    have hc : inner ℝ e v = c i := rfl
    obtain ⟨hfx1, hfx2⟩ := line_derivs hfx v
    obtain ⟨hfy1, hfy2⟩ := line_derivs hfy v'
    obtain ⟨hφx1, hφx2⟩ := line_derivs hφx v
    obtain ⟨hφy1, hφy2⟩ := line_derivs hφy v'
    have hh1 : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (fun s : ℝ => φ (x + s • v) + φ (y + s • v'))
          (fderiv ℝ φ (x + s • v) v + fderiv ℝ φ (y + s • v') v') s := by
      filter_upwards [hφx1, hφy1] with s h1 h2 using h1.fun_add h2
    obtain ⟨hp1, hp2⟩ :=
      lipPenalty_line_derivs (A := A) (lam := lam) (r := r) (c := c i)
        hD hh1 (hφx2.fun_add hφy2)
    have hpen : ∀ᶠ s in 𝓝 (0 : ℝ),
        lipPen φ A lam D (x + s • v) (y + s • v') =
          A * (lipModulus D (r + 2 * c i * s) *
            Real.exp (lam * (φ (x + s • v) + φ (y + s • v')))) := by
      have hcont : Continuous (fun s : ℝ => r + 2 * c i * s) := by fun_prop
      have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < r + 2 * c i * s :=
        hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hr))
      filter_upwards [hpos] with s hs
      have h1 : x + s • v - (y + s • v') = (r + 2 * c i * s) • e := by
        have h2 : x + s • v - (y + s • v') = (x - y) + s • (v - v') := by
          module
        rw [h2, hxye, hv', hRapp v, hc]
        module
      rw [lipPen, h1, norm_smul, hen, mul_one, Real.norm_eq_abs, abs_of_pos hs]
    have hlocal : IsLocalMax
        (fun s : ℝ => f (x + s • v) - f (y + s • v') -
          A * (lipModulus D (r + 2 * c i * s) *
            Real.exp (lam * (φ (x + s • v) + φ (y + s • v'))))) 0 := by
      have hcont : Continuous (fun s : ℝ => (x + s • v, y + s • v')) := by fun_prop
      have ht : Tendsto (fun s : ℝ => (x + s • v, y + s • v'))
          (𝓝 0) (𝓝 (x, y)) := by
        simpa using hcont.tendsto 0
      have h0 := hpen.self_of_nhds
      filter_upwards [ht.eventually hmax, hpen] with s h1 h2
      simp only [zero_smul, add_zero, mul_zero] at h0 ⊢
      rw [← h0, ← h2]
      exact h1
    have hsecond := second_deriv_nonpos_of_isLocalMax hlocal
      (by
        filter_upwards [hfx1, hfy1, hp1] with s h1 h2 h3
        exact (h1.fun_sub h2).fun_sub h3)
      ((hfx2.fun_sub hfy2).fun_sub hp2)
    simp only [zero_smul, add_zero] at hsecond
    have hv'v' : fderiv ℝ (fderiv ℝ f) y v' v' =
        fderiv ℝ (fderiv ℝ f) y (R v) (R v) := by
      simp [hv']
    rw [hv'v'] at hsecond
    set l := fderiv ℝ (fderiv ℝ φ) x v v +
      fderiv ℝ (fderiv ℝ φ) y v' v' with hl
    have hpoint :
        fderiv ℝ (fderiv ℝ f) x v v -
          fderiv ℝ (fderiv ℝ f) y (R v) (R v) ≤
        A * Real.exp (lam * (φ x + φ y)) *
          (-2 * (c i) ^ 2 / D +
            4 * lam * (1 - r / (2 * D)) * ((c i) * (k i)) +
            lipModulus D r * (lam * l + lam ^ 2 * (k i) ^ 2)) := by
      change fderiv ℝ (fderiv ℝ f) x v v -
          fderiv ℝ (fderiv ℝ f) y (R v) (R v) -
          A * Real.exp (lam * (φ x + φ y)) *
            (-2 * (c i) ^ 2 / D +
              4 * lam * (1 - r / (2 * D)) * ((c i) * (k i)) +
              lipModulus D r * (lam * l + lam ^ 2 * (k i) ^ 2)) ≤ 0 at hsecond
      linarith
    have hk1 : |k i| ≤ 2 * G := by
      have h1 := (fderiv ℝ φ x).le_opNorm v
      have h2 := (fderiv ℝ φ y).le_opNorm v'
      rw [hnb i, mul_one, Real.norm_eq_abs] at h1
      rw [hnR i, mul_one, Real.norm_eq_abs] at h2
      have h3 := abs_add_le (fderiv ℝ φ x v) (fderiv ℝ φ y v')
      change |k i| ≤ |fderiv ℝ φ x v| + |fderiv ℝ φ y v'| at h3
      linarith
    have hl1 : l ≤ 2 * H := by
      have h1 := (fderiv ℝ (fderiv ℝ φ) x).le_opNorm₂ v v
      have h2 := (fderiv ℝ (fderiv ℝ φ) y).le_opNorm₂ v' v'
      rw [hnb i, mul_one, mul_one, Real.norm_eq_abs] at h1
      rw [hnR i, mul_one, mul_one, Real.norm_eq_abs] at h2
      have h3 := le_abs_self (fderiv ℝ (fderiv ℝ φ) x v v)
      have h4 := le_abs_self (fderiv ℝ (fderiv ℝ φ) y v' v')
      rw [hl]
      linarith
    have hk2 : (k i) ^ 2 ≤ 4 * G ^ 2 := by
      have h1 : |k i| ^ 2 ≤ (2 * G) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hk1 2
      rw [sq_abs] at h1
      nlinarith
    have hcoeff : lam * l + lam ^ 2 * (k i) ^ 2 ≤ J := by
      have h1 := mul_le_mul_of_nonneg_left hl1 hlam
      have h2 := mul_le_mul_of_nonneg_left hk2 (sq_nonneg lam)
      dsimp [J]
      linarith
    have hlast := mul_le_mul_of_nonneg_left hcoeff hω0
    exact hpoint.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hlast _) hAe)
  have hΔx : Δ f x = ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp [iteratedFDeriv_two_apply]
  have hΔy : Δ f y = ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ f) y (R (b i)) (R (b i)) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map R)]
    simp [iteratedFDeriv_two_apply]
  have hsq : (∑ i : Fin n, (c i) ^ 2) = 1 := by
    have h := b.sum_sq_norm_inner_left e
    simpa only [c, Real.norm_eq_abs, sq_abs, hen, one_pow] using h
  have hmix : (∑ i : Fin n, (c i) * (k i)) =
      (fderiv ℝ φ x - fderiv ℝ φ y) e := by
    simpa only [c, k] using
      reflected_mixed_sum b hen R hRapp (fderiv ℝ φ x) (fderiv ℝ φ y)
  have hs0 : (∑ i : Fin n, -2 * (c i) ^ 2 / D) = -2 / D := by
    calc
      _ = (-2 / D) * (∑ i : Fin n, (c i) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = -2 / D := by rw [hsq, mul_one]
  have hs1 : (∑ i : Fin n,
      4 * lam * (1 - r / (2 * D)) * ((c i) * (k i))) =
      4 * lam * (1 - r / (2 * D)) * ((fderiv ℝ φ x - fderiv ℝ φ y) e) := by
    rw [← Finset.mul_sum, hmix]
  have hs2 : (∑ _i : Fin n, lipModulus D r * J) =
      (n : ℝ) * lipModulus D r * J := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have htrace : Δ f x - Δ f y ≤ A * Real.exp (lam * (φ x + φ y)) *
      (-2 / D +
        4 * lam * (1 - r / (2 * D)) * ((fderiv ℝ φ x - fderiv ℝ φ y) e) +
        (n : ℝ) * lipModulus D r * J) := by
    rw [hΔx, hΔy, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum (fun i _ => hi i)).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hs0, hs1, hs2]
  have hmixUpper : (fderiv ℝ φ x - fderiv ℝ φ y) e ≤ H * r := by
    have h1 := (fderiv ℝ φ x - fderiv ℝ φ y).le_opNorm e
    rw [hen, mul_one, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans hgrad)
  have h4lam : 0 ≤ 4 * lam := by positivity
  have hHr : 0 ≤ H * r := mul_nonneg hH hr.le
  have hmixBound :
      4 * lam * (1 - r / (2 * D)) * ((fderiv ℝ φ x - fderiv ℝ φ y) e) ≤
        4 * lam * H * r := by
    calc
      _ ≤ 4 * lam * (1 - r / (2 * D)) * (H * r) :=
        mul_le_mul_of_nonneg_left hmixUpper (mul_nonneg h4lam hslope0)
      _ ≤ 4 * lam * 1 * (H * r) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hslope1 h4lam) hHr
      _ = 4 * lam * H * r := by ring
  have hlastBound : (n : ℝ) * lipModulus D r * J ≤ (n : ℝ) * r * J := by
    apply mul_le_mul_of_nonneg_right _ hJ
    exact mul_le_mul_of_nonneg_left hωr (by positivity)
  have hbracket :
      -2 / D +
        4 * lam * (1 - r / (2 * D)) * ((fderiv ℝ φ x - fderiv ℝ φ y) e) +
        (n : ℝ) * lipModulus D r * J ≤
      -2 / D + (((4 + 2 * (n : ℝ)) * lam * H +
        4 * (n : ℝ) * lam ^ 2 * G ^ 2) * r) := by
    calc
      _ ≤ -2 / D + 4 * lam * H * r + (n : ℝ) * r * J := by
        linarith
      _ = -2 / D + (((4 + 2 * (n : ℝ)) * lam * H +
          4 * (n : ℝ) * lam ^ 2 * G ^ 2) * r) := by
        dsimp [J]
        ring
  exact htrace.trans (mul_le_mul_of_nonneg_left hbracket hAe)

end ShenWork.HigherDim
