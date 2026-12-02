/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Divergence

/-!
# A small residual makes a Neumann function uniformly small

For `w` satisfying the Neumann condition, `μ ∫|w| ≤ ∫|μ w - Δw|`, proved by testing with a
regularized sign of `w`.  With a uniform Lipschitz bound and a lower bound for the volume of
balls, a small `L¹` residual therefore makes `w` uniformly small.  Gradients are taken within
the closure, so that the vector fields are defined up to the boundary.
-/

open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff

namespace ShenWork.HigherDim

/-- Balls centred in the closure of a bounded open set meet the set in uniformly positive
volume. -/
theorem exists_uniform_ball_volume {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ho : IsOpen Ω) (hbd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧ ∀ x ∈ closure Ω, v ≤ volume.real (Metric.ball x ρ ∩ Ω) := by
  have hcl : IsCompact (closure Ω) := hbd.isCompact_closure
  have hpos : ∀ z ∈ closure Ω, 0 < volume.real (Metric.ball z (ρ / 2) ∩ Ω) := by
    intro z hz
    have hne : (Metric.ball z (ρ / 2) ∩ Ω).Nonempty :=
      mem_closure_iff_nhds.1 hz _ (Metric.ball_mem_nhds z (by positivity))
    have h1 : 0 < volume (Metric.ball z (ρ / 2) ∩ Ω) :=
      (Metric.isOpen_ball.inter ho).measure_pos volume hne
    exact ENNReal.toReal_pos h1.ne' (hbd.subset inter_subset_right).measure_lt_top.ne
  obtain ⟨t, htsub, htcov⟩ := hcl.elim_nhds_subcover (fun z => Metric.ball z (ρ / 2))
    (fun z _ => Metric.ball_mem_nhds z (by positivity))
  rcases t.eq_empty_or_nonempty with ht | ht
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have := htcov hx
    simp [ht] at this
  · obtain ⟨z₀, hz₀, hmin⟩ :=
      t.exists_min_image (fun z => volume.real (Metric.ball z (ρ / 2) ∩ Ω)) ht
    refine ⟨_, hpos z₀ (htsub z₀ hz₀), fun x hx => ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htcov hx)
    refine (hmin z hz).trans ?_
    refine measureReal_mono ?_ (hbd.subset inter_subset_right).measure_lt_top.ne
    refine inter_subset_inter_left _ fun y hy => ?_
    have h1 : dist y z < ρ / 2 := hy
    have h2 : dist x z < ρ / 2 := hxz
    have h3 := dist_triangle_right y x z
    exact Metric.mem_ball.2 (by linarith)

section RegularizedSign

/-- Smooth regularization of the sign function. -/
private noncomputable def regSign (ε t : ℝ) : ℝ :=
  t / Real.sqrt (t ^ 2 + ε ^ 2)

/-- The derivative of the regularized sign function. -/
private noncomputable def regSlope (ε t : ℝ) : ℝ :=
  ε ^ 2 / (Real.sqrt (t ^ 2 + ε ^ 2)) ^ 3

/-- The denominator of the regularized sign is strictly positive. -/
private lemma regRoot_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 < Real.sqrt (t ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The regularized sign has absolute value at most one. -/
private lemma regSign_abs_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |regSign ε t| ≤ 1 := by
  have hq := regRoot_pos hε t
  have ha : |t| ≤ Real.sqrt (t ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs t]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  rw [regSign, abs_div, abs_of_pos hq]
  exact (div_le_iff₀ hq).2 (by simpa using ha)

/-- The regularized sign is continuously differentiable. -/
private lemma regSign_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (regSign ε) := by
  have hp : ContDiff ℝ 1 (fun t : ℝ => t ^ 2 + ε ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  have hq : ContDiff ℝ 1 (fun t : ℝ => Real.sqrt (t ^ 2 + ε ^ 2)) :=
    hp.sqrt (fun t => ne_of_gt (show 0 < t ^ 2 + ε ^ 2 by positivity))
  exact contDiff_id.div hq (fun t => ne_of_gt (regRoot_pos hε t))

/-- The slope of the regularized sign is continuous. -/
private lemma regSlope_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (regSlope ε) := by
  have hq : Continuous (fun t : ℝ => Real.sqrt (t ^ 2 + ε ^ 2)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  exact continuous_const.div (hq.pow 3)
    (fun t => pow_ne_zero _ (ne_of_gt (regRoot_pos hε t)))

/-- The slope is nonnegative. -/
private lemma regSlope_nonneg (ε t : ℝ) : 0 ≤ regSlope ε t := by
  unfold regSlope
  positivity

/-- Differentiation of the regularized sign, with its nonnegative slope. -/
private lemma regSign_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (regSign ε) (regSlope ε t) t := by
  have hp : HasDerivAt (fun y : ℝ => y ^ 2 + ε ^ 2) (2 * t) t := by
    simpa [pow_one] using ((hasDerivAt_id t).pow 2).add_const (ε ^ 2)
  set q := Real.sqrt (t ^ 2 + ε ^ 2) with hqdef
  have hq : 0 < q := regRoot_pos hε t
  have hq2 : q ^ 2 = t ^ 2 + ε ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd : HasDerivAt (regSign ε)
      ((1 * q - t * ((2 * t) / (2 * q))) / q ^ 2) t :=
    (hasDerivAt_id t).div
      (hp.sqrt (ne_of_gt (show 0 < t ^ 2 + ε ^ 2 by positivity))) (ne_of_gt hq)
  have hhalf : (2 * t) / (2 * q) = t / q := by
    field_simp [ne_of_gt hq]
  have hnum : q - t * (t / q) = ε ^ 2 / q := by
    apply (eq_div_iff (ne_of_gt hq)).2
    calc
      (q - t * (t / q)) * q = q ^ 2 - t ^ 2 := by
        field_simp [ne_of_gt hq]
      _ = ε ^ 2 := by linarith
  have heq : (1 * q - t * ((2 * t) / (2 * q))) / q ^ 2 = regSlope ε t := by
    rw [hhalf, one_mul, hnum]
    change (ε ^ 2 / q) / q ^ 2 = ε ^ 2 / q ^ 3
    field_simp [ne_of_gt hq]
  rw [heq] at hd
  exact hd

/-- The regularized absolute value is dominated by the absolute value. -/
private lemma regSign_product_norm_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ‖t * regSign ε t‖ ≤ |t| := by
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |t| * |regSign ε t| ≤ |t| * 1 :=
      mul_le_mul_of_nonneg_left (regSign_abs_le hε t) (abs_nonneg t)
    _ = |t| := mul_one _

/-- Along positive parameters tending to zero, the regularized absolute value converges. -/
private lemma regSign_product_tendsto (t : ℝ) :
    Tendsto (fun k : ℕ => t * regSign (1 / ((k : ℝ) + 1)) t)
      atTop (𝓝 |t|) := by
  by_cases ht : t = 0
  · subst t
    simp
  have ha : |t| ≠ 0 := by simpa [abs_eq_zero] using ht
  have hq : Real.sqrt (t ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
    simpa [Real.sqrt_sq_eq_abs] using ha
  have hcq : Continuous (fun d : ℝ => Real.sqrt (t ^ 2 + d ^ 2)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hc : ContinuousAt (fun d : ℝ => t * regSign d t) 0 := by
    unfold regSign
    exact continuousAt_const.mul (continuousAt_const.div hcq.continuousAt hq)
  have hv : t * regSign 0 t = |t| := by
    unfold regSign
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    calc
      t * (t / |t|) = (t * t) / |t| := by ring
      _ = |t| := (div_eq_iff ha).2 (by nlinarith [sq_abs t])
  have hpar : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
      atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := hc.tendsto.comp hpar
  simpa only [Function.comp_def, hv] using h

end RegularizedSign

section Differential

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {Ω : Set (E n)} {φ w : E n → ℝ}

/-- The closure is a neighbourhood of any interior point. -/
lemma closure_nhds (hΩ : IsSmoothBoundedDomain Ω φ)
    {x : E n} (hx : x ∈ Ω) : closure Ω ∈ 𝓝 x :=
  mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure

/-- A continuous function on the compact closure is integrable on the domain. -/
lemma integrableOn_of_closure_continuous
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : E n → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω :=
  (hf.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure

/-- The gradient defined by the derivative within the closure. -/
noncomputable def gradC (Ω : Set (E n)) (w : E n → ℝ) (x : E n) : E n :=
  (InnerProductSpace.toDual ℝ (E n)).symm (fderivWithin ℝ w (closure Ω) x)

/-- The closure gradient is continuously differentiable on the closure. -/
lemma gradC_contDiffOn (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) :
    ContDiffOn ℝ 1 (gradC Ω w) (closure Ω) := by
  have hd : ContDiffOn ℝ 1 (fderivWithin ℝ w (closure Ω)) (closure Ω) :=
    hw.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  exact (InnerProductSpace.toDual ℝ (E n)).symm.contDiff.comp_contDiffOn hd

/-- The closure gradient equals the ordinary gradient in the interior. -/
lemma gradC_eq_gradient (hΩ : IsSmoothBoundedDomain Ω φ)
    {x : E n} (hx : x ∈ Ω) : gradC Ω w x = gradient w x := by
  rw [gradC, gradient, fderivWithin_of_mem_nhds (closure_nhds hΩ hx)]

/-- A coordinate of the Riesz representative is the functional on the corresponding basis vector. -/
lemma dual_coord (l : E n →L[ℝ] ℝ) (i : Fin n) :
    ((InnerProductSpace.toDual ℝ (E n)).symm l) i =
      l (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  calc
    ((InnerProductSpace.toDual ℝ (E n)).symm l) i =
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          ((InnerProductSpace.toDual ℝ (E n)).symm l) :=
      (EuclideanSpace.basisFun_inner _ _ _ _).symm
    _ = l (EuclideanSpace.basisFun (Fin n) ℝ i) := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- The interior gradient coordinate is the ordinary directional derivative. -/
lemma gradC_coord (hΩ : IsSmoothBoundedDomain Ω φ)
    {x : E n} (hx : x ∈ Ω) (i : Fin n) :
    gradC Ω w x i = fderiv ℝ w x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [gradC, fderivWithin_of_mem_nhds (closure_nhds hΩ hx)]
  exact dual_coord _ _

/-- Each diagonal derivative of the closure gradient is the corresponding second derivative. -/
lemma gradC_derivative_coord
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : E n} (hx : x ∈ Ω) (i : Fin n) :
    (fderiv ℝ (gradC Ω w) x (EuclideanSpace.basisFun (Fin n) ℝ i)) i =
      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let T : (E n →L[ℝ] ℝ) →L[ℝ] E n :=
    (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd1 : ContDiffAt ℝ 1 (fderiv ℝ w) x :=
    (hw.contDiffAt (closure_nhds hΩ hx)).fderiv_right (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
    (hd1.differentiableAt (by norm_num)).hasFDerivAt
  have hT : HasFDerivAt (T ∘ fderiv ℝ w)
      (T.comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    T.hasFDerivAt.comp x hd
  have he : gradC Ω w =ᶠ[𝓝 x] T ∘ fderiv ℝ w := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    change (InnerProductSpace.toDual ℝ (E n)).symm
        (fderivWithin ℝ w (closure Ω) y) =
      (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ w y)
    rw [fderivWithin_of_mem_nhds (closure_nhds hΩ hy)]
  rw [he.fderiv_eq, hT.fderiv]
  change ((InnerProductSpace.toDual ℝ (E n)).symm
    (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun (Fin n) ℝ i))) i = _
  exact dual_coord _ _

/-- A continuous-on-the-closure extension of the Laplacian on the interior. -/
noncomputable def lapC (Ω : Set (E n)) (w : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n,
    (fderivWithin ℝ (gradC Ω w) (closure Ω) x (EuclideanSpace.basisFun (Fin n) ℝ i)) i

/-- The closure trace is continuous on the compact closure. -/
lemma lapC_continuousOn (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) : ContinuousOn (lapC Ω w) (closure Ω) := by
  have hd := (gradC_contDiffOn hΩ hw).continuousOn_fderivWithin
    (uniqueDiffOn_closure hΩ) le_rfl
  unfold lapC
  refine continuousOn_finsetSum _ fun i _ => ?_
  let π : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hi : ContinuousOn
      (fun x => fderivWithin ℝ (gradC Ω w) (closure Ω) x
        (EuclideanSpace.basisFun (Fin n) ℝ i)) (closure Ω) :=
    hd.clm_apply continuousOn_const
  exact π.continuous.comp_continuousOn hi

/-- The closure trace equals the Mathlib Laplacian at interior points. -/
lemma lapC_eq (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : E n} (hx : x ∈ Ω) :
    lapC Ω w x = Δ w x := by
  rw [lapC, laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderivWithin_of_mem_nhds (closure_nhds hΩ hx),
    gradC_derivative_coord hΩ hw hx i]
  simp [iteratedFDeriv_two_apply]

/-- The ordinary Laplacian is integrable on the domain. -/
theorem laplacian_integrableOn (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) : IntegrableOn (Δ w) Ω :=
  (integrableOn_of_closure_continuous hΩ (lapC_continuousOn hΩ hw)).congr_fun
    (fun _ hx => lapC_eq hΩ hw hx) hΩ.isOpen.measurableSet

/-- The regularized-sign vector field using the closure gradient. -/
noncomputable def signedGrad (Ω : Set (E n)) (w : E n → ℝ)
    (ε : ℝ) (x : E n) : E n :=
  regSign ε (w x) • gradC Ω w x

/-- The regularized-sign vector field is C¹ on the closure. -/
lemma signedGrad_contDiffOn (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 1 (signedGrad Ω w ε) (closure Ω) := by
  have hs : ContDiffOn ℝ 1 (fun x => regSign ε (w x)) (closure Ω) :=
    (regSign_contDiff hε).comp_contDiffOn (hw.of_le (by norm_num))
  exact hs.smul (gradC_contDiffOn hΩ hw)

/-- The Neumann condition makes the regularized-sign field tangent to the frontier. -/
lemma signedGrad_tangent (hbc : NeumannBC Ω φ w) (ε : ℝ) :
    ∀ x ∈ frontier Ω, inner ℝ (signedGrad Ω w ε x) (gradient φ x) = 0 := by
  intro x hx
  rw [signedGrad, real_inner_smul_left, gradC, InnerProductSpace.toDual_symm_apply]
  rw [show fderivWithin ℝ w (closure Ω) x (gradient φ x) = 0 from hbc x hx, mul_zero]

/-- The interior product rule, written using the continuous closure extensions. -/
lemma signedGrad_div_lapC (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {ε : ℝ} (hε : 0 < ε)
    {x : E n} (hx : x ∈ Ω) :
    (∑ i : Fin n, (fderiv ℝ (signedGrad Ω w ε) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) i) =
      regSign ε (w x) * lapC Ω w x + regSlope ε (w x) * ‖gradC Ω w x‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hdw : HasFDerivAt w (fderiv ℝ w x) x :=
    ((hw.contDiffAt (closure_nhds hΩ hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hs : HasFDerivAt (fun y => regSign ε (w y))
      (regSlope ε (w x) • fderiv ℝ w x) x :=
    (regSign_hasDerivAt hε (w x)).comp_hasFDerivAt x hdw
  have hg : HasFDerivAt (gradC Ω w) (fderiv ℝ (gradC Ω w) x) x :=
    (((gradC_contDiffOn hΩ hw).contDiffAt (closure_nhds hΩ hx)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hf : fderiv ℝ (signedGrad Ω w ε) x =
      regSign ε (w x) • fderiv ℝ (gradC Ω w) x +
        (regSlope ε (w x) • fderiv ℝ w x).smulRight (gradC Ω w x) :=
    (hs.smul hg).fderiv
  have ht : ∀ i : Fin n, (fderiv ℝ (signedGrad Ω w ε) x (e i)) i =
      regSign ε (w x) * (fderiv ℝ (gradC Ω w) x (e i)) i +
        regSlope ε (w x) * (fderiv ℝ w x (e i) * gradC Ω w x i) := by
    intro i
    rw [hf]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hsum : (∑ i : Fin n, fderiv ℝ w x (e i) * gradC Ω w x i) =
      ‖gradC Ω w x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : gradC Ω w x i = fderiv ℝ w x (e i) :=
      gradC_coord hΩ hx i
    rw [← hi, Real.inner_apply]
  have hlap : (∑ i : Fin n, (fderiv ℝ (gradC Ω w) x (e i)) i) =
      lapC Ω w x := by
    unfold lapC
    rw [fderivWithin_of_mem_nhds (closure_nhds hΩ hx)]
  change (∑ i : Fin n, (fderiv ℝ (signedGrad Ω w ε) x (e i)) i) = _
  simp only [ht]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlap, hsum]

/-- On the interior the divergence is the regularized sign times the Laplacian plus
the nonnegative slope times the squared ordinary gradient norm. -/
lemma signedGrad_div_formula (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {ε : ℝ} (hε : 0 < ε)
    {x : E n} (hx : x ∈ Ω) :
    (∑ i : Fin n, (fderiv ℝ (signedGrad Ω w ε) x
      (EuclideanSpace.single i (1 : ℝ))) i) =
      regSign ε (w x) * Δ w x + regSlope ε (w x) * ‖gradient w x‖ ^ 2 := by
  simpa only [EuclideanSpace.basisFun_apply, lapC_eq hΩ hw hx,
    gradC_eq_gradient hΩ hx] using signedGrad_div_lapC hΩ hw hε hx

/-- Integrating the interior product rule gives the regularized energy identity. -/
lemma signedGrad_integral_zero (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) (hbc : NeumannBC Ω φ w)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x in Ω, regSign ε (w x) * lapC Ω w x +
      regSlope ε (w x) * ‖gradC Ω w x‖ ^ 2) = 0 := by
  have hz := integral_divergence_eq_zero hΩ
    (signedGrad_contDiffOn hΩ hw hε) (signedGrad_tangent hbc ε)
  calc
    _ = (∫ x in Ω, ∑ i : Fin n, (fderiv ℝ (signedGrad Ω w ε) x
        (EuclideanSpace.single i (1 : ℝ))) i) := by
      apply setIntegral_congr_fun hΩ.isOpen.measurableSet
      intro x hx
      simpa only [EuclideanSpace.basisFun_apply] using
        (signedGrad_div_lapC hΩ hw hε hx).symm
    _ = 0 := hz

end Differential

section Contraction

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {Ω : Set (E n)} {φ w : E n → ℝ}

/-- The regularized resolvent estimate, before passing to the limit. -/
private lemma regularized_resolvent_le (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) (hbc : NeumannBC Ω φ w)
    (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ * (∫ x in Ω, w x * regSign ε (w x)) ≤ (∫ x in Ω, |μ * w x - Δ w x|) := by
  let S : E n → ℝ := fun x => regSign ε (w x)
  let L : E n → ℝ := lapC Ω w
  let P : E n → ℝ := fun x => regSlope ε (w x) * ‖gradC Ω w x‖ ^ 2
  let H : E n → ℝ := fun x => μ * w x - L x
  have hcW := hw.continuousOn
  have hcS : ContinuousOn S (closure Ω) :=
    (regSign_contDiff hε).continuous.comp_continuousOn hcW
  have hcL : ContinuousOn L (closure Ω) := lapC_continuousOn hΩ hw
  have hcP : ContinuousOn P (closure Ω) :=
    ((regSlope_continuous hε).comp_continuousOn hcW).mul
      ((gradC_contDiffOn hΩ hw).continuousOn.norm.pow 2)
  have hcH : ContinuousOn H (closure Ω) :=
    (continuousOn_const.mul hcW).sub hcL
  have hiSL : IntegrableOn (fun x => S x * L x) Ω :=
    integrableOn_of_closure_continuous hΩ (hcS.mul hcL)
  have hiP : IntegrableOn P Ω := integrableOn_of_closure_continuous hΩ hcP
  have hiHS : IntegrableOn (fun x => H x * S x) Ω :=
    integrableOn_of_closure_continuous hΩ (hcH.mul hcS)
  have hiH : IntegrableOn (fun x => |H x|) Ω :=
    integrableOn_of_closure_continuous hΩ (continuous_abs.comp_continuousOn hcH)
  have hiμWS : IntegrableOn (fun x => μ * (w x * S x)) Ω :=
    integrableOn_of_closure_continuous hΩ (continuousOn_const.mul (hcW.mul hcS))
  have hz : (∫ x in Ω, S x * L x + P x) = 0 :=
    signedGrad_integral_zero hΩ hw hbc hε
  rw [integral_add hiSL hiP] at hz
  have hP0 : 0 ≤ (∫ x in Ω, P x) :=
    integral_nonneg (fun x => mul_nonneg (regSlope_nonneg ε (w x)) (sq_nonneg _))
  have hsplit : (∫ x in Ω, H x * S x) =
      μ * (∫ x in Ω, w x * S x) - (∫ x in Ω, S x * L x) := by
    calc
      _ = (∫ x in Ω, μ * (w x * S x) - S x * L x) := by
        apply setIntegral_congr_fun hΩ.isOpen.measurableSet
        intro x hx
        change (μ * w x - L x) * S x = _
        ring
      _ = _ := by rw [integral_sub hiμWS hiSL, integral_const_mul]
  have hbound : (∫ x in Ω, H x * S x) ≤ (∫ x in Ω, |H x|) := by
    apply integral_mono hiHS hiH
    intro x
    calc
      H x * S x ≤ |H x * S x| := le_abs_self _
      _ = |H x| * |S x| := abs_mul _ _
      _ ≤ |H x| * 1 :=
        mul_le_mul_of_nonneg_left (regSign_abs_le hε (w x)) (abs_nonneg _)
      _ = |H x| := mul_one _
  rw [hsplit] at hbound
  change μ * (∫ x in Ω, w x * S x) ≤ _
  calc
    _ ≤ (∫ x in Ω, |H x|) := by linarith
    _ = (∫ x in Ω, |μ * w x - Δ w x|) := by
      apply setIntegral_congr_fun hΩ.isOpen.measurableSet
      intro x hx
      change |μ * w x - lapC Ω w x| = _
      rw [lapC_eq hΩ hw hx]

/-- The L¹ contraction for the Neumann resolvent. -/
theorem neumann_l1_contraction (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) (hbc : NeumannBC Ω φ w)
    (μ : ℝ) :
    μ * (∫ x in Ω, |w x|) ≤ (∫ x in Ω, |μ * w x - Δ w x|) := by
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := by intro k; dsimp [ε]; positivity
  have hiw : IntegrableOn (fun x => |w x|) Ω :=
    integrableOn_of_closure_continuous hΩ
      (continuous_abs.comp_continuousOn hw.continuousOn)
  have hi : ∀ k, IntegrableOn (fun x => w x * regSign (ε k) (w x)) Ω := by
    intro k
    exact integrableOn_of_closure_continuous hΩ
      (hw.continuousOn.mul ((regSign_contDiff (hε k)).continuous.comp_continuousOn
        hw.continuousOn))
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict Ω)
    (F := fun k x => w x * regSign (ε k) (w x)) (f := fun x => |w x|)
    (fun x => |w x|)
    (fun k => (hi k).aestronglyMeasurable)
    hiw
    (fun k => ae_of_all _ fun x => regSign_product_norm_le (hε k) (w x))
    (ae_of_all _ fun x => regSign_product_tendsto (w x))
  have hlim' : Tendsto
      (fun k => μ * (∫ x in Ω, w x * regSign (ε k) (w x))) atTop
      (𝓝 (μ * (∫ x in Ω, |w x|))) :=
    tendsto_const_nhds.mul hlim
  exact le_of_tendsto' hlim'
    (fun k => regularized_resolvent_le hΩ hw hbc μ (hε k))

end Contraction

/-- A small L¹ residual, under a uniform Lipschitz bound, forces uniform smallness. -/
theorem exists_neumann_small {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {μ A η : ℝ}
    (hμ : 0 < μ) (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 w (closure Ω) → NeumannBC Ω φ w →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |w x - w y| ≤ A * ‖x - y‖) →
      (∫ x in Ω, |μ * w x - Δ w x|) ≤ δ →
      ∀ x ∈ closure Ω, |w x| ≤ η := by
  let ρ : ℝ := η / (2 * (A + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hAr : A * ρ ≤ η / 2 := by
    dsimp [ρ]
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 2 * (A + 1) by positivity)]
    nlinarith
  obtain ⟨v, hv, hvol⟩ := exists_uniform_ball_volume hΩ.isOpen hΩ.isBounded hρ
  refine ⟨μ * (v * (η / 2)) / 2, by positivity, ?_⟩
  intro w hw hbc hLip hres x hx
  by_contra! hxlarge
  let B := Metric.ball x ρ ∩ Ω
  have hB : MeasurableSet B := (Metric.isOpen_ball.inter hΩ.isOpen).measurableSet
  have hBsub : B ⊆ Ω := inter_subset_right
  have hiw : IntegrableOn (fun y => |w y|) Ω :=
    integrableOn_of_closure_continuous hΩ
      (continuous_abs.comp_continuousOn hw.continuousOn)
  have hlow : ∀ y ∈ B, η / 2 ≤ |w y| := by
    intro y hy
    have hd : ‖x - y‖ < ρ := by
      rw [← dist_eq_norm, dist_comm]
      exact hy.1
    have hL := hLip x hx y (subset_closure (hBsub hy))
    have htri : |w x| ≤ |w x - w y| + |w y| := by
      calc
        |w x| = |(w x - w y) + w y| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    have hp := mul_le_mul_of_nonneg_left hd.le hA
    linarith
  have hic : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => η / 2) B :=
    integrableOn_const (hΩ.isBounded.subset hBsub).measure_lt_top.ne
  have hb1 : (∫ _ in B, η / 2) ≤ (∫ y in B, |w y|) :=
    setIntegral_mono_on hic (hiw.mono_set hBsub) hB hlow
  rw [setIntegral_const, smul_eq_mul] at hb1
  have hb2 : (∫ y in B, |w y|) ≤ (∫ y in Ω, |w y|) :=
    integral_mono_measure (Measure.restrict_mono_set volume hBsub)
      (ae_of_all _ fun y => abs_nonneg (w y)) hiw
  have hvB : v ≤ volume.real B := hvol x hx
  have hv' := mul_le_mul_of_nonneg_right hvB (show 0 ≤ η / 2 by positivity)
  have hmass : v * (η / 2) ≤ (∫ y in Ω, |w y|) :=
    hv'.trans (hb1.trans hb2)
  have hmass' := mul_le_mul_of_nonneg_left hmass hμ.le
  have hcon := neumann_l1_contraction hΩ hw hbc μ
  have hpos : 0 < μ * (v * (η / 2)) := by positivity
  have hbad := hmass'.trans (hcon.trans hres)
  linarith

end ShenWork.HigherDim
