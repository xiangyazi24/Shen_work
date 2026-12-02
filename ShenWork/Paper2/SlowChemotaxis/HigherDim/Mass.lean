/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.SmallSup
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Solution

/-!
# The expanded equation and a lower bound for the mass

For a solution with a nonnegative signal, this file expands the divergence in the equation
and proves `∫ u(t) ≥ ∫ u₀ - b M^(1+α) |Ω| t` while `u ≤ M`.  The fields are extended to the
closure with derivatives within the closure.  The Neumann conditions make them tangential,
so the integrals of their divergences are zero.
-/

open MeasureTheory Set Filter Topology Laplacian
open scoped ContDiff

namespace ShenWork.HigherDim

/-- The divergence is unchanged by equality on a neighbourhood inside the domain. -/
lemma divergence_eq_of_eqOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hFG : EqOn F G Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    divergence F x = divergence G x := by
  have he : F =ᶠ[𝓝 x] G := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    exact hFG hy
  unfold divergence
  rw [he.fderiv_eq]

/-- The divergence formed with derivatives within the closure. -/
noncomputable def divC {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderivWithin ℝ F (closure Ω) x (EuclideanSpace.single i 1)) i

/-- The closure divergence of a C¹ field is continuous up to the boundary. -/
lemma divC_continuousOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 1 F (closure Ω)) : ContinuousOn (divC Ω F) (closure Ω) := by
  have hd := hF.continuousOn_fderivWithin
    (uniqueDiffOn_closure hΩ) le_rfl
  unfold divC
  refine continuousOn_finsetSum _ fun i _ => ?_
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hi : ContinuousOn
      (fun x => fderivWithin ℝ F (closure Ω) x (EuclideanSpace.single i 1))
      (closure Ω) :=
    hd.clm_apply continuousOn_const
  exact π.continuous.comp_continuousOn hi

/-- Closure and ordinary divergences agree in the interior. -/
lemma divC_eq_divergence {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    divC Ω F x = divergence F x := by
  unfold divC divergence
  rw [fderivWithin_of_mem_nhds (closure_nhds hΩ hx)]

/-- The ordinary divergence of a field smooth on the closure is integrable. -/
lemma divergence_integrableOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 1 F (closure Ω)) : IntegrableOn (divergence F) Ω :=
  (integrableOn_of_closure_continuous hΩ (divC_continuousOn hΩ hF)).congr_fun
    (fun _ hx => divC_eq_divergence hΩ hx) hΩ.isOpen.measurableSet

/-- A Neumann closure gradient has zero integral divergence. -/
lemma neumann_integral_laplacian_eq_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) (hbc : NeumannBC Ω φ w) :
    (∫ x in Ω, Δ w x) = 0 := by
  have ht : ∀ x ∈ frontier Ω, inner ℝ (gradC Ω w x) (gradient φ x) = 0 := by
    intro x hx
    rw [gradC, InnerProductSpace.toDual_symm_apply]
    exact hbc x hx
  have hz : (∫ x in Ω, divergence (gradC Ω w) x) = 0 :=
    integral_divergence_eq_zero hΩ (gradC_contDiffOn hΩ hw) ht
  have he : EqOn (divergence (gradC Ω w)) (Δ w) Ω := by
    intro x hx
    rw [← lapC_eq hΩ hw hx]
    simp only [divergence, lapC, fderivWithin_of_mem_nhds (closure_nhds hΩ hx),
      EuclideanSpace.basisFun_apply]
  exact (setIntegral_congr_fun hΩ.isOpen.measurableSet he).symm.trans hz

/-- The chemotactic flux constructed using the closure gradient. -/
noncomputable def fluxC {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : Parameters) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  u x ^ P.m • ((1 + v x) ^ (-P.β) • gradC Ω v x)

/-- Positive density and nonnegative signal make the closure flux C¹. -/
lemma fluxC_contDiffOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 1 u (closure Ω)) (hv : ContDiffOn ℝ 2 v (closure Ω))
    (hup : ∀ x ∈ closure Ω, 0 < u x) (hvp : ∀ x ∈ closure Ω, 0 ≤ v x) :
    ContDiffOn ℝ 1 (fluxC Ω P u v) (closure Ω) := by
  have hpow : ContDiffOn ℝ 1 (fun x => u x ^ P.m) (closure Ω) :=
    hu.rpow_const_of_ne (fun x hx => (hup x hx).ne')
  have hbase : ContDiffOn ℝ 1 (fun x => 1 + v x) (closure Ω) :=
    contDiffOn_const.add (hv.of_le (by norm_num))
  have hweight : ContDiffOn ℝ 1 (fun x => (1 + v x) ^ (-P.β)) (closure Ω) :=
    hbase.rpow_const_of_ne (fun x hx => ne_of_gt (by linarith [hvp x hx]))
  exact hpow.smul (hweight.smul (gradC_contDiffOn hΩ hv))

/-- The closure flux equals the original flux at interior points. -/
lemma fluxC_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    fluxC Ω P u v x = u x ^ P.m • signalField P v x := by
  unfold fluxC signalField
  rw [gradC_eq_gradient hΩ hx]

/-- The Neumann condition on the signal makes the closure flux tangential. -/
lemma fluxC_tangent {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ u v : EuclideanSpace ℝ (Fin n) → ℝ} (P : Parameters)
    (hbc : NeumannBC Ω φ v) :
    ∀ x ∈ frontier Ω, inner ℝ (fluxC Ω P u v x) (gradient φ x) = 0 := by
  intro x hx
  rw [fluxC, real_inner_smul_left, real_inner_smul_left, gradC,
    InnerProductSpace.toDual_symm_apply]
  rw [show fderivWithin ℝ v (closure Ω) x (gradient φ x) = 0 from hbc x hx]
  simp only [mul_zero]

/-- The original chemotactic divergence is integrable when its closure flux is C¹. -/
lemma flux_divergence_integrableOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiffOn ℝ 1 (fluxC Ω P u v) (closure Ω)) :
    IntegrableOn (divergence (fun y => u y ^ P.m • signalField P v y)) Ω :=
  (divergence_integrableOn hΩ hF).congr_fun
    (fun _ hx => divergence_eq_of_eqOn hΩ (fun _ hy => fluxC_eq hΩ hy) hx)
    hΩ.isOpen.measurableSet

/-- The original chemotactic flux has zero integral divergence. -/
lemma flux_integral_divergence_eq_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiffOn ℝ 1 (fluxC Ω P u v) (closure Ω))
    (hbc : NeumannBC Ω φ v) :
    (∫ x in Ω, divergence (fun y => u y ^ P.m • signalField P v y) x) = 0 := by
  have hz : (∫ x in Ω, divergence (fluxC Ω P u v) x) = 0 :=
    integral_divergence_eq_zero hΩ hF (fluxC_tangent P hbc)
  have he : (∫ x in Ω, divergence (fluxC Ω P u v) x) =
      (∫ x in Ω, divergence (fun y => u y ^ P.m • signalField P v y) x) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet
      (fun x hx => divergence_eq_of_eqOn hΩ (fun _ hy => fluxC_eq hΩ hy) hx)
  exact he.symm.trans hz

/-- The logistic reaction is continuous wherever the density is continuous. -/
lemma reaction_continuousOn {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (P : Parameters) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u s) :
    ContinuousOn (fun x => u x * (P.a - P.b * u x ^ P.α)) s := by
  have hp : ContinuousOn (fun x => u x ^ P.α) s :=
    hu.rpow_const (fun _ _ => Or.inr P.α_pos.le)
  exact hu.mul (continuousOn_const.sub (continuousOn_const.mul hp))

/-- The logistic reaction is bounded below using an upper bound for the density. -/
lemma logistic_lower_bound (P : Parameters) {z M : ℝ}
    (hz : 0 ≤ z) (hzM : z ≤ M) :
    -(P.b * M ^ (1 + P.α)) ≤ z * (P.a - P.b * z ^ P.α) := by
  have hp : z ^ (1 + P.α) ≤ M ^ (1 + P.α) :=
    Real.rpow_le_rpow hz hzM (by linarith [P.α_pos])
  have he : z ^ (1 + P.α) = z * z ^ P.α :=
    Real.rpow_one_add' hz (by linarith [P.α_pos])
  have hb := mul_le_mul_of_nonneg_left hp P.b_nonneg
  have ha := mul_nonneg hz P.a_nonneg
  rw [he] at hb
  nlinarith

/-- The divergence product rule with an explicitly supplied scalar derivative. -/
lemma divergence_smul_of_hasFDerivAt {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {a' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (ha : HasFDerivAt a a' x)
    (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => a y • F y) x = a x * divergence F x + a' (F x) := by
  have hd : fderiv ℝ (fun y => a y • F y) x =
      a x • fderiv ℝ F x + a'.smulRight (F x) :=
    (ha.smul hF.hasFDerivAt).fderiv
  have hs : (∑ i : Fin n, a' (EuclideanSpace.single i (1 : ℝ)) * F x i) =
      a' (F x) := by
    calc
      _ = inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm a')
          (F x) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.inner_apply, dual_coord, EuclideanSpace.basisFun_apply]
      _ = _ := InnerProductSpace.toDual_symm_apply
  have hi : ∀ i : Fin n,
      (fderiv ℝ (fun y => a y • F y) x (EuclideanSpace.single i (1 : ℝ))) i =
        a x * (fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))) i +
          a' (EuclideanSpace.single i (1 : ℝ)) * F x i := by
    intro i
    simp [hd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  unfold divergence
  simp only [hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]

/-- The ordinary gradient is differentiable at interior points. -/
lemma gradient_differentiableAt_on {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : DifferentiableAt ℝ (gradient w) x := by
  have hg := ((gradC_contDiffOn hΩ hw).contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)
  apply hg.congr_of_eventuallyEq
  filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
  exact (gradC_eq_gradient hΩ hy).symm

/-- The divergence of the ordinary gradient equals the Laplacian in the interior. -/
lemma divergence_gradient_eq_laplacian {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : divergence (gradient w) x = Δ w x := by
  calc
    _ = divergence (gradC Ω w) x :=
      divergence_eq_of_eqOn hΩ (fun y hy => (gradC_eq_gradient hΩ hy).symm) hx
    _ = lapC Ω w x := by
      simp only [divergence, lapC, fderivWithin_of_mem_nhds (closure_nhds hΩ hx),
        EuclideanSpace.basisFun_apply]
    _ = _ := lapC_eq hΩ hw hx

/-- The signal field is differentiable wherever its scalar base is nonzero. -/
lemma signalField_differentiableAt {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    (hv : ContDiffOn ℝ 2 v (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hbase : 1 + v x ≠ 0) :
    DifferentiableAt ℝ (signalField P v) x := by
  have hdv := ((hv.contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)).hasFDerivAt
  have ha : HasFDerivAt (fun y => (1 + v y) ^ (-P.β))
      ((-P.β * (1 + v x) ^ (-P.β - 1)) • fderiv ℝ v x) x :=
    (hdv.const_add 1).rpow_const (Or.inl hbase)
  exact (ha.smul (gradient_differentiableAt_on hΩ hv hx).hasFDerivAt).differentiableAt

/-- The signal-field product rule before substituting the elliptic equation. -/
lemma signalField_divergence_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    (hv : ContDiffOn ℝ 2 v (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hbase : 1 + v x ≠ 0) :
    divergence (signalField P v) x =
      (1 + v x) ^ (-P.β) * Δ v x -
        P.β * (1 + v x) ^ (-P.β - 1) * ‖gradient v x‖ ^ 2 := by
  have hdv := ((hv.contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)).hasFDerivAt
  have ha : HasFDerivAt (fun y => (1 + v y) ^ (-P.β))
      ((-P.β * (1 + v x) ^ (-P.β - 1)) • fderiv ℝ v x) x :=
    (hdv.const_add 1).rpow_const (Or.inl hbase)
  change divergence (fun y => (1 + v y) ^ (-P.β) • gradient v y) x = _
  rw [divergence_smul_of_hasFDerivAt ha (gradient_differentiableAt_on hΩ hv hx),
    divergence_gradient_eq_laplacian hΩ hv hx]
  change (1 + v x) ^ (-P.β) * Δ v x +
    (-P.β * (1 + v x) ^ (-P.β - 1)) * fderiv ℝ v x (gradient v x) = _
  rw [← inner_gradient_eq_fderiv, real_inner_self_eq_norm_sq]
  ring

/-- The pointwise parabolic equation with the chemotactic divergence expanded. -/
theorem IsSolution.equation_expanded {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {P : Parameters} {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : IsSolution Ω φ P T u₀ u v)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hv : ∀ x ∈ Ω, 0 ≤ v t x) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) :
    deriv (fun s => u s x) t = Δ (u t) x
      - P.χ * (P.m * u t x ^ (P.m - 1) *
          inner ℝ (signalField P (v t) x) (gradient (u t) x)
        + signalDivergence P (u t) (v t) x * u t x ^ P.m)
      + u t x * (P.a - P.b * u t x ^ P.α) := by
  have hux : 0 < u t x :=
    h.pos t ⟨ht.1.le, ht.2⟩ x (subset_closure hx)
  have hbase : 1 + v t x ≠ 0 := ne_of_gt (by linarith [hv x hx])
  have hdu := ((h.contDiffOn t ht).contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)
  have hpow : HasFDerivAt (fun y => u t y ^ P.m)
      ((P.m * u t x ^ (P.m - 1)) • fderiv ℝ (u t) x) x :=
    hdu.hasFDerivAt.rpow_const (Or.inl hux.ne')
  have hdiv := divergence_smul_of_hasFDerivAt hpow
    (signalField_differentiableAt (P := P) hΩ (h.signal t ht).contDiffOn hx hbase)
  have hs : divergence (signalField P (v t)) x =
      signalDivergence P (u t) (v t) x := by
    rw [signalField_divergence_eq (P := P) hΩ (h.signal t ht).contDiffOn hx hbase]
    have he := (h.signal t ht).equation x hx
    have hl : Δ (v t) x = P.μ * v t x - P.ν * u t x ^ P.γ := by
      linarith
    rw [signalDivergence, hl]
  have hg : fderiv ℝ (u t) x (signalField P (v t) x) =
      inner ℝ (signalField P (v t) x) (gradient (u t) x) := by
    rw [← inner_gradient_eq_fderiv, real_inner_comm]
  rw [h.equation t ht x hx, hdiv, hs]
  change Δ (u t) x - P.χ *
    (u t x ^ P.m * signalDivergence P (u t) (v t) x +
      (P.m * u t x ^ (P.m - 1)) * fderiv ℝ (u t) x (signalField P (v t) x)) +
    u t x * (P.a - P.b * u t x ^ P.α) = _
  rw [hg]
  ring

section MassTime

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : Parameters} {T : ℝ}
  {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Each spatial slice of a solution is continuous on the closure of the domain. -/
lemma IsSolution.slice_continuousOn (h : IsSolution Ω φ P T u₀ u v)
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContinuousOn (u t) (closure Ω) :=
  h.continuousOn.comp (Continuous.prodMk_right t).continuousOn
    (fun _ hx => ⟨ht, hx⟩)

/-- Each interior-time slice of the time derivative is continuous on the closure. -/
lemma IsSolution.timeDeriv_continuousOn (h : IsSolution Ω φ P T u₀ u v)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContinuousOn (fun x => deriv (fun s => u s x) t) (closure Ω) :=
  h.continuousOn_deriv.comp (Continuous.prodMk_right t).continuousOn
    (fun _ hx => ⟨ht, hx⟩)

/-- The mass derivative is the integral of the pointwise time derivative. -/
lemma IsSolution.mass_hasDerivAt_raw
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (h : IsSolution Ω φ P T u₀ u v) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => (∫ x in Ω, u s x))
      (∫ x in Ω, deriv (fun s => u s x) t) t := by
  have hmeas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hsub : Icc (t / 2) ((t + T) / 2) ⊆ Ioo 0 T := by
    intro s hs
    constructor
    · linarith [ht.1, hs.1]
    · linarith [ht.2, hs.2]
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod hΩ.isBounded.isCompact_closure).exists_bound_of_continuousOn
      (h.continuousOn_deriv.mono (prod_mono hsub le_rfl))
  exact
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict Ω) (F := fun s x => u s x)
      (F' := fun s x => deriv (fun r => u r x) s)
      (x₀ := t) (s := Ioo (t / 2) ((t + T) / 2)) (bound := fun _ => C)
      (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
      (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact (integrableOn_of_closure_continuous hΩ
          (h.slice_continuousOn ⟨hs.1.le, hs.2⟩)).aestronglyMeasurable)
      (integrableOn_of_closure_continuous hΩ
        (h.slice_continuousOn ⟨ht.1.le, ht.2⟩))
      (integrableOn_of_closure_continuous hΩ
        (h.timeDeriv_continuousOn ht)).aestronglyMeasurable
      (ae_restrict_of_forall_mem hmeas fun x hx s hs =>
        hC (s, x) ⟨Ioo_subset_Icc_self hs, subset_closure hx⟩)
      (integrableOn_const hΩ.isBounded.measure_lt_top.ne)
      (ae_restrict_of_forall_mem hmeas fun x hx s hs =>
        (h.differentiableAt s (hsub (Ioo_subset_Icc_self hs))
          x (subset_closure hx)).hasDerivAt)).2

/-- A uniform spatial upper bound gives continuity of the mass, including at time zero. -/
lemma IsSolution.mass_continuousOn_of_bound
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (h : IsSolution Ω φ P T u₀ u v) {M : ℝ}
    (hM : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M) :
    ContinuousOn (fun t => (∫ x in Ω, u t x)) (Ico 0 T) := by
  refine continuousOn_of_dominated (μ := volume.restrict Ω)
    (F := fun t x => u t x) (bound := fun _ => M) ?_ ?_ ?_ ?_
  · intro t ht
    exact (integrableOn_of_closure_continuous hΩ
      (h.slice_continuousOn ht)).aestronglyMeasurable
  · intro t ht
    refine ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_pos (h.pos t ht x (subset_closure hx))]
    exact hM t ht x (subset_closure hx)
  · exact integrableOn_const hΩ.isBounded.measure_lt_top.ne
  · refine ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun x hx => ?_
    exact h.continuousOn.comp (Continuous.prodMk_left x).continuousOn
      (fun _ ht => ⟨ht, subset_closure hx⟩)

/-- A lower derivative bound yields a bound from the initial value. -/
lemma lower_bound_of_hasDerivAt {f g : ℝ → ℝ} {T C t : ℝ}
    (hf : ContinuousOn f (Ico 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (g s) s)
    (hl : ∀ s ∈ Ioo 0 T, -C ≤ g s) (ht : t ∈ Ico 0 T) :
    f 0 - C * t ≤ f t := by
  have hI : Icc 0 t ⊆ Ico 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hJ : interior (Icc 0 t) ⊆ Ioo 0 T := by
    rw [interior_Icc]
    intro s hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hbound :=
    (convex_Icc (0 : ℝ) t).mul_sub_le_image_sub_of_le_deriv
      (C := -C) (hf.mono hI)
      (fun s hs => (hd s (hJ hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hd s (hJ hs)).deriv]
        exact hl s (hJ hs))
      0 ⟨le_rfl, ht.1⟩ t ⟨ht.1, le_rfl⟩ ht.1
  simp only [sub_zero, neg_mul] at hbound
  linarith

end MassTime

section MassBalance

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : Parameters} {T : ℝ}
  {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

/-- The derivative of the mass is the integral of the logistic reaction. -/
lemma IsSolution.mass_hasDerivAt (hΩ : IsSmoothBoundedDomain Ω φ)
    (h : IsSolution Ω φ P T u₀ u v) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hv : ∀ x ∈ closure Ω, 0 ≤ v t x) :
    HasDerivAt (fun s => (∫ x in Ω, u s x))
      (∫ x in Ω, u t x * (P.a - P.b * u t x ^ P.α)) t := by
  have hu := h.contDiffOn t ht
  have hF := fluxC_contDiffOn (P := P) hΩ (hu.of_le (by norm_num))
    (h.signal t ht).contDiffOn (h.pos t ⟨ht.1.le, ht.2⟩) hv
  have hIu := laplacian_integrableOn hΩ hu
  have hIF := flux_divergence_integrableOn hΩ hF
  have hIR := integrableOn_of_closure_continuous hΩ
    (reaction_continuousOn P hu.continuousOn)
  refine (IsSolution.mass_hasDerivAt_raw hΩ h ht).congr_deriv ?_
  calc
    (∫ x in Ω, deriv (fun s => u s x) t) =
        (∫ x in Ω, Δ (u t) x -
          P.χ * divergence (fun y => u t y ^ P.m • signalField P (v t) y) x +
          u t x * (P.a - P.b * u t x ^ P.α)) :=
      setIntegral_congr_fun hΩ.isOpen.measurableSet
        (fun x hx => h.equation t ht x hx)
    _ = (∫ x in Ω, u t x * (P.a - P.b * u t x ^ P.α)) := by
      have hsub : IntegrableOn (fun x => Δ (u t) x -
          P.χ * divergence (fun y => u t y ^ P.m • signalField P (v t) y) x) Ω :=
        hIu.sub (hIF.const_mul P.χ)
      rw [integral_add hsub hIR,
        integral_sub hIu (hIF.const_mul P.χ), integral_const_mul,
        neumann_integral_laplacian_eq_zero hΩ hu (h.neumann t ht),
        flux_integral_divergence_eq_zero hΩ hF (h.signal t ht).neumann]
      ring

/-- A spatial upper bound gives a lower bound for the total reaction. -/
lemma IsSolution.reaction_integral_ge (hΩ : IsSmoothBoundedDomain Ω φ)
    (h : IsSolution Ω φ P T u₀ u v) {M t : ℝ} (ht : t ∈ Ico 0 T)
    (hM : ∀ x ∈ closure Ω, u t x ≤ M) :
    -(P.b * M ^ (1 + P.α) * volume.real Ω) ≤
      (∫ x in Ω, u t x * (P.a - P.b * u t x ^ P.α)) := by
  have hIR := integrableOn_of_closure_continuous hΩ
    (reaction_continuousOn P (h.slice_continuousOn ht))
  have hbound := setIntegral_ge_of_const_le_real hΩ.isOpen.measurableSet
    hΩ.isBounded.measure_lt_top.ne
    (fun x hx => logistic_lower_bound P
      (h.pos t ht x (subset_closure hx)).le (hM x (subset_closure hx))) hIR
  simpa only [neg_mul] using hbound

end MassBalance

/-- A uniform density upper bound controls the total mass lost to logistic damping. -/
theorem IsSolution.mass_ge {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {P : Parameters} {T M : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : IsSolution Ω φ P T u₀ u v)
    (hv : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω, 0 ≤ v t x)
    (hM : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M) :
    ∀ t ∈ Ico 0 T, (∫ x in Ω, u₀ x) -
      P.b * M ^ (1 + P.α) * volume.real Ω * t ≤ (∫ x in Ω, u t x) := by
  intro t ht
  have hzero : (∫ x in Ω, u 0 x) = (∫ x in Ω, u₀ x) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet
      (fun x hx => h.initial x (subset_closure hx))
  have hbound := lower_bound_of_hasDerivAt
    (C := P.b * M ^ (1 + P.α) * volume.real Ω)
    (IsSolution.mass_continuousOn_of_bound hΩ h hM)
    (fun s hs => IsSolution.mass_hasDerivAt hΩ h hs (hv s hs))
    (fun s hs => IsSolution.reaction_integral_ge hΩ h ⟨hs.1.le, hs.2⟩
      (hM s ⟨hs.1.le, hs.2⟩)) ht
  rw [hzero] at hbound
  exact hbound

end ShenWork.HigherDim
