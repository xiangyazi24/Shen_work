/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.DomainGeometry

/-!
# A strict barrier and an upper bound that is linear in time

`lt_of_strict_barrier` is a comparison principle on a smooth bounded domain.  The barrier
must have a larger outward derivative than the solution at the boundary, and it must grow
strictly faster at every first interior contact.  The second theorem uses the barrier
`g + ε + δ + L t + κ φ`, where `φ` is the defining function of the domain, and proves
`u ≤ g + ε + L t`.  At a first contact `u ≤ M` holds on the whole domain, so bounds that
need `u ≤ M` can be used there.
-/

namespace ShenWork.HigherDim

open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff

/-- A nonpositive terminal value yields a first zero, possibly at the terminal time. -/
private lemma first_contact {n : ℕ} {τ : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hτ : 0 < τ)
    (hK : IsCompact K) (hf : ContinuousOn f (Icc 0 τ ×ˢ K))
    (hinit : ∀ y ∈ K, 0 < f (0, y))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ K) (hend : f (τ, x₀) ≤ 0) :
    ∃ t ∈ Ioc 0 τ, ∃ x ∈ K, f (t, x) = 0 ∧
      ∀ s ∈ Icc 0 t, ∀ y ∈ K, 0 ≤ f (s, y) := by
  have hcross (T : ℝ) (hT : T ∈ Icc 0 τ) (y : EuclideanSpace ℝ (Fin n))
      (hy : y ∈ K) (hneg : f (T, y) < 0) :
      ∃ s ∈ Icc 0 T, f (s, y) = 0 ∧ s < T := by
    have hpath : Continuous (fun s : ℝ => (s, y)) :=
      continuous_id.prodMk continuous_const
    have hcont : ContinuousOn (fun s : ℝ => f (s, y)) (Icc 0 T) :=
      hf.comp' hpath.continuousOn
        (fun s hs => ⟨⟨hs.1, hs.2.trans hT.2⟩, hy⟩)
    have hz : (0 : ℝ) ∈ Icc (f (T, y)) (f (0, y)) :=
      ⟨hneg.le, (hinit y hy).le⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hT.1 hcont hz
    refine ⟨s, hs, hs0, lt_of_le_of_ne hs.2 ?_⟩
    intro he
    subst s
    linarith
  have hcont : ContinuousOn (fun s : ℝ => f (s, x₀)) (Icc 0 τ) :=
    hf.comp' (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, hx₀⟩)
  obtain ⟨s₀, hs₀, hz₀⟩ :=
    intermediate_value_Icc' hτ.le hcont ⟨hend, (hinit x₀ hx₀).le⟩
  let C := (Icc 0 τ ×ˢ K) ∩ f ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed C :=
    hf.preimage_isClosed_of_isClosed (isClosed_Icc.prod hK.isClosed) isClosed_singleton
  have hcompact : IsCompact C :=
    (isCompact_Icc.prod hK).of_isClosed_subset hclosed inter_subset_left
  have hC : (s₀, x₀) ∈ C := ⟨⟨hs₀, hx₀⟩, hz₀⟩
  obtain ⟨⟨t, x⟩, htx, hmin⟩ :=
    hcompact.exists_isMinOn ⟨(s₀, x₀), hC⟩ continuous_fst.continuousOn
  have ht : t ∈ Icc 0 τ := htx.1.1
  have hx : x ∈ K := htx.1.2
  have hzero : f (t, x) = 0 := htx.2
  have ht0 : 0 < t := by
    by_contra h
    have ht' : t = 0 := by linarith [ht.1]
    subst t
    linarith [hinit x hx]
  refine ⟨t, ⟨ht0, ht.2⟩, x, hx, hzero, ?_⟩
  intro s hs y hy
  by_contra h
  have hneg : f (s, y) < 0 := lt_of_not_ge h
  obtain ⟨r, hr, hr0, hrs⟩ := hcross s ⟨hs.1, hs.2.trans ht.2⟩ y hy hneg
  have hrC : (r, y) ∈ C := ⟨⟨⟨hr.1, hr.2.trans (hs.2.trans ht.2)⟩, hy⟩, hr0⟩
  have hle : t ≤ r := (isMinOn_iff.1 hmin) _ hrC
  linarith [hs.2]

/-- A strict supersolution with a strict outward derivative stays above the solution. -/
theorem lt_of_strict_barrier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ) {T : ℝ}
    {u w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (huc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (Icc 0 T ×ˢ closure Ω))
    (hwc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => w q.1 q.2)
      (Icc 0 T ×ˢ closure Ω))
    (hus : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (u t) (closure Ω))
    (hws : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (w t) (closure Ω))
    (hut : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s => u s x) t)
    (hwt : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s => w s x) t)
    (hinit : ∀ x ∈ closure Ω, u 0 x < w 0 x)
    (hbdry : ∀ t ∈ Ioc 0 T, ∀ x ∈ frontier Ω,
      fderivWithin ℝ (u t) (closure Ω) x (gradient φ x)
        < fderivWithin ℝ (w t) (closure Ω) x (gradient φ x))
    (hcontact : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, (∀ y ∈ closure Ω, u t y ≤ w t y) →
      u t x = w t x → gradient (u t) x = gradient (w t) x → Δ (u t) x ≤ Δ (w t) x →
      deriv (fun s => u s x) t < deriv (fun s => w s x) t) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x < w t x := by
  intro t ht x hx
  by_contra hbad
  have ht0 : 0 < t := by
    by_contra h
    have heq : t = 0 := by linarith [ht.1]
    subst t
    exact hbad (hinit x hx)
  have hc : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => w q.1 q.2 - u q.1 q.2)
      (Icc 0 t ×ˢ closure Ω) :=
    (hwc.sub huc).mono (fun q hq => ⟨⟨hq.1.1, hq.1.2.trans ht.2⟩, hq.2⟩)
  have hend : w t x - u t x ≤ 0 := by linarith
  obtain ⟨s, hs, z, hz, hzero, hprev⟩ :=
    first_contact ht0 hΩ.isBounded.isCompact_closure hc
      (fun y hy => sub_pos.mpr (hinit y hy)) hx hend
  have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hnonneg : ∀ y ∈ closure Ω, u s y ≤ w s y := by
    intro y hy
    have := hprev s ⟨hs.1.le, le_rfl⟩ y hy
    linarith
  have heq : u s z = w s z := by linarith
  have hmin : ∀ y ∈ closure Ω, w s z - u s z ≤ w s y - u s y := by
    intro y hy
    linarith [hnonneg y hy]
  by_cases hin : z ∈ Ω
  · have hn : closure Ω ∈ 𝓝 z :=
      mem_of_superset (hΩ.isOpen.mem_nhds hin) subset_closure
    have hu := (hus s hsT).contDiffAt hn
    have hw := (hws s hsT).contDiffAt hn
    have hm : IsLocalMin (w s - u s) z := by
      filter_upwards [hn] with y hy using hmin y hy
    have hd : fderiv ℝ (w s) z - fderiv ℝ (u s) z = 0 :=
      hm.hasFDerivAt_eq_zero
        ((hw.differentiableAt (by norm_num)).hasFDerivAt.sub
          (hu.differentiableAt (by norm_num)).hasFDerivAt)
    have hgrad : gradient (u s) z = gradient (w s) z := by
      unfold gradient
      rw [sub_eq_zero.mp hd]
    have hΔ : Δ (u s) z ≤ Δ (w s) z := by
      have h : 0 ≤ Δ (w s - u s) z := laplacian_nonneg_of_isLocalMin (hw.sub hu) hm
      rw [hw.laplacian_sub hu] at h
      linarith
    have htime : deriv (fun r => w r z) s - deriv (fun r => u r z) s ≤ 0 :=
      deriv_nonpos_of_left_min hs.1
        ((hwt s hsT z hin).hasDerivAt.sub (hut s hsT z hin).hasDerivAt)
        (fun r hr => by
          change w s z - u s z ≤ w r z - u r z
          linarith [hprev r hr z hz])
    linarith [hcontact s hsT z hin hnonneg heq hgrad hΔ]
  · have hdu := ((hus s hsT z hz).differentiableWithinAt
      (by norm_num)).hasFDerivWithinAt
    have hdw := ((hws s hsT z hz).differentiableWithinAt
      (by norm_num)).hasFDerivWithinAt
    have hb := boundary_deriv_nonpos hΩ hz hin (hdw.sub hdu) hmin
    have hfr : z ∈ frontier Ω := by
      rw [hΩ.isOpen.frontier_eq]
      exact ⟨hz, hin⟩
    change fderivWithin ℝ (w s) (closure Ω) z (gradient φ z) -
      fderivWithin ℝ (u s) (closure Ω) z (gradient φ z) ≤ 0 at hb
    linarith [hbdry s hsT z hfr]

/-- The within derivative agrees with the global derivative in the normal direction. -/
lemma normal_fderivWithin_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω) (hf : DifferentiableAt ℝ f x) :
    fderivWithin ℝ f (closure Ω) x (gradient φ x) =
      fderiv ℝ f x (gradient φ x) := by
  rw [hf.fderivWithin (uniqueDiffOn_closure hΩ x hx)]

/-- The gradient and Fréchet derivative have the same norm. -/
lemma norm_gradient_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- Compactness gives all three bounds needed for the small spatial perturbation. -/
lemma exists_barrier_geometry {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ P H J : ℝ, 0 ≤ P ∧ 0 ≤ H ∧ 0 ≤ J ∧
      ∀ x ∈ closure Ω, |φ x| ≤ P ∧ ‖gradient φ x‖ ≤ H ∧ |Δ φ x| ≤ J := by
  have hc := hΩ.isBounded.isCompact_closure
  have hG : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hΩ.smooth.continuous_fderiv (by simp))
  have hΔ : Continuous (Δ φ) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have h2 := ContDiff.continuous_iteratedFDeriv (m := 2) le_rfl
      (contDiff_infty.1 hΩ.smooth 2)
    exact continuous_finsetSum _ (fun i _ => h2.eval_const _)
  obtain ⟨P, hP⟩ := hc.exists_bound_of_continuousOn hΩ.smooth.continuous.continuousOn
  obtain ⟨H, hH⟩ := hc.exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨J, hJ⟩ := hc.exists_bound_of_continuousOn hΔ.continuousOn
  refine ⟨|P|, |H|, |J|, abs_nonneg _, abs_nonneg _, abs_nonneg _, ?_⟩
  intro x hx
  exact ⟨(hP x hx).trans (le_abs_self P),
    (hH x hx).trans (le_abs_self H), (hJ x hx).trans (le_abs_self J)⟩

/-- Adding a constant and a multiple of the defining function changes the gradient linearly. -/
lemma barrier_gradient {n : ℕ} {g φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x)
    (hφ : DifferentiableAt ℝ φ x) (c κ : ℝ) :
    gradient (fun y => (g y + c) + κ * φ y) x = gradient g x + κ • gradient φ x := by
  have hd := (hg.hasFDerivAt.add_const c).add (hφ.hasFDerivAt.const_mul κ)
  have he : fderiv ℝ (fun y => (g y + c) + κ * φ y) x =
      fderiv ℝ g x + κ • fderiv ℝ φ x := hd.fderiv
  simp only [gradient, he, map_add, map_smul]

/-- The Laplacian of the spatial barrier is the corresponding linear combination. -/
lemma barrier_laplacian {n : ℕ} {g φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g x)
    (hφ : ContDiffAt ℝ 2 φ x) (c κ : ℝ) :
    Δ (fun y => (g y + c) + κ * φ y) x = (Δ g x) + κ * Δ φ x := by
  have hfun : (fun y => (g y + c) + κ * φ y) =
      (g + fun _ : EuclideanSpace ℝ (Fin n) => c) + κ • φ := by
    funext y
    simp
  rw [hfun]
  have hc : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) => c) x := contDiffAt_const
  have hκ : ContDiffAt ℝ 2 (κ • φ) x := hφ.const_smul κ
  have hgc : ContDiffAt ℝ 2 (g + fun _ : EuclideanSpace ℝ (Fin n) => c) x := hg.add hc
  rw [hgc.laplacian_add hκ, hg.laplacian_add hc, laplacian_smul κ hφ]
  simp only [laplacian_const, Pi.zero_apply, add_zero, smul_eq_mul]

/-- A positive defining-function perturbation has strictly positive outward derivative. -/
lemma barrier_normal_pos {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier Ω) (hg : DifferentiableAt ℝ g x) (hgn : fderiv ℝ g x = 0)
    (c : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    0 < fderivWithin ℝ (fun y => (g y + c) + κ * φ y)
      (closure Ω) x (gradient φ x) := by
  have hfr : x ∈ closure Ω \ Ω := by rwa [← hΩ.isOpen.frontier_eq]
  have hφ := (hΩ.smooth.differentiable (by simp)) x
  have hd := (hg.hasFDerivAt.add_const c).add (hφ.hasFDerivAt.const_mul κ)
  have he : fderiv ℝ (fun y => (g y + c) + κ * φ y) x =
      fderiv ℝ g x + κ • fderiv ℝ φ x := hd.fderiv
  have hdiff : DifferentiableAt ℝ (fun y => (g y + c) + κ * φ y) x := hd.differentiableAt
  rw [normal_fderivWithin_eq hΩ hfr.1 hdiff, he, hgn]
  simp only [zero_add, ContinuousLinearMap.smul_apply, smul_eq_mul, fderiv_gradient_self]
  exact mul_pos hκ (pow_pos (norm_pos_iff.2
    (hΩ.gradient_ne_zero x (phi_eq_zero hΩ hfr.1 hfr.2))) 2)

/-- A nonpositive power controls the weighted derivative, including at a zero of the base. -/
lemma rpow_weighted_le {m A z v ε R : ℝ} (hm : m ≤ 1) (hA : 0 ≤ A)
    (hz : 0 ≤ z) (hzv : z ≤ v) (hε : 0 < ε) (hεv : ε ≤ v) (hR : 0 ≤ R) :
    v ^ (m - 1) * (A * z ^ (1 - m) + R) ≤ A + ε ^ (m - 1) * R := by
  have hv : 0 < v := hε.trans_le hεv
  have hvp : 0 ≤ v ^ (m - 1) := Real.rpow_nonneg hv.le _
  have hzpow := Real.rpow_le_rpow hz hzv (show 0 ≤ 1 - m by linarith)
  have hcancel : v ^ (m - 1) * v ^ (1 - m) = 1 := by
    rw [← Real.rpow_add hv, show (m - 1) + (1 - m) = 0 by ring, Real.rpow_zero]
  have hbase := mul_le_mul_of_nonneg_left hzpow hvp
  rw [hcancel] at hbase
  have hmain := mul_le_mul_of_nonneg_left hbase hA
  have hneg := Real.rpow_le_rpow_of_nonpos hε hεv (show m - 1 ≤ 0 by linarith)
  have herr := mul_le_mul_of_nonneg_right hneg hR
  nlinarith only [hmain, herr]

/-- Scalar drift and reaction are bounded uniformly at a positive barrier contact. -/
lemma nonlinear_contact_bound {χ m a b α A K M ε z v R p d : ℝ}
    (hχ : 0 ≤ χ) (hm : 0 ≤ m) (hm1 : m ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hε : 0 < ε) (hz : 0 ≤ z) (hzv : z ≤ v)
    (hεv : ε ≤ v) (hvM : v ≤ M) (hR : 0 ≤ R)
    (hp : |p| ≤ K * (A * z ^ (1 - m) + R)) (hd : |d| ≤ K) :
    -χ * (m * v ^ (m - 1) * p + d * v ^ m) + v * (a - b * v ^ α) ≤
      χ * K * (m * A + M ^ m) + a * M + χ * m * ε ^ (m - 1) * K * R := by
  have hv : 0 < v := hε.trans_le hεv
  have hvp : 0 ≤ v ^ (m - 1) := Real.rpow_nonneg hv.le _
  have hvm : 0 ≤ v ^ m := Real.rpow_nonneg hv.le _
  have hweighted := rpow_weighted_le hm1 hA hz hzv hε hεv hR
  have hpneg : -p ≤ K * (A * z ^ (1 - m) + R) := (neg_le_abs p).trans hp
  have hdneg : -d ≤ K := (neg_le_abs d).trans hd
  have hpbound := mul_le_mul_of_nonneg_left hpneg (mul_nonneg hm hvp)
  have hwbound := mul_le_mul_of_nonneg_left hweighted (mul_nonneg hm hK)
  have hdbound := mul_le_mul_of_nonneg_right hdneg hvm
  have hmpow := Real.rpow_le_rpow hv.le hvM hm
  have hMbound := mul_le_mul_of_nonneg_left hmpow hK
  have htransport :
      -(m * v ^ (m - 1) * p + d * v ^ m) ≤
        K * (m * A + M ^ m) + m * ε ^ (m - 1) * K * R := by
    nlinarith only [hpbound, hwbound, hdbound, hMbound]
  have hchi := mul_le_mul_of_nonneg_left htransport hχ
  have hkill : 0 ≤ v * b * v ^ α :=
    mul_nonneg (mul_nonneg hv.le hb) (Real.rpow_nonneg hv.le _)
  have hlinear := mul_le_mul_of_nonneg_left hvM ha
  nlinarith only [hchi, hkill, hlinear]

/-- One positive coefficient can make two nonnegative errors arbitrarily small. -/
lemma exists_small_positive {P C δ η : ℝ}
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ * P < δ ∧ κ * C < η := by
  let κ := min (δ / (P + 1)) (η / (C + 1))
  have hκ : 0 < κ := lt_min (div_pos hδ (by linarith)) (div_pos hη (by linarith))
  have h₁ : κ * (P + 1) ≤ δ :=
    (le_div_iff₀ (by linarith : 0 < P + 1)).mp (min_le_left _ _)
  have h₂ : κ * (C + 1) ≤ η :=
    (le_div_iff₀ (by linarith : 0 < C + 1)).mp (min_le_right _ _)
  exact ⟨κ, hκ, by nlinarith, by nlinarith⟩

/-- Strict upper bounds with all sufficiently small positive errors imply a weak bound. -/
lemma le_of_small_error {p q : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → p < q + δ) : p ≤ q := by
  by_contra hn
  have hp : 0 < p - q := sub_pos.mpr (lt_of_not_ge hn)
  have hδ : 0 < min 1 ((p - q) / 2) := lt_min zero_lt_one (by linarith)
  have h₁ := h _ hδ (min_le_left _ _)
  have h₂ := min_le_right (1 : ℝ) ((p - q) / 2)
  linarith

/-- A positive solution stays below its initial profile plus the prescribed linear growth. -/
theorem le_initial_add_linear {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {χ m a b α A B K L M T ε : ℝ} (hχ : 0 ≤ χ) (hm : 0 < m) (hm1 : m < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : B + χ * K * (m * A + M ^ m) + a * M < L) (hLT : L * T ≤ 1)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hgA : ∀ x, ‖fderiv ℝ g x‖ ≤ A * g x ^ (1 - m)) (hgB : ∀ x ∈ Ω, Δ g x ≤ B)
    (hgM : ∀ x ∈ closure Ω, g x + 3 ≤ M) (hgn : ∀ x ∈ frontier Ω, fderiv ℝ g x = 0)
    {u D : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (huc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (Ico 0 T ×ˢ closure Ω))
    (hinit : ∀ x ∈ closure Ω, u 0 x = g x + ε)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 < u t x)
    (hus : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (u t) (closure Ω))
    (hut : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s => u s x) t)
    (hun : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t))
    (hGD : ∀ t ∈ Ioo 0 T, (∀ y ∈ closure Ω, u t y ≤ M) →
      ∀ x ∈ Ω, ‖G t x‖ ≤ K ∧ |D t x| ≤ K)
    (heq : ∀ t ∈ Ioo 0 T, (∀ y ∈ closure Ω, u t y ≤ M) → ∀ x ∈ Ω,
      deriv (fun s => u s x) t = Δ (u t) x
        - χ * (m * u t x ^ (m - 1) * inner ℝ (G t x) (gradient (u t) x) +
          D t x * u t x ^ m) + u t x * (a - b * u t x ^ α)) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ g x + ε + L * t := by
  intro t ht x hx
  have hM : 0 ≤ M := by
    have hu0 := hpos 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩ x hx
    rw [hinit x hx] at hu0
    linarith [hgM x hx]
  let R := B + χ * K * (m * A + M ^ m) + a * M
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg
      (add_nonneg hB (mul_nonneg (mul_nonneg hχ hK)
        (add_nonneg (mul_nonneg hm.le hA) (Real.rpow_nonneg hM m))))
      (mul_nonneg ha hM)
  have hL0 : 0 < L := hR.trans_lt hL
  have hφ2 : ContDiff ℝ 2 φ := contDiff_infty.1 hΩ.smooth 2
  have hgd := hg.differentiable (by norm_num)
  have hφd := hφ2.differentiable (by norm_num)
  obtain ⟨P, H, J, hP, hH, hJ, hgeom⟩ := exists_barrier_geometry hΩ
  apply le_of_small_error
  intro δ hδ hδ1
  let C := J + χ * m * ε ^ (m - 1) * K * H
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg hJ (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hχ hm.le)
        (Real.rpow_nonneg hε.le _)) hK) hH)
  obtain ⟨κ, hκ, hκP, hκC⟩ :=
    exists_small_positive hP hC hδ (sub_pos.mpr hL)
  let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s y => (g y + (ε + δ + L * s)) + κ * φ y
  have hwS (s : ℝ) : ContDiff ℝ 2 (w s) :=
    (hg.add contDiff_const).add (hφ2.const_smul κ)
  have hwT (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
      HasDerivAt (fun r => w r y) L s := by
    exact (((((hasDerivAt_id s).const_mul L).const_add (ε + δ)).const_add
      (g y)).add_const (κ * φ y)).congr_deriv (mul_one L)
  have hbounds (s : ℝ) (hs : s ∈ Icc 0 t) (y : EuclideanSpace ℝ (Fin n))
      (hy : y ∈ closure Ω) : g y + ε < w s y ∧ w s y ≤ M := by
    have hlow : -P ≤ φ y := (abs_le.mp (hgeom y hy).1).1
    have hp := mul_le_mul_of_nonneg_left hlow hκ.le
    have hn := mul_nonpos_of_nonneg_of_nonpos hκ.le (phi_nonpos hΩ hy)
    have hs0 : 0 ≤ L * s := mul_nonneg hL0.le hs.1
    have hs1 : L * s ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hs.2.trans ht.2.le) hL0.le).trans hLT
    dsimp [w]
    constructor
    · nlinarith only [hp, hs0, hκP]
    · linarith [hgM y hy]
  have huC : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (Icc 0 t ×ˢ closure Ω) :=
    huc.mono (fun q hq => ⟨⟨hq.1.1, hq.1.2.trans_lt ht.2⟩, hq.2⟩)
  have hwC : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => w q.1 q.2)
      (Icc 0 t ×ˢ closure Ω) := by
    have hgc := hg.continuous
    have hφc := hΩ.smooth.continuous
    have hc : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) => w q.1 q.2) := by
      dsimp [w]
      fun_prop
    exact hc.continuousOn
  have hstrict : ∀ s ∈ Icc 0 t, ∀ y ∈ closure Ω, u s y < w s y := by
    refine lt_of_strict_barrier hΩ huC hwC
      (fun s hs => hus s ⟨hs.1, hs.2.trans_lt ht.2⟩)
      (fun s _ => (hwS s).contDiffOn)
      (fun s hs => hut s ⟨hs.1, hs.2.trans_lt ht.2⟩)
      (fun s _ y _ => (hwT s y).differentiableAt)
      (fun y hy => ?_) ?_ ?_
    · rw [hinit y hy]
      exact (hbounds 0 ⟨le_rfl, ht.1⟩ y hy).1
    · intro s hs y hy
      rw [hun s ⟨hs.1, hs.2.trans_lt ht.2⟩ y hy]
      exact barrier_normal_pos hΩ hy (hgd y) (hgn y hy) (ε + δ + L * s) hκ
    · intro s hs y hy hall hequal hgrad hΔ
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hyc : y ∈ closure Ω := subset_closure hy
      have hcap : ∀ z ∈ closure Ω, u s z ≤ M :=
        fun z hz => (hall z hz).trans (hbounds s ⟨hs.1.le, hs.2⟩ z hz).2
      have hlow := (hbounds s ⟨hs.1.le, hs.2⟩ y hyc).1
      have hgv : g y ≤ u s y := by rw [hequal]; linarith
      have hev : ε ≤ u s y := by rw [hequal]; linarith [hg0 y]
      obtain ⟨hG, hD⟩ := hGD s hsT hcap y hy
      have hgradbound :
          ‖gradient (u s) y‖ ≤ A * g y ^ (1 - m) + κ * H := by
        rw [hgrad]
        change ‖gradient (fun z => (g z + (ε + δ + L * s)) + κ * φ z) y‖ ≤ _
        rw [barrier_gradient (hgd y) (hφd y) (ε + δ + L * s) κ]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ, norm_gradient_eq]
        exact add_le_add (hgA y)
          (mul_le_mul_of_nonneg_left (hgeom y hyc).2.1 hκ.le)
      have hp : |inner ℝ (G s y) (gradient (u s) y)| ≤
          K * (A * g y ^ (1 - m) + κ * H) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hG hgradbound (norm_nonneg _) hK)
      have hnonlin := nonlinear_contact_bound (α := α) hχ hm.le hm1.le ha hb hA hK hε
        (hg0 y) hgv hev (hcap y hyc) (mul_nonneg hκ.le hH) hp hD
      have hΔw : Δ (w s) y ≤ B + κ * J := by
        change Δ (fun z => (g z + (ε + δ + L * s)) + κ * φ z) y ≤ _
        rw [barrier_laplacian hg.contDiffAt hφ2.contDiffAt (ε + δ + L * s) κ]
        exact add_le_add (hgB y hy) (mul_le_mul_of_nonneg_left
          ((le_abs_self (Δ φ y)).trans (hgeom y hyc).2.2) hκ.le)
      rw [(hwT s y).deriv, heq s hsT hcap y hy]
      dsimp [R, C] at hκC
      nlinarith only [hΔ, hΔw, hnonlin, hκC]
  have hf := hstrict t ⟨ht.1, le_rfl⟩ x hx
  have hp := mul_nonpos_of_nonneg_of_nonpos hκ.le (phi_nonpos hΩ hx)
  dsimp [w] at hf
  linarith

end ShenWork.HigherDim
