/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Solution

/-!
# Stable core geometry and integral continuity of the signal production

Two elementary consequences of the sign conditions on the parameters:
the core geometry is robust under small perturbations, and taking a
positive real power is uniformly continuous in the integral metric on
uniformly bounded nonnegative data.
-/

open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped Topology BigOperators

namespace ShenWork.HigherDim

/-- The gradient of a twice continuously differentiable real-valued function
on Euclidean space is continuous. -/
private lemma cg_gradient_continuous {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V) :
    Continuous (gradient V) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hV.continuous_fderiv (by norm_num))

/-- The signal divergence expression has a strictly positive uniform margin
when the signal, source and gradient are close to one, zero and zero. -/
private lemma cg_positive_near {n : ℕ} (P : Parameters) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (y s : ℝ) (p : EuclideanSpace ℝ (Fin n)),
      |y - 1| < ε → |s| < ε → ‖p‖ < ε →
      ((2 : ℝ) ^ (-P.β) * P.μ) / 2 ≤
        (1 + y) ^ (-P.β) * (P.μ * y - P.ν * s ^ P.γ)
          - P.β * (1 + y) ^ (-P.β - 1) * ‖p‖ ^ 2 := by
  let q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) := (1, 0, 0)
  let F : ℝ × ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun t =>
    (1 + t.1) ^ (-P.β) * (P.μ * t.1 - P.ν * t.2.1 ^ P.γ)
      - P.β * (1 + t.1) ^ (-P.β - 1) * ‖t.2.2‖ ^ 2
  let D : ℝ := (2 : ℝ) ^ (-P.β) * P.μ
  have hD : 0 < D :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _) P.μ_pos
  have hFq : F q = D := by
    norm_num [F, q, D, Real.zero_rpow P.γ_pos.ne']
  have hy : Continuous (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => t.1) :=
    continuous_fst
  have hs : Continuous (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => t.2.1) :=
    continuous_fst.comp continuous_snd
  have hp : Continuous (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => t.2.2) :=
    continuous_snd.comp continuous_snd
  have hb : ContinuousAt
      (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => 1 + t.1) q :=
    continuousAt_const.add hy.continuousAt
  have hbq : 1 + q.1 ≠ 0 := by norm_num [q]
  have hpow : ContinuousAt
      (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => (1 + t.1) ^ (-P.β)) q :=
    hb.rpow_const (Or.inl hbq)
  have hpow' : ContinuousAt
      (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => (1 + t.1) ^ (-P.β - 1)) q :=
    hb.rpow_const (Or.inl hbq)
  have hsource : ContinuousAt
      (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => t.2.1 ^ P.γ) q :=
    hs.continuousAt.rpow_const (Or.inr P.γ_pos.le)
  have hnorm : ContinuousAt
      (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => ‖t.2.2‖ ^ (2 : ℕ)) q :=
    hp.continuousAt.norm.pow 2
  have hF : ContinuousAt F q := by
    unfold F
    exact (hpow.mul ((continuousAt_const.mul hy.continuousAt).sub
      (continuousAt_const.mul hsource))).sub
        ((continuousAt_const.mul hpow').mul hnorm)
  obtain ⟨ε, hε, hnear⟩ :=
    Metric.continuousAt_iff.mp hF (D / 2) (div_pos hD (by norm_num))
  refine ⟨ε, hε, ?_⟩
  intro y s p hy' hs' hp'
  have hdist : dist (y, s, p) q < ε := by
    change max (dist y (1 : ℝ))
      (max (dist s (0 : ℝ)) (dist p (0 : EuclideanSpace ℝ (Fin n)))) < ε
    simp only [dist_eq_norm, sub_zero, max_lt_iff]
    exact ⟨hy', hs', hp'⟩
  have he := hnear hdist
  rw [Real.dist_eq, hFq] at he
  have hlo := (abs_lt.mp he).1
  change D / 2 ≤ F (y, s, p)
  linarith only [hlo]

/-- A small error in the gradient preserves half of the radial lower bound
on an annulus. -/
private lemma cg_inner_perturb {n : ℕ}
    {a p z : EuclideanSpace ℝ (Fin n)} {c ρ η : ℝ}
    (hc : 0 ≤ c) (hρ : ρ ≤ ‖z‖) (hη : η ≤ c * ρ / 2)
    (ha : c * ‖z‖ ^ 2 ≤ inner ℝ a z) (hp : ‖p - a‖ ≤ η) :
    (c * ρ / 2) * ‖z‖ ≤ inner ℝ p z := by
  have he := real_inner_le_norm (a - p) z
  rw [inner_sub_left, norm_sub_rev a p] at he
  have hpz := mul_le_mul_of_nonneg_right hp (norm_nonneg z)
  have hρz := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hρ hc) (norm_nonneg z)
  have hηz := mul_le_mul_of_nonneg_right hη (norm_nonneg z)
  nlinarith only [he, hpz, hρz, hηz, ha]

/-- A twice smooth manufactured potential with a positive radial derivative
admits a smaller core with uniform, perturbation-stable divergence and
outward-field bounds. -/
theorem exists_core_geometry {n : ℕ} (P : Parameters) {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ 2 V) {x₀ : EuclideanSpace ℝ (Fin n)} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hV₀ : V x₀ = 1) (hV₁ : fderiv ℝ V x₀ = 0)
    (hout : ∀ x ∈ Metric.closedBall x₀ r, c * ‖x - x₀‖ ^ 2 ≤ inner ℝ (gradient V x) (x - x₀)) :
    ∃ ρ R d c' η : ℝ, 0 < ρ ∧ ρ < R ∧ R < r ∧ 0 < d ∧ 0 < c' ∧ 0 < η ∧
      ∀ x ∈ Metric.ball x₀ R, ∀ (y s : ℝ) (p : EuclideanSpace ℝ (Fin n)),
        0 ≤ y → |y - V x| ≤ η → ‖p - gradient V x‖ ≤ η → 0 ≤ s → s ≤ η →
        d ≤ (1 + y) ^ (-P.β) * (P.μ * y - P.ν * s ^ P.γ)
            - P.β * (1 + y) ^ (-P.β - 1) * ‖p‖ ^ 2 ∧
        (ρ ≤ ‖x - x₀‖ →
          c' * ‖x - x₀‖ ≤ inner ℝ ((1 + y) ^ (-P.β) • p) (x - x₀)) := by
  obtain ⟨ε, hε, hnear⟩ := cg_positive_near (n := n) P
  let k : ℝ := min (ε / 4) (1 / 4)
  have hk : 0 < k := by
    exact lt_min_iff.mpr ⟨by linarith only [hε], by norm_num⟩
  have hkε : k ≤ ε / 4 := min_le_left _ _
  have hk1 : k ≤ 1 / 4 := min_le_right _ _
  have hgrad : Continuous (gradient V) := cg_gradient_continuous hV
  have hgrad₀ : gradient V x₀ = 0 := by
    rw [gradient, hV₁, map_zero]
  have hVat : ContinuousAt V x₀ := hV.continuous.continuousAt
  have hgat : ContinuousAt (gradient V) x₀ := hgrad.continuousAt
  obtain ⟨R₁, hR₁, hnearV⟩ := Metric.continuousAt_iff.mp hVat k hk
  obtain ⟨R₂, hR₂, hnearg⟩ := Metric.continuousAt_iff.mp hgat k hk
  let R := min (r / 2) (min R₁ R₂)
  have hR : 0 < R :=
    lt_min_iff.mpr ⟨by linarith only [hr], lt_min_iff.mpr ⟨hR₁, hR₂⟩⟩
  have hRr : R < r := (min_le_left _ _).trans_lt (by linarith only [hr])
  have hRle₁ : R ≤ R₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hRle₂ : R ≤ R₂ := (min_le_right _ _).trans (min_le_right _ _)
  let ρ := R / 2
  have hρ : 0 < ρ := div_pos hR (by norm_num)
  have hρR : ρ < R := by
    dsimp only [ρ]
    linarith only [hR]
  have hcoeff : 0 < c * ρ / 2 := div_pos (mul_pos hc hρ) (by norm_num)
  let η := min k (c * ρ / 2)
  have hη : 0 < η := lt_min_iff.mpr ⟨hk, hcoeff⟩
  have hηk : η ≤ k := min_le_left _ _
  have hηρ : η ≤ c * ρ / 2 := min_le_right _ _
  let d := ((2 : ℝ) ^ (-P.β) * P.μ) / 2
  let c' := (3 : ℝ) ^ (-P.β) * (c * ρ / 2)
  have hd : 0 < d :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _) P.μ_pos)
      (by norm_num)
  have hc' : 0 < c' :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num : 0 < (3 : ℝ)) _) hcoeff
  refine ⟨ρ, R, d, c', η, hρ, hρR, hRr, hd, hc', hη, ?_⟩
  intro x hx y s p hy hye hpe hs hse
  have hxR : dist x x₀ < R := Metric.mem_ball.mp hx
  have hvx := hnearV (hxR.trans_le hRle₁)
  rw [Real.dist_eq, hV₀] at hvx
  have hgx := hnearg (hxR.trans_le hRle₂)
  rw [hgrad₀, dist_eq_norm, sub_zero] at hgx
  have hsumY : |y - 1| ≤ |y - V x| + |V x - 1| := by
    calc
      |y - 1| = |(y - V x) + (V x - 1)| := by
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
  have hsumP : ‖p‖ ≤ ‖p - gradient V x‖ + ‖gradient V x‖ := by
    calc
      ‖p‖ = ‖(p - gradient V x) + gradient V x‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hyε : |y - 1| < ε := by
    linarith only [hsumY, hye, hvx, hηk, hkε, hε]
  have hpε : ‖p‖ < ε := by
    linarith only [hsumP, hpe, hgx, hηk, hkε, hε]
  have hsε : |s| < ε := by
    rw [abs_of_nonneg hs]
    linarith only [hse, hηk, hkε, hε]
  refine ⟨hnear y s p hyε hsε hpε, ?_⟩
  intro hxρ
  have hxr : x ∈ Metric.closedBall x₀ r :=
    Metric.closedBall_subset_closedBall hRr.le (Metric.ball_subset_closedBall hx)
  have hi : (c * ρ / 2) * ‖x - x₀‖ ≤ inner ℝ p (x - x₀) :=
    cg_inner_perturb hc.le hxρ hηρ (hout x hxr) hpe
  have hbase : 0 < 1 + y := by linarith only [hy]
  have hY : 1 + y ≤ 3 := by
    linarith only [le_abs_self (y - 1), hsumY, hye, hvx, hηk, hk1]
  have hweight : (3 : ℝ) ^ (-P.β) ≤ (1 + y) ^ (-P.β) :=
    Real.rpow_le_rpow_of_nonpos hbase hY (neg_nonpos.mpr P.β_nonneg)
  rw [real_inner_smul_left]
  calc
    c' * ‖x - x₀‖ = (3 : ℝ) ^ (-P.β) * ((c * ρ / 2) * ‖x - x₀‖) := by
      dsimp only [c']
      ring
    _ ≤ (1 + y) ^ (-P.β) * ((c * ρ / 2) * ‖x - x₀‖) :=
      mul_le_mul_of_nonneg_right hweight (mul_nonneg hcoeff.le (norm_nonneg _))
    _ ≤ (1 + y) ^ (-P.β) * inner ℝ p (x - x₀) :=
      mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hbase.le _)

/-- Uniform continuity on a compact interval gives an affine upper bound
for increments of a positive real power, with arbitrary positive intercept. -/
private lemma cg_rpow_affine {γ M ζ : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) (hζ : 0 < ζ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : ℝ, u ∈ Icc 0 M → v ∈ Icc 0 M →
      |u ^ γ - v ^ γ| ≤ ζ + B * |u - v| := by
  have hcont : Continuous (fun t : ℝ => t ^ γ) :=
    Real.continuous_rpow_const hγ.le
  have hK : IsCompact (Icc (0 : ℝ) M) := isCompact_Icc
  have hu : UniformContinuousOn (fun t : ℝ => t ^ γ) (Icc 0 M) :=
    hK.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨κ, hκ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp hu ζ hζ
  let B := M ^ γ / κ
  have hB : 0 ≤ B := div_nonneg (Real.rpow_nonneg hM γ) hκ.le
  refine ⟨B, hB, ?_⟩
  intro u v hu hv
  by_cases h : |u - v| < κ
  · have hh : dist u v < κ := by rw [Real.dist_eq]; exact h
    have hval : |u ^ γ - v ^ γ| < ζ := by
      have hh' := hsmall u hu v hv hh
      simpa only [Real.dist_eq] using hh'
    exact hval.le.trans (le_add_of_nonneg_right (mul_nonneg hB (abs_nonneg _)))
  · have hu₁ := Real.rpow_nonneg hu.1 γ
    have hv₁ := Real.rpow_nonneg hv.1 γ
    have hu₂ := Real.rpow_le_rpow hu.1 hu.2 hγ.le
    have hv₂ := Real.rpow_le_rpow hv.1 hv.2 hγ.le
    have hval : |u ^ γ - v ^ γ| ≤ M ^ γ := by
      apply abs_le.mpr
      exact ⟨by linarith only [hu₁, hv₂], by linarith only [hv₁, hu₂]⟩
    have hBκ : B * κ = M ^ γ := div_mul_cancel₀ _ hκ.ne'
    have hlarge := mul_le_mul_of_nonneg_left (le_of_not_gt h) hB
    rw [hBκ] at hlarge
    linarith only [hval, hlarge, hζ]

/-- A positive budget divided by twice one plus a nonnegative factor
is positive, and multiplying it by that factor uses at most half the budget. -/
private lemma cg_half_budget {a e : ℝ} (ha : 0 ≤ a) (he : 0 < e) :
    0 < e / (2 * (a + 1)) ∧ a * (e / (2 * (a + 1))) ≤ e / 2 := by
  have hd : 0 < 2 * (a + 1) := by linarith only [ha]
  refine ⟨div_pos he hd, ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).2
  nlinarith only [he]

/-- A function continuous on the closure of a bounded Euclidean set is
integrable over the set, using compactness of the closure. -/
private lemma cg_integrableOn_of_continuousOn_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hbd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (closure Ω)) :
    IntegrableOn f Ω volume := by
  have hK : IsCompact (closure Ω) := hbd.isCompact_closure
  have hI : IntegrableOn f (closure Ω) volume :=
    ContinuousOn.integrableOn_compact (μ := volume) hK hf
  exact hI.mono_set subset_closure

/-- On bounded nonnegative continuous data, positive real powers preserve
smallness of integral differences, uniformly over both functions. -/
theorem exists_integral_rpow_sub_small {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ho : IsOpen Ω) (hbd : Bornology.IsBounded Ω) {γ M η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      (∀ x ∈ closure Ω, 0 ≤ f x ∧ f x ≤ M) → (∀ x ∈ closure Ω, 0 ≤ g x ∧ g x ≤ M) →
      (∫ x in Ω, |f x - g x|) ≤ δ → (∫ x in Ω, |f x ^ γ - g x ^ γ|) ≤ η := by
  by_cases hM : 0 ≤ M
  · let A : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).real Ω
    have hA : 0 ≤ A := measureReal_nonneg
    let ζ := η / (2 * (A + 1))
    obtain ⟨hζ, hAζ⟩ := cg_half_budget hA hη
    change 0 < ζ at hζ
    change A * ζ ≤ η / 2 at hAζ
    obtain ⟨B, hB, hpoint⟩ := cg_rpow_affine hγ hM hζ
    let δ := η / (2 * (B + 1))
    obtain ⟨hδ, hBδ⟩ := cg_half_budget hB hη
    change 0 < δ at hδ
    change B * δ ≤ η / 2 at hBδ
    refine ⟨δ, hδ, ?_⟩
    intro f g hf hg hfb hgb hsmall
    have hc : ContinuousOn (fun x => |f x - g x|) (closure Ω) :=
      (hf.sub hg).abs
    have hfr : ContinuousOn (fun x => f x ^ γ) (closure Ω) :=
      hf.rpow_const (fun _ _ => Or.inr hγ.le)
    have hgr : ContinuousOn (fun x => g x ^ γ) (closure Ω) :=
      hg.rpow_const (fun _ _ => Or.inr hγ.le)
    have hcγ : ContinuousOn (fun x => |f x ^ γ - g x ^ γ|) (closure Ω) :=
      (hfr.sub hgr).abs
    have hI : IntegrableOn (fun x => |f x - g x|) Ω volume :=
      cg_integrableOn_of_continuousOn_closure hbd hc
    have hIγ : IntegrableOn (fun x => |f x ^ γ - g x ^ γ|) Ω volume :=
      cg_integrableOn_of_continuousOn_closure hbd hcγ
    have hfinite : (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω < ⊤ :=
      hbd.measure_lt_top
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => ζ) Ω volume :=
      integrableOn_const hfinite.ne
    have hmul : IntegrableOn (fun x => B * |f x - g x|) Ω volume :=
      Integrable.const_mul hI B
    have hsum : IntegrableOn (fun x => ζ + B * |f x - g x|) Ω volume :=
      Integrable.add hconst hmul
    have hmono : (∫ x in Ω, |f x ^ γ - g x ^ γ|) ≤
        (∫ x in Ω, ζ + B * |f x - g x|) := by
      apply setIntegral_mono_on hIγ hsum ho.measurableSet
      intro x hx
      exact hpoint (f x) (g x) (hfb x (subset_closure hx)) (hgb x (subset_closure hx))
    have hadd : (∫ x in Ω, ζ + B * |f x - g x|) =
        (∫ _x in Ω, ζ) + (∫ x in Ω, B * |f x - g x|) :=
      integral_add hconst hmul
    have hscaled := mul_le_mul_of_nonneg_left hsmall hB
    calc
      (∫ x in Ω, |f x ^ γ - g x ^ γ|) ≤ (∫ x in Ω, ζ + B * |f x - g x|) := hmono
      _ = A * ζ + B * (∫ x in Ω, |f x - g x|) := by
        rw [hadd, setIntegral_const, smul_eq_mul, integral_const_mul]
      _ ≤ η := by linarith only [hAζ, hBδ, hscaled]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro f g _hf _hg hfb _hgb _hsmall
    have hempty : Ω = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hb := hfb x (subset_closure hx)
      exact hM (hb.1.trans hb.2)
    rw [hempty, setIntegral_empty]
    exact hη.le

end ShenWork.HigherDim
