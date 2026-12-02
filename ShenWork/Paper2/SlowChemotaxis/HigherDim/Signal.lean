/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.SmallSup
import ShenWork.Paper2.SlowChemotaxis.HigherDim.InteriorGradient
import ShenWork.Paper2.SlowChemotaxis.HigherDim.NeumannLipschitz
import ShenWork.Paper2.SlowChemotaxis.HigherDim.CoreGeometry

/-!
# Bounds and local stability of the signal

If `0 ≤ u ≤ M`, the signal `v` is nonnegative, and the field `(1+v)^(-β) ∇v` and its
divergence are bounded by a constant that depends only on `M`, the domain and the
parameters.  If `u` is close to `g` in `L¹` and small on a ball where `g = 0`, then `v` is
uniformly close to the signal of `g`, and their gradients are close on the half ball.
-/

open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped Topology

namespace ShenWork.HigherDim

/-- The Euclidean space of dimension n. -/
private abbrev SignalEstimateE (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The closure of an open set is a neighborhood of each interior point. -/
private lemma se_closure_nhds {n : ℕ} {Ω : Set (SignalEstimateE n)}
    (ho : IsOpen Ω) {x : SignalEstimateE n} (hx : x ∈ Ω) :
    closure Ω ∈ 𝓝 x :=
  mem_of_superset (ho.mem_nhds hx) subset_closure

/-- A function twice smooth on the closure is twice smooth at interior points. -/
private lemma se_interior_cd {n : ℕ} {Ω : Set (SignalEstimateE n)}
    (ho : IsOpen Ω) {f : SignalEstimateE n → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure Ω)) {x : SignalEstimateE n} (hx : x ∈ Ω) :
    ContDiffAt ℝ 2 f x :=
  hf.contDiffAt (se_closure_nhds ho hx)

/-- The difference of two twice smooth Neumann functions has Neumann data. -/
private lemma se_neumann_sub {n : ℕ} {Ω : Set (SignalEstimateE n)}
    {φ : SignalEstimateE n → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : SignalEstimateE n → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure Ω)) (hg : ContDiffOn ℝ 2 g (closure Ω))
    (hfb : NeumannBC Ω φ f) (hgb : NeumannBC Ω φ g) :
    NeumannBC Ω φ (fun y => f y - g y) := by
  intro x hx
  have hxc : x ∈ closure Ω := frontier_subset_closure hx
  change fderivWithin ℝ (fun y => f y - g y) (closure Ω) x (gradient φ x) = 0
  rw [fderivWithin_fun_sub (uniqueDiffOn_closure hΩ _ hxc)
    (hf.differentiableOn (by norm_num) x hxc)
    (hg.differentiableOn (by norm_num) x hxc)]
  change fderivWithin ℝ f (closure Ω) x (gradient φ x) -
    fderivWithin ℝ g (closure Ω) x (gradient φ x) = 0
  rw [hfb x hx, hgb x hx, sub_self]

/-- Subtracting a constant preserves Neumann data, even without a uniqueness hypothesis. -/
private lemma se_neumann_shift {n : ℕ} {Ω : Set (SignalEstimateE n)}
    {φ : SignalEstimateE n → ℝ} {f : SignalEstimateE n → ℝ}
    (hf : NeumannBC Ω φ f) (a : ℝ) :
    NeumannBC Ω φ (fun x => f x - a) := by
  intro x hx
  change fderivWithin ℝ (fun y => f y - a) (closure Ω) x (gradient φ x) = 0
  rw [fderivWithin_sub_const]
  exact hf x hx

/-- The Laplacian of a shifted potential equals that of the original potential. -/
private lemma se_lap_shift {n : ℕ} {f : SignalEstimateE n → ℝ}
    {x : SignalEstimateE n} (hf : ContDiffAt ℝ 2 f x) (a : ℝ) :
    Δ (fun y => f y - a) x = Δ f x := by
  have hc : ContDiffAt ℝ 2 (fun _ : SignalEstimateE n => a) x := by fun_prop
  change Δ (f - (fun _ : SignalEstimateE n => a)) x = Δ f x
  rw [hf.laplacian_sub hc, InnerProductSpace.laplacian_const]
  simp

/-- The gradient and the Fréchet derivative have the same norm. -/
private lemma se_gradient_norm {n : ℕ} (f : SignalEstimateE n → ℝ)
    (x : SignalEstimateE n) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (SignalEstimateE n)).symm.norm_map _

/-- The gradient of a difference is the difference of the gradients. -/
private lemma se_gradient_sub {n : ℕ} {f g : SignalEstimateE n → ℝ}
    {x : SignalEstimateE n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y - g y) x = gradient f x - gradient g x := by
  unfold gradient
  rw [fderiv_fun_sub hf hg]
  exact (InnerProductSpace.toDual ℝ (SignalEstimateE n)).symm.map_sub _ _

/-- Rewrite the signal equation with its positive elliptic operator on the left. -/
private lemma se_signal_eq {n : ℕ} {Ω : Set (SignalEstimateE n)}
    {φ : SignalEstimateE n → ℝ} {P : Parameters} {u v : SignalEstimateE n → ℝ}
    (hv : IsSignal Ω φ P u v) {x : SignalEstimateE n} (hx : x ∈ Ω) :
    P.μ * v x - Δ v x = P.ν * u x ^ P.γ := by
  linarith only [hv.equation x hx]

/-- Nonnegative bounded density produces a nonnegative bounded source. -/
private lemma se_source_range (P : Parameters) {z M : ℝ}
    (hz : 0 ≤ z) (hzM : z ≤ M) :
    0 ≤ P.ν * z ^ P.γ ∧ P.ν * z ^ P.γ ≤ P.ν * M ^ P.γ :=
  ⟨mul_nonneg P.ν_pos.le (Real.rpow_nonneg hz _),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hzM P.γ_pos.le) P.ν_pos.le⟩

/-- Two numbers in the same nonnegative interval differ by at most its length. -/
private lemma se_abs_sub_bound {a b F : ℝ}
    (ha : 0 ≤ a ∧ a ≤ F) (hb : 0 ≤ b ∧ b ≤ F) : |a - b| ≤ F := by
  rcases ha with ⟨ha₀, ha₁⟩
  rcases hb with ⟨hb₀, hb₁⟩
  rw [abs_le]
  constructor
  · linarith only [ha₀, hb₁]
  · linarith only [ha₁, hb₀]

/-- Subtracting half the maximal constant solution yields the signal range. -/
private lemma se_signal_range {n : ℕ} {Ω : Set (SignalEstimateE n)}
    {φ : SignalEstimateE n → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {P : Parameters} {M : ℝ} {u v : SignalEstimateE n → ℝ}
    (hv : IsSignal Ω φ P u v) (hu : ∀ x ∈ closure Ω, 0 ≤ u x ∧ u x ≤ M) :
    ∀ x ∈ closure Ω, 0 ≤ v x ∧ P.μ * v x ≤ P.ν * M ^ P.γ := by
  let F := P.ν * M ^ P.γ
  let a := F / 2 / P.μ
  let w : SignalEstimateE n → ℝ := fun y => v y - a
  have ha : a * P.μ = F / 2 := div_mul_cancel₀ _ P.μ_pos.ne'
  have hconst : ContDiffOn ℝ 2 (fun _ : SignalEstimateE n => a) (closure Ω) := by
    fun_prop
  have hw : ContDiffOn ℝ 2 w (closure Ω) := hv.contDiffOn.sub hconst
  have hbc : NeumannBC Ω φ w := se_neumann_shift hv.neumann a
  have hforce : ∀ x ∈ Ω, |P.μ * w x - Δ w x| ≤ F / 2 := by
    intro x hx
    have hsrc := se_source_range P (hu x (subset_closure hx)).1
      (hu x (subset_closure hx)).2
    have hlap : Δ w x = Δ v x :=
      se_lap_shift (se_interior_cd hΩ.isOpen hv.contDiffOn hx) a
    have he : P.μ * w x - Δ w x = P.ν * u x ^ P.γ - F / 2 := by
      calc
        P.μ * w x - Δ w x = (P.μ * v x - Δ v x) - a * P.μ := by
          rw [hlap]
          change P.μ * (v x - a) - Δ v x = _
          ring
        _ = _ := by rw [se_signal_eq hv hx, ha]
    rw [he, abs_le]
    change 0 ≤ P.ν * u x ^ P.γ ∧ P.ν * u x ^ P.γ ≤ F at hsrc
    constructor
    · linarith only [hsrc.1]
    · linarith only [hsrc.2]
  intro x hx
  have hh : |w x| ≤ a := neumann_abs_le hΩ P.μ_pos hw hbc hforce x hx
  change |v x - a| ≤ a at hh
  obtain ⟨hlo, hhi⟩ := abs_le.mp hh
  constructor
  · linarith only [hlo]
  · have hmul := mul_le_mul_of_nonneg_right hhi P.μ_pos.le
    change P.μ * v x ≤ F
    nlinarith only [hmul, ha]

/-- A nonpositive power of a number at least one belongs to the unit interval. -/
private lemma se_weight_range {t p : ℝ} (ht : 1 ≤ t) (hp : p ≤ 0) :
    0 ≤ t ^ p ∧ t ^ p ≤ 1 :=
  ⟨Real.rpow_nonneg (zero_le_one.trans ht) _, Real.rpow_le_one_of_one_le_of_nonpos ht hp⟩

/-- Scalar estimates for the sensitivity field and its divergence. -/
private lemma se_field_bounds {n : ℕ} (P : Parameters)
    {u v : SignalEstimateE n → ℝ} {x : SignalEstimateE n} {B F : ℝ}
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hv : 0 ≤ v x)
    (hd : ‖gradient v x‖ ≤ B) (hsrc : |P.μ * v x - P.ν * u x ^ P.γ| ≤ F) :
    ‖signalField P v x‖ ≤ B + F + P.β * B ^ 2 ∧
      |signalDivergence P u v x| ≤ B + F + P.β * B ^ 2 := by
  let a := (1 + v x) ^ (-P.β)
  let b := (1 + v x) ^ (-P.β - 1)
  let d := ‖gradient v x‖
  have hd₀ : 0 ≤ d := norm_nonneg _
  have hd₁ : d ≤ B := hd
  have hbase : 1 ≤ 1 + v x := by linarith
  have ha : 0 ≤ a ∧ a ≤ 1 := se_weight_range hbase (neg_nonpos.mpr P.β_nonneg)
  have hb : 0 ≤ b ∧ b ≤ 1 := se_weight_range hbase (by linarith [P.β_nonneg])
  have hβB : 0 ≤ P.β * B ^ 2 := mul_nonneg P.β_nonneg (sq_nonneg B)
  constructor
  · unfold signalField
    change ‖a • gradient v x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    calc
      a * ‖gradient v x‖ ≤ 1 * d := mul_le_mul_of_nonneg_right ha.2 hd₀
      _ = d := one_mul _
      _ ≤ B := hd₁
      _ ≤ B + F + P.β * B ^ 2 := by linarith only [hF, hβB]
  · have hfirst : |a * (P.μ * v x - P.ν * u x ^ P.γ)| ≤ F := by
      rw [abs_mul, abs_of_nonneg ha.1]
      calc
        a * |P.μ * v x - P.ν * u x ^ P.γ| ≤ a * F :=
          mul_le_mul_of_nonneg_left hsrc ha.1
        _ ≤ 1 * F := mul_le_mul_of_nonneg_right ha.2 hF
        _ = F := one_mul _
    have hdsq : d ^ 2 ≤ B ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_le_mul hd₁ hd₁ hd₀ hB
    have hsecond₀ : 0 ≤ P.β * b * d ^ 2 :=
      mul_nonneg (mul_nonneg P.β_nonneg hb.1) (sq_nonneg d)
    have hsecond₁ : P.β * b * d ^ 2 ≤ P.β * B ^ 2 := by
      calc
        P.β * b * d ^ 2 ≤ (P.β * 1) * d ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hb.2 P.β_nonneg) (sq_nonneg d)
        _ = P.β * d ^ 2 := by rw [mul_one]
        _ ≤ P.β * B ^ 2 := mul_le_mul_of_nonneg_left hdsq P.β_nonneg
    obtain ⟨hfirst₀, hfirst₁⟩ := abs_le.mp hfirst
    unfold signalDivergence
    change |a * (P.μ * v x - P.ν * u x ^ P.γ) - P.β * b * d ^ 2| ≤ _
    rw [abs_le]
    constructor
    · linarith only [hfirst₀, hsecond₁, hB]
    · linarith only [hfirst₁, hsecond₀, hB, hβB]

/-- The signal is nonnegative and its sensitivity field and divergence are uniformly bounded. -/
theorem exists_signal_bound {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : EuclideanSpace ℝ (Fin n) → ℝ, IsSignal Ω φ P u v →
      (∀ x ∈ closure Ω, 0 ≤ u x ∧ u x ≤ M) →
      (∀ x ∈ closure Ω, 0 ≤ v x) ∧
      ∀ x ∈ Ω, ‖signalField P v x‖ ≤ K ∧ |signalDivergence P u v x| ≤ K := by
  obtain ⟨C, hC, hLip⟩ := exists_neumann_lipschitz hΩ P.μ_pos
  let F := P.ν * M ^ P.γ
  let B := C * F
  have hF : 0 ≤ F := mul_nonneg P.ν_pos.le (Real.rpow_nonneg hM _)
  have hB : 0 ≤ B := mul_nonneg hC hF
  refine ⟨B + F + P.β * B ^ 2, ?_, ?_⟩
  · exact add_nonneg (add_nonneg hB hF) (mul_nonneg P.β_nonneg (sq_nonneg B))
  intro u v hv hu
  have hvr := se_signal_range hΩ hv hu
  have hforce : ∀ x ∈ Ω, |P.μ * v x - Δ v x| ≤ F := by
    intro x hx
    rw [se_signal_eq hv hx]
    have hp := se_source_range P (hu x (subset_closure hx)).1
      (hu x (subset_closure hx)).2
    rw [abs_of_nonneg hp.1]
    exact hp.2
  have hgrad := (hLip v F hv.contDiffOn hv.neumann hforce).2
  refine ⟨fun x hx => (hvr x hx).1, ?_⟩
  intro x hx
  have hxc : x ∈ closure Ω := subset_closure hx
  have hd : ‖gradient v x‖ ≤ B := by
    rw [se_gradient_norm, ← fderivWithin_of_mem_nhds (se_closure_nhds hΩ.isOpen hx)]
    exact hgrad x hxc
  have hμv : 0 ≤ P.μ * v x ∧ P.μ * v x ≤ F :=
    ⟨mul_nonneg P.μ_pos.le (hvr x hxc).1, (hvr x hxc).2⟩
  have hsrc := se_abs_sub_bound hμv (se_source_range P (hu x hxc).1 (hu x hxc).2)
  exact se_field_bounds P hB hF (hvr x hxc).1 hd hsrc

/-- The difference of signals satisfies the equation with the difference of their sources. -/
private lemma se_difference_eq {n : ℕ} {Ω : Set (SignalEstimateE n)}
    {φ : SignalEstimateE n → ℝ} (ho : IsOpen Ω) {P : Parameters}
    {u v g V : SignalEstimateE n → ℝ} (hv : IsSignal Ω φ P u v)
    (hV : IsSignal Ω φ P g V) {x : SignalEstimateE n} (hx : x ∈ Ω) :
    P.μ * (v x - V x) - Δ (fun y => v y - V y) x =
      P.ν * (u x ^ P.γ - g x ^ P.γ) := by
  have hvx := se_interior_cd ho hv.contDiffOn hx
  have hVx := se_interior_cd ho hV.contDiffOn hx
  change P.μ * (v x - V x) - Δ (v - V) x = _
  rw [hvx.laplacian_sub hVx]
  calc
    P.μ * (v x - V x) - (Δ v x - Δ V x) =
        (P.μ * v x - Δ v x) - (P.μ * V x - Δ V x) := by ring
    _ = _ := by
      rw [se_signal_eq hv hx, se_signal_eq hV hx]
      ring

/-- An error budget for the interior gradient estimate. -/
private lemma se_choose_s (n : ℕ) {r μ η : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ s ≤ η ∧ 8 * (n : ℝ) / r * s + r / 2 * (μ * s) ≤ η / 2 := by
  let D := 8 * (n : ℝ) / r + r / 2 * μ
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hden : 0 < 2 * (1 + D) := by linarith only [hD]
  let s := η / (2 * (1 + D))
  have hs : 0 < s := div_pos hη hden
  have he : s * (2 * (1 + D)) = η := div_mul_cancel₀ _ hden.ne'
  refine ⟨s, hs, ?_, ?_⟩
  · nlinarith only [he, mul_nonneg hD hs.le, hs.le]
  · calc
      8 * (n : ℝ) / r * s + r / 2 * (μ * s) = D * s := by
        dsimp [D]
        ring
      _ ≤ η / 2 := by nlinarith only [he, hs.le]

/-- The local source budget has a positive density threshold. -/
private lemma se_choose_local_delta (P : Parameters) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ r / 2 * (P.ν * d ^ P.γ) = η / 2 := by
  let q := η / (r * P.ν)
  have hq : 0 < q := div_pos hη (mul_pos hr P.ν_pos)
  let d := q ^ (P.γ⁻¹)
  have hd : 0 < d := Real.rpow_pos_of_pos hq _
  have hp : d ^ P.γ = q := Real.rpow_inv_rpow hq.le P.γ_pos.ne'
  have hqeq : q * (r * P.ν) = η :=
    div_mul_cancel₀ _ (mul_ne_zero hr.ne' P.ν_pos.ne')
  refine ⟨d, hd, ?_⟩
  rw [hp]
  calc
    r / 2 * (P.ν * q) = q * (r * P.ν) / 2 := by ring
    _ = η / 2 := by rw [hqeq]

/-- Small integral density error and small local density give signal and gradient closeness. -/
theorem exists_signal_close {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) {M r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hball : Metric.closedBall x₀ r ⊆ Ω)
    {g V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsSignal Ω φ P g V)
    (hg : ContinuousOn g (closure Ω)) (hgM : ∀ x ∈ closure Ω, 0 ≤ g x ∧ g x ≤ M)
    (hg0 : ∀ x ∈ Metric.closedBall x₀ r, g x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : EuclideanSpace ℝ (Fin n) → ℝ, IsSignal Ω φ P u v →
      ContinuousOn u (closure Ω) → (∀ x ∈ closure Ω, 0 ≤ u x ∧ u x ≤ M) →
      (∫ x in Ω, |u x - g x|) ≤ δ → (∀ x ∈ Metric.ball x₀ r, u x ≤ δ) →
      (∀ x ∈ closure Ω, |v x - V x| ≤ η) ∧
      ∀ x ∈ Metric.ball x₀ (r / 2), ‖gradient v x - gradient V x‖ ≤ η := by
  have hx₀ : x₀ ∈ closure Ω :=
    subset_closure (hball (Metric.mem_closedBall_self hr.le))
  have hM : 0 ≤ M := (hgM x₀ hx₀).1.trans (hgM x₀ hx₀).2
  have hballΩ : Metric.ball x₀ r ⊆ Ω := Metric.ball_subset_closedBall.trans hball
  let F := P.ν * M ^ P.γ
  have hF : 0 ≤ F := mul_nonneg P.ν_pos.le (Real.rpow_nonneg hM _)
  obtain ⟨C, hC, hLip⟩ := exists_neumann_lipschitz hΩ P.μ_pos
  obtain ⟨s, hs, hsη, hsbound⟩ := se_choose_s n hr P.μ_pos hη
  obtain ⟨ε, hε, hsmall⟩ := exists_neumann_small hΩ
    (μ := P.μ) (A := C * F) (η := s) P.μ_pos (mul_nonneg hC hF) hs
  obtain ⟨d₁, hd₁, hpower⟩ := exists_integral_rpow_sub_small
    (γ := P.γ) (M := M) (η := ε / P.ν)
    hΩ.isOpen hΩ.isBounded P.γ_pos (div_pos hε P.ν_pos)
  obtain ⟨d₂, hd₂, hlocalbudget⟩ := se_choose_local_delta P hr hη
  let δ := min d₁ d₂
  refine ⟨δ, lt_min hd₁ hd₂, ?_⟩
  intro u v hv hu huM hL1 hlocal
  let w : SignalEstimateE n → ℝ := fun x => v x - V x
  have hw : ContDiffOn ℝ 2 w (closure Ω) := hv.contDiffOn.sub hV.contDiffOn
  have hbc : NeumannBC Ω φ w :=
    se_neumann_sub hΩ hv.contDiffOn hV.contDiffOn hv.neumann hV.neumann
  have heq (x : SignalEstimateE n) (hx : x ∈ Ω) :
      P.μ * w x - Δ w x = P.ν * (u x ^ P.γ - g x ^ P.γ) :=
    se_difference_eq hΩ.isOpen hv hV hx
  have hforce : ∀ x ∈ Ω, |P.μ * w x - Δ w x| ≤ F := by
    intro x hx
    have hxc : x ∈ closure Ω := subset_closure hx
    have h₁ := se_source_range P (huM x hxc).1 (huM x hxc).2
    have h₂ := se_source_range P (hgM x hxc).1 (hgM x hxc).2
    rw [heq x hx, mul_sub]
    exact se_abs_sub_bound h₁ h₂
  have hwlip := (hLip w F hw hbc hforce).1
  have hpowint : (∫ x in Ω, |u x ^ P.γ - g x ^ P.γ|) ≤ ε / P.ν :=
    hpower u g hu hg huM hgM (hL1.trans (min_le_left d₁ d₂))
  have hintegral : (∫ x in Ω, |P.μ * w x - Δ w x|) ≤ ε := by
    calc
      (∫ x in Ω, |P.μ * w x - Δ w x|) =
          (∫ x in Ω, P.ν * |u x ^ P.γ - g x ^ P.γ|) := by
        apply setIntegral_congr_fun hΩ.isOpen.measurableSet
        intro x hx
        change |P.μ * w x - Δ w x| = P.ν * |u x ^ P.γ - g x ^ P.γ|
        rw [heq x hx, abs_mul, abs_of_pos P.ν_pos]
      _ = P.ν * (∫ x in Ω, |u x ^ P.γ - g x ^ P.γ|) := integral_const_mul _ _
      _ ≤ P.ν * (ε / P.ν) := mul_le_mul_of_nonneg_left hpowint P.ν_pos.le
      _ = ε := by
        rw [mul_comm, div_mul_cancel₀ _ P.ν_pos.ne']
  have hws : ∀ x ∈ closure Ω, |w x| ≤ s := hsmall w hw hbc hwlip hintegral
  have hlocalforce : ∀ x ∈ Metric.ball x₀ r,
      |P.μ * w x - Δ w x| ≤ P.ν * d₂ ^ P.γ := by
    intro x hx
    have hxu : 0 ≤ u x := (huM x (subset_closure (hballΩ hx))).1
    have hxu₂ : u x ≤ d₂ := (hlocal x hx).trans (min_le_right d₁ d₂)
    rw [heq x (hballΩ hx), hg0 x (Metric.ball_subset_closedBall hx),
      Real.zero_rpow P.γ_pos.ne', sub_zero,
      abs_of_nonneg (mul_nonneg P.ν_pos.le (Real.rpow_nonneg hxu _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hxu hxu₂ P.γ_pos.le) P.ν_pos.le
  have hlocalcd : ∀ x ∈ Metric.ball x₀ r, ContDiffAt ℝ 2 w x :=
    fun x hx => se_interior_cd hΩ.isOpen hw (hballΩ hx)
  have hlocals : ∀ x ∈ Metric.ball x₀ r, |w x| ≤ s :=
    fun x hx => hws x (subset_closure (hballΩ hx))
  have hh : 0 ≤ P.ν * d₂ ^ P.γ :=
    mul_nonneg P.ν_pos.le (Real.rpow_nonneg hd₂.le _)
  have hgrad := interior_gradient_bound (x₀ := x₀) (R := r) (μ := P.μ)
    (s := s) (h := P.ν * d₂ ^ P.γ) hr P.μ_pos hs.le hh hlocalcd hlocals hlocalforce
  have hfinal : 8 * (n : ℝ) / r * s + r / 2 * (P.μ * s + P.ν * d₂ ^ P.γ) ≤ η := by
    calc
      _ = (8 * (n : ℝ) / r * s + r / 2 * (P.μ * s)) +
          r / 2 * (P.ν * d₂ ^ P.γ) := by ring
      _ ≤ η := by
        rw [hlocalbudget]
        linarith only [hsbound]
  refine ⟨fun x hx => (hws x hx).trans hsη, ?_⟩
  intro x hx
  have hxΩ : x ∈ Ω :=
    hballΩ (Metric.ball_subset_ball (show r / 2 ≤ r by linarith) hx)
  have hvx := (se_interior_cd hΩ.isOpen hv.contDiffOn hxΩ).differentiableAt
    (by norm_num)
  have hVx := (se_interior_cd hΩ.isOpen hV.contDiffOn hxΩ).differentiableAt
    (by norm_num)
  rw [← se_gradient_sub hvx hVx, se_gradient_norm]
  exact (hgrad x hx).trans hfinal

end ShenWork.HigherDim
