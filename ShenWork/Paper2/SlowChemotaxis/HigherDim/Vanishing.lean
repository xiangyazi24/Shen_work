/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.UpperBound
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Signal
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Mass
import ShenWork.Paper2.SlowChemotaxis.HigherDim.InitialData
import ShenWork.Paper2.SlowChemotaxis.HigherDim.FlatCore

/-!
# Finite-time vanishing for a sublinear chemotactic flux

On every smooth bounded domain in dimension at least one, and for all parameters with
`0 < m < 1`, there are a positive `C²` initial value and a time `τ` such that no positive
classical solution with this initial value exists on `[0, T)` with `T > τ`.  Every such
solution is bounded by a constant that does not depend on `T`.  If a solution on `[0, T)`
satisfies the usual continuation alternative at `T`, its minimum therefore tends to zero
along a sequence of times that tends to `T`.  The existence of a solution is not proved here.
-/

open MeasureTheory Set Filter Topology Laplacian
open scoped Topology

namespace ShenWork.HigherDim

/-- Constancy outside an interior compact set gives local constancy at the frontier. -/
private lemma nsp_eventually_constant {n : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : ℝ}
    (hf : ∀ x, x ∉ K → f x = z) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier Ω) :
    f =ᶠ[𝓝 x] fun _ => z := by
  have hxΩ : x ∉ Ω := by
    rw [hΩ.frontier_eq] at hx
    exact hx.2
  have hxK : x ∈ Kᶜ := fun h => hxΩ (hKΩ h)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
  exact hf y hy

/-- Constancy off an interior compact set makes both derivatives vanish at the frontier. -/
private lemma nsp_boundary_zero {n : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : ℝ}
    (hf : ∀ x, x ∉ K → f x = z) :
    ∀ x ∈ frontier Ω, fderiv ℝ f x = 0 ∧
      fderivWithin ℝ f (closure Ω) x = 0 := by
  intro x hx
  have he := nsp_eventually_constant hΩ hK hKΩ hf hx
  constructor
  · simpa using (he.fderiv_eq (𝕜 := ℝ))
  · simpa using (he.fderivWithin_eq_of_nhds (𝕜 := ℝ) (s := closure Ω))

/-- The Laplacian of a twice continuously differentiable function is continuous. -/
private lemma nsp_continuous_laplacian {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (Δ g) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finsetSum _ ?_
  intro i _
  exact (hg.continuous_iteratedFDeriv' (m := 2)).eval_const _

/-- A bounded domain admits uniform bounds for the initial profile and its Laplacian. -/
private lemma nsp_data_bounds {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) :
    ∃ M B : ℝ, 3 ≤ M ∧ 0 ≤ B ∧
      (∀ x ∈ closure Ω, g x + 3 ≤ M) ∧ (∀ x ∈ Ω, Δ g x ≤ B) := by
  obtain ⟨M₀, hM₀⟩ :=
    hΩ.isCompact_closure.bddAbove_image hg.continuous.continuousOn
  obtain ⟨B₀, hB₀⟩ :=
    hΩ.isCompact_closure.bddAbove_image
      (nsp_continuous_laplacian hg).continuousOn
  refine ⟨max 0 M₀ + 3, max 0 B₀, ?_, le_max_left _ _, ?_, ?_⟩
  · have h := le_max_left (0 : ℝ) M₀
    linarith only [h]
  · intro x hx
    have h₁ := hM₀ (mem_image_of_mem g hx)
    have h₂ := le_max_right (0 : ℝ) M₀
    linarith only [h₁, h₂]
  · intro x hx
    exact (hB₀ (mem_image_of_mem (Δ g) (subset_closure hx))).trans
      (le_max_right _ _)

/-- A positive scale makes three prescribed linear expressions uniformly small. -/
private theorem nsp_small (A B C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ s : ℝ, 0 < s ∧ s < d ∧ A * s < d ∧ B * s < d ∧ C * s < d := by
  let H : ℝ := |A| + |B| + |C| + 1
  obtain ⟨s, hs, hbound⟩ := exists_pos_mul_lt hd H
  have h1 : 1 ≤ H := by
    dsimp [H]
    linarith only [abs_nonneg A, abs_nonneg B, abs_nonneg C]
  have hA : A ≤ H := by
    dsimp [H]
    linarith only [le_abs_self A, abs_nonneg B, abs_nonneg C]
  have hB : B ≤ H := by
    dsimp [H]
    linarith only [abs_nonneg A, le_abs_self B, abs_nonneg C]
  have hC : C ≤ H := by
    dsimp [H]
    linarith only [abs_nonneg A, abs_nonneg B, le_abs_self C]
  refine ⟨s, hs, ?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right h1 hs.le
    nlinarith only [h, hbound]
  · exact (mul_le_mul_of_nonneg_right hA hs.le).trans_lt hbound
  · exact (mul_le_mul_of_nonneg_right hB hs.le).trans_lt hbound
  · exact (mul_le_mul_of_nonneg_right hC hs.le).trans_lt hbound

/-- Choose the coefficient of the spatial barrier below two positive thresholds. -/
private theorem nsp_theta (A B : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ θ : ℝ, 0 < θ ∧ θ * A ≤ a ∧ θ * B ≤ b := by
  obtain ⟨θ, hθ, _, hA, hB, _⟩ :=
    nsp_small A B 0 (d := min a b) (by positivity)
  refine ⟨θ, hθ, ?_, ?_⟩
  · rw [mul_comm]
    exact (lt_min_iff.mp hA).1.le
  · rw [mul_comm]
    exact (lt_min_iff.mp hB).2.le

/-- Choose the stopping time before selecting the positive initial lift. -/
private theorem nsp_time (a L C : ℝ) {T₁ b₀ δ η : ℝ}
    (hT₁ : 0 < T₁) (hb₀ : 0 < b₀) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < T₁ ∧ a * τ ≤ 1 ∧ L * τ < b₀ / 2 ∧
      C * τ ≤ δ / 2 ∧ L * τ ≤ δ / 2 ∧ L * τ ≤ η / 2 := by
  obtain ⟨τ, hτ, ht, ha, hL, hC⟩ :=
    nsp_small a L C
      (d := min T₁ (min 1 (min (b₀ / 2) (min (δ / 2) (η / 2)))))
      (by positivity)
  simp only [lt_min_iff] at ht ha hL hC
  exact ⟨τ, hτ, ht.1, ha.2.1.le, hL.2.2.1, hC.2.2.2.1.le,
    hL.2.2.2.1.le, hL.2.2.2.2.le⟩

/-- Choose the initial lift after the stopping time and its barrier threshold. -/
private theorem nsp_lift (C : ℝ) {w b₀ δ η : ℝ}
    (hw : 0 < w) (hb₀ : 0 < b₀) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε < w ∧ ε < b₀ / 2 ∧
      C * ε ≤ δ / 2 ∧ ε ≤ δ / 2 ∧ ε ≤ η / 2 := by
  obtain ⟨ε, hε, he, hC, _, _⟩ :=
    nsp_small C 0 0
      (d := min 1 (min w (min (b₀ / 2) (min (δ / 2) (η / 2)))))
      (by positivity)
  simp only [lt_min_iff] at he hC
  exact ⟨ε, hε, he.1.le, he.2.1, he.2.2.1, hC.2.2.2.1.le,
    he.2.2.2.1.le, he.2.2.2.2.le⟩

/-- Choose the stopping time and lift with all bounds used by the flat-core argument. -/
private theorem nsp_constants (a L C q : ℝ) {T₁ b₀ δ η σ : ℝ}
    (hT₁ : 0 < T₁) (hb₀ : 0 < b₀) (hδ : 0 < δ) (hη : 0 < η)
    (hσ : 0 < σ) :
    ∃ τ ε : ℝ, 0 < τ ∧ τ < T₁ ∧ a * τ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      ε < (σ * τ) ^ q ∧ C * (ε + τ) ≤ δ ∧ ε + L * τ ≤ δ ∧
      ε + L * τ ≤ η ∧ ε + L * τ < b₀ := by
  obtain ⟨τ, hτ, hτT, haτ, hLb, hCτ, hLδ, hLη⟩ :=
    nsp_time a L C hT₁ hb₀ hδ hη
  obtain ⟨ε, hε, hε1, hεw, hεb, hCε, hεδ, hεη⟩ :=
    nsp_lift C (Real.rpow_pos_of_pos (mul_pos hσ hτ) q) hb₀ hδ hη
  refine ⟨τ, ε, hτ, hτT, haτ, hε, hε1, hεw, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hCε, hCτ]
  · linarith only [hεδ, hLδ]
  · linarith only [hεη, hLη]
  · linarith only [hεb, hLb]

/-- A continuous function on a product has continuous slices. -/
private theorem nsp_slice_continuous {n : ℕ}
    {S : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (S ×ˢ Ω)) {t : ℝ} (ht : t ∈ S) :
    ContinuousOn (u t) Ω := by
  exact hu.comp (continuousOn_const.prodMk continuousOn_id)
    (fun x hx => ⟨ht, hx⟩)

/-- A linear upper bound and a lower mass bound control the integral of the difference. -/
private theorem nsp_mass_estimate {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hcΩ : IsCompact (closure Ω))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {ε L t H : ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (ht : 0 ≤ t) (hH : 0 ≤ H)
    (hupper : ∀ x ∈ Ω, f x ≤ g x + ε + L * t)
    (hmass : (∫ x in Ω, g x + ε) - H * volume.real Ω * t ≤ (∫ x in Ω, f x)) :
    (∫ x in Ω, |f x - g x|) ≤
      ((2 + 2 * L + H) * volume.real Ω) * (ε + t) := by
  have hfi : IntegrableOn f Ω :=
    (hf.integrableOn_compact hcΩ).mono_set subset_closure
  have hgi : IntegrableOn g Ω :=
    (hg.integrableOn_compact hcΩ).mono_set subset_closure
  have hci (c : ℝ) : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => c) Ω := by
    have hc : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin n) => c) (closure Ω) :=
      continuousOn_const
    exact (hc.integrableOn_compact hcΩ).mono_set subset_closure
  have hw : IntegrableOn (fun x => f x - g x) Ω := hfi.sub' hgi
  have hvol : 0 ≤ volume.real Ω := measureReal_nonneg
  have hεL : 0 ≤ ε + L * t := by positivity
  have hshift : (∫ x in Ω, g x + ε) =
      (∫ x in Ω, g x) + ε * volume.real Ω := by
    rw [integral_add hgi (hci ε), setIntegral_const, smul_eq_mul]
    ring
  rw [hshift] at hmass
  have hbound : (∫ x in Ω, |f x - g x|) ≤
      2 * (ε + L * t) * volume.real Ω -
        ((∫ x in Ω, f x) - (∫ x in Ω, g x)) := by
    calc
      (∫ x in Ω, |f x - g x|) ≤
          (∫ x in Ω, 2 * (ε + L * t) - (f x - g x)) := by
        apply setIntegral_mono_on hw.abs ((hci _).sub' hw) hΩ
        intro x hx
        have hx' := hupper x hx
        exact abs_le.mpr ⟨by linarith only [hεL], by linarith only [hx']⟩
      _ = _ := by
        rw [integral_sub (hci _) hw, integral_sub hfi hgi,
          setIntegral_const, smul_eq_mul]
        ring
  have hcoeff : 2 * (ε + L * t) + H * t ≤
      (2 + 2 * L + H) * (ε + t) := by
    nlinarith only [ht, mul_nonneg hL hε, mul_nonneg hH hε]
  calc
    (∫ x in Ω, |f x - g x|) ≤
        (2 * (ε + L * t) + H * t) * volume.real Ω := by
      nlinarith only [hbound, hmass, mul_nonneg hε hvol]
    _ ≤ ((2 + 2 * L + H) * (ε + t)) * volume.real Ω :=
      mul_le_mul_of_nonneg_right hcoeff hvol
    _ = ((2 + 2 * L + H) * volume.real Ω) * (ε + t) := by ring

/-- The supplied comparison theorem bounds a solution and makes its signal nonnegative. -/
private theorem nsp_linear {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) {g : EuclideanSpace ℝ (Fin n) → ℝ} {A B K L M ε T : ℝ}
    (hg : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hgA : ∀ x, ‖fderiv ℝ g x‖ ≤ A * g x ^ (1 - P.m))
    (hgB : ∀ x ∈ Ω, Δ g x ≤ B) (hgM : ∀ x ∈ closure Ω, g x + 3 ≤ M)
    (hgn : ∀ x ∈ frontier Ω, fderiv ℝ g x = 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hL0 : 0 ≤ L)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : B + P.χ * K * (P.m * A + M ^ P.m) + P.a * M < L)
    (hLT : L * T ≤ 1)
    (hbound : ∀ f w : EuclideanSpace ℝ (Fin n) → ℝ, IsSignal Ω φ P f w →
      (∀ x ∈ closure Ω, 0 ≤ f x ∧ f x ≤ M) →
      (∀ x ∈ closure Ω, 0 ≤ w x) ∧
      ∀ x ∈ Ω, ‖signalField P w x‖ ≤ K ∧ |signalDivergence P f w x| ≤ K)
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : IsSolution Ω φ P T (fun x => g x + ε) u v) :
    (∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ g x + ε + L * t) ∧
    (∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω, 0 ≤ v t x) := by
  have hlinear : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω,
      u t x ≤ g x + ε + L * t := by
    refine le_initial_add_linear (α := P.α)
      (G := fun t => signalField P (v t))
      (D := fun t => signalDivergence P (u t) (v t))
      hΩ P.χ_pos.le P.m_pos P.m_lt_one P.a_nonneg P.b_nonneg
      hA hB hK hε hε1 hL hLT hg hg0 hgA hgB hgM hgn
      hs.continuousOn hs.initial hs.pos hs.contDiffOn ?_ hs.neumann ?_ ?_
    · intro t ht x hx
      exact hs.differentiableAt t ht x (subset_closure hx)
    · intro t ht hu x hx
      exact (hbound (u t) (v t) (hs.signal t ht)
        (fun y hy => ⟨(hs.pos t ⟨ht.1.le, ht.2⟩ y hy).le, hu y hy⟩)).2 x hx
    · intro t ht hu x hx
      apply IsSolution.equation_expanded hΩ hs ht ?_ hx
      intro y hy
      exact (hbound (u t) (v t) (hs.signal t ht)
        (fun z hz => ⟨(hs.pos t ⟨ht.1.le, ht.2⟩ z hz).le, hu z hz⟩)).1
        y (subset_closure hy)
  have hMsol : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M := by
    intro t ht x hx
    have hLt := mul_le_mul_of_nonneg_left ht.2.le hL0
    have hxM := hgM x hx
    have hxu := hlinear t ht x hx
    linarith only [hLt, hLT, hε1, hxM, hxu]
  refine ⟨hlinear, hMsol, ?_⟩
  intro t ht
  exact (hbound (u t) (v t) (hs.signal t ht)
    (fun x hx => ⟨(hs.pos t ⟨ht.1.le, ht.2⟩ x hx).le,
      hMsol t ⟨ht.1.le, ht.2⟩ x hx⟩)).1

/-- Some smooth, strictly positive initial data have no positive solution past a fixed time. -/
theorem no_solution_past {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) :
    ∃ (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ε τ M : ℝ),
      ContDiff ℝ 2 u₀ ∧ 0 < ε ∧ (∀ x, ε ≤ u₀ x) ∧ NeumannBC Ω φ u₀ ∧ 0 < τ ∧
      ∀ (T : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ), IsSolution Ω φ P T u₀ u v →
        T ≤ τ ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M := by
  classical
  obtain ⟨x₀, hx₀⟩ := hΩ.isConnected.nonempty
  obtain ⟨V, g, r, c, A, K₀, v₁, g₁, hr, hc, hA, _, hK₀, hKΩ, hballK,
    hV, hg, hg0, _, hconst, hgA, hgball, hVeq, hV₀, hV₁, hout⟩ :=
    exists_vanishing_data hn P.μ_pos P.ν_pos P.γ_pos P.m_pos P.m_lt_one hΩ.isOpen hx₀
  have hball : Metric.closedBall x₀ r ⊆ Ω := hballK.trans hKΩ
  have hVbd := nsp_boundary_zero hΩ.isOpen hK₀ hKΩ
    (fun x hx => (hconst x hx).1)
  have hgbd := nsp_boundary_zero hΩ.isOpen hK₀ hKΩ
    (fun x hx => (hconst x hx).2)
  have hsig : IsSignal Ω φ P g V := by
    refine ⟨hV.contDiffOn, ?_, ?_⟩
    · intro x hx
      rw [(hVbd x hx).2]
      simp
    · intro x hx
      linarith only [hVeq x]
  obtain ⟨M, B, hM3, hB, hgM, hgB⟩ := nsp_data_bounds hΩ.isBounded hg
  have hM0 : 0 ≤ M := by linarith only [hM3]
  have hgM' : ∀ x ∈ closure Ω, 0 ≤ g x ∧ g x ≤ M := by
    intro x hx
    exact ⟨hg0 x, by linarith only [hgM x hx]⟩
  obtain ⟨K, hK, hbound⟩ := exists_signal_bound hΩ P hM0
  let L : ℝ := |B + P.χ * K * (P.m * A + M ^ P.m) + P.a * M| + 1
  have hL1 : 1 ≤ L := by
    dsimp [L]
    linarith only [abs_nonneg (B + P.χ * K * (P.m * A + M ^ P.m) + P.a * M)]
  have hL : 0 < L := by linarith only [hL1]
  have hLbig : B + P.χ * K * (P.m * A + M ^ P.m) + P.a * M < L := by
    dsimp [L]
    linarith only [le_abs_self (B + P.χ * K * (P.m * A + M ^ P.m) + P.a * M)]
  let T₁ : ℝ := 1 / L
  have hT₁ : 0 < T₁ := by dsimp [T₁]; positivity
  let H : ℝ := P.b * M ^ (1 + P.α)
  have hH : 0 ≤ H := mul_nonneg P.b_nonneg (Real.rpow_nonneg hM0 _)
  let C₁ : ℝ := (2 + 2 * L + H) * volume.real Ω
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    exact mul_nonneg (by linarith only [hL, hH]) measureReal_nonneg
  obtain ⟨ρ, R, d, c', η, hρ, hρR, hR, hd, hc', hη, hgeo⟩ :=
    exists_core_geometry P hV (r := r / 2) (by linarith only [hr]) hc hV₀ hV₁
      (fun x hx => hout x (Metric.closedBall_subset_closedBall (by linarith only [hr]) hx))
  have hRr : R ≤ r := by linarith only [hr, hR]
  have hBR : Metric.closedBall x₀ R ⊆ Ω :=
    (Metric.closedBall_subset_closedBall hRr).trans hball
  have hBoR : Metric.ball x₀ R ⊆ Ω := Metric.ball_subset_closedBall.trans hBR
  obtain ⟨δ, hδpos, hδ⟩ :=
    exists_signal_close hΩ P hr hη hball hsig hg.continuous.continuousOn hgM' hgball
  let σ : ℝ := P.χ * (1 - P.m) * d / 4
  have hm : 0 < 1 - P.m := sub_pos.mpr P.m_lt_one
  have hσ : 0 < σ := by
    dsimp [σ]
    exact div_pos (mul_pos (mul_pos P.χ_pos hm) hd) (by norm_num)
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ :=
    nsp_theta
      (6 * R * (R ^ 2 - ρ ^ 2) ^ 2)
      (6 * (n : ℝ) * (R ^ 2 - ρ ^ 2) ^ 2 +
        24 * R ^ 2 * (R ^ 2 - ρ ^ 2) +
        P.a * (1 - P.m) * (R ^ 2 - ρ ^ 2) ^ 3)
      (show 0 < P.χ * (1 - P.m) * c' / 2 by
        exact div_pos (mul_pos (mul_pos P.χ_pos hm) hc') (by norm_num)) hσ
  let q : ℝ := 1 / (1 - P.m)
  have hq : 0 < q := by dsimp [q]; positivity
  have hgap : 0 < R ^ 2 - ρ ^ 2 := by
    have hprod : 0 < (R - ρ) * (R + ρ) :=
      mul_pos (sub_pos.mpr hρR) (by linarith only [hρ, hρR])
    nlinarith only [hprod]
  let b₀ : ℝ := (θ * (R ^ 2 - ρ ^ 2) ^ 3) ^ q
  have hb₀ : 0 < b₀ := Real.rpow_pos_of_pos (by positivity) q
  obtain ⟨τ, ε, hτ, hτT₁, haτ, hε, hε1, hεw, hmassSmall,
    hδsmall, hηsmall, hsideSmall⟩ :=
    nsp_constants (P.a * (1 - P.m)) L C₁ q hT₁ hb₀ hδpos hη hσ
  have hu₀n : NeumannBC Ω φ (fun x => g x + ε) := by
    have hb := nsp_boundary_zero hΩ.isOpen hK₀ hKΩ
      (f := fun x => g x + ε) (z := g₁ + ε)
      (fun x hx => congrArg (fun z : ℝ => z + ε) (hconst x hx).2)
    intro x hx
    rw [(hb x hx).2]
    simp
  refine ⟨(fun x => g x + ε), ε, τ, M, hg.add contDiff_const, hε,
    (fun x => by linarith only [hg0 x]), hu₀n, hτ, ?_⟩
  intro T u v hsol
  let S : ℝ := min T T₁
  have hs : IsSolution Ω φ P S (fun x => g x + ε) u v :=
    hsol.mono (min_le_left T T₁)
  have hLS : L * S ≤ 1 := by
    calc
      L * S ≤ L * T₁ := mul_le_mul_of_nonneg_left (min_le_right T T₁) hL.le
      _ = 1 := by dsimp [T₁]; field_simp [hL.ne']
  obtain ⟨hlin, huM, hv⟩ :=
    nsp_linear hΩ P hg hg0 hgA hgB hgM (fun x hx => (hgbd x hx).1)
      hA hB hK hL.le hε hε1 hLbig hLS hbound hs
  have hl1 (t : ℝ) (ht : t ∈ Ico 0 S) :
      (∫ x in Ω, |u t x - g x|) ≤ C₁ * (ε + t) := by
    exact nsp_mass_estimate hΩ.isOpen.measurableSet hΩ.isBounded.isCompact_closure
      (nsp_slice_continuous hs.continuousOn ht) hg.continuous.continuousOn
      hε.le hL.le ht.1 hH
      (fun x hx => hlin t ht x (subset_closure hx))
      (IsSolution.mass_ge hΩ hs hv huM t ht)
  have hTτ : T ≤ τ := by
    by_contra hnot
    have hτT : τ < T := lt_of_not_ge hnot
    have hτS : τ < S := lt_min hτT hτT₁
    have hlocal (t : ℝ) (ht : t ∈ Icc 0 τ)
        (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall x₀ r) :
        u t x ≤ ε + L * τ := by
      have hu := hlin t ⟨ht.1, lt_of_le_of_lt ht.2 hτS⟩ x (subset_closure (hball hx))
      rw [hgball x hx, zero_add] at hu
      have hLt := mul_le_mul_of_nonneg_left ht.2 hL.le
      linarith only [hu, hLt]
    have hclose (t : ℝ) (ht : t ∈ Ioo 0 τ) :
        (∀ x ∈ closure Ω, |v t x - V x| ≤ η) ∧
        ∀ x ∈ Metric.ball x₀ (r / 2), ‖gradient (v t) x - gradient V x‖ ≤ η := by
      have htS : t ∈ Ioo 0 S := ⟨ht.1, lt_trans ht.2 hτS⟩
      have htS0 : t ∈ Ico 0 S := ⟨htS.1.le, htS.2⟩
      apply hδ (u t) (v t) (hs.signal t htS)
        (nsp_slice_continuous hs.continuousOn htS0)
        (fun x hx => ⟨(hs.pos t htS0 x hx).le, huM t htS0 x hx⟩)
      · calc
          (∫ x in Ω, |u t x - g x|) ≤ C₁ * (ε + t) := hl1 t htS0
          _ ≤ C₁ * (ε + τ) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht.2]) hC₁
          _ ≤ δ := hmassSmall
      · intro x hx
        exact (hlocal t ⟨ht.1.le, ht.2.le⟩ x
          (Metric.ball_subset_closedBall hx)).trans hδsmall
    have hcore (t : ℝ) (ht : t ∈ Ioo 0 τ)
        (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball x₀ R) :
        d ≤ signalDivergence P (u t) (v t) x ∧
        (ρ ≤ ‖x - x₀‖ →
          c' * ‖x - x₀‖ ≤ inner ℝ (signalField P (v t) x) (x - x₀)) := by
      have htS : t ∈ Ioo 0 S := ⟨ht.1, lt_trans ht.2 hτS⟩
      have hxC : x ∈ closure Ω := subset_closure (hBoR hx)
      have hcl := hclose t ht
      exact hgeo x hx (v t x) (u t x) (gradient (v t) x)
        (hv t htS x hxC) (hcl.1 x hxC)
        (hcl.2 x (Metric.ball_subset_ball hR.le hx))
        (hs.pos t ⟨htS.1.le, htS.2⟩ x hxC).le
        ((hlocal t ⟨ht.1.le, ht.2.le⟩ x
          (Metric.closedBall_subset_closedBall hRr
            (Metric.ball_subset_closedBall hx))).trans hηsmall)
    refine FlatCore.false_of_flat_core (n := n) (x₀ := x₀) (σ := σ) (u := u)
      (α := P.α)
      (G := fun t => signalField P (v t))
      (D := fun t => signalDivergence P (u t) (v t))
      hρ hρR P.χ_pos P.m_pos P.m_lt_one P.a_nonneg P.b_nonneg
      hd hθ hτ rfl hθ₁ hθ₂ haτ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply hs.continuousOn.mono
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨⟨ht.1, lt_of_le_of_lt ht.2 hτS⟩, subset_closure (hBR hx)⟩
    · intro t ht x hx
      exact hs.pos t ⟨ht.1, lt_of_le_of_lt ht.2 hτS⟩ x (subset_closure (hBR hx))
    · intro t ht x hx
      exact (hs.contDiffOn t ⟨ht.1, lt_trans ht.2 hτS⟩).contDiffAt
        (mem_of_superset (hΩ.isOpen.mem_nhds (hBoR hx)) subset_closure)
    · intro t ht x hx
      exact hs.differentiableAt t ⟨ht.1, lt_trans ht.2 hτS⟩ x
        (subset_closure (hBoR hx))
    · intro t ht x hx
      have htS : t ∈ Ioo 0 S := ⟨ht.1, lt_trans ht.2 hτS⟩
      exact IsSolution.equation_expanded hΩ hs htS
        (fun y hy => hv t htS y (subset_closure hy)) (hBoR hx)
    · intro t ht x hx
      exact (hcore t ht x hx).1
    · intro t ht x hx
      exact (hcore t ht x hx).2
    · intro x hx
      rw [hs.initial x (subset_closure (hBR hx)),
        hgball x (Metric.closedBall_subset_closedBall hRr hx), zero_add]
      have hbase : σ * τ ≤ θ * FlatCore.coreProfile ρ x₀ x + σ * τ := by
        have hp := mul_nonneg hθ.le (FlatCore.coreProfile_nonneg ρ x₀ x)
        linarith only [hp]
      exact hεw.trans_le (Real.rpow_le_rpow (mul_pos hσ hτ).le hbase hq.le)
    · intro t ht x hx
      exact (hlocal t ht x
        (Metric.closedBall_subset_closedBall hRr
          (Metric.sphere_subset_closedBall hx))).trans_lt hsideSmall
  refine ⟨hTτ, ?_⟩
  intro t ht x hx
  have htS : t ∈ Ico 0 S :=
    ⟨ht.1, lt_min ht.2 (lt_trans ht.2 (lt_of_le_of_lt hTτ hτT₁))⟩
  exact huM t htS x hx

/-- Finite-time vanishing under the continuation alternative.  Suppose that a solution on
`[0, T)` is unbounded near `T` or takes arbitrarily small values near `T`.  For the initial
value constructed here, `T ≤ τ` and the second case holds. -/
theorem finite_time_vanishing {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) :
    ∃ (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ε τ : ℝ),
      ContDiff ℝ 2 u₀ ∧ 0 < ε ∧ (∀ x, ε ≤ u₀ x) ∧ NeumannBC Ω φ u₀ ∧ 0 < τ ∧
      ∀ (T : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ), 0 < T →
        IsSolution Ω φ P T u₀ u v →
        ((∀ K : ℝ, ∀ s ∈ Ico 0 T, ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, K < u t x) ∨
          (∀ δ > 0, ∀ s ∈ Ico 0 T, ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, u t x < δ)) →
        T ≤ τ ∧ ∀ δ > 0, ∀ s ∈ Ico 0 T, ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, u t x < δ := by
  obtain ⟨u₀, ε, τ, M, hu₀, hε, hlow, hbc, hτ, hsol⟩ := no_solution_past hn hΩ P
  refine ⟨u₀, ε, τ, hu₀, hε, hlow, hbc, hτ, fun T u v hT h halt => ?_⟩
  obtain ⟨hTτ, hM⟩ := hsol T u v h
  refine ⟨hTτ, halt.resolve_left fun hunb => ?_⟩
  obtain ⟨t, ht, x, hx, hlt⟩ := hunb M 0 ⟨le_rfl, hT⟩
  exact absurd (hM t ⟨ht.1.le, ht.2⟩ x hx) (not_le.2 hlt)

end ShenWork.HigherDim
