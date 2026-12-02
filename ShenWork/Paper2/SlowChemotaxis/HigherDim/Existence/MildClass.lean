import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Nonlinearity

/-!
# The constructed positive mild class

The class records the exact Duhamel identity, first-order continuity for
positive times, and the weighted gradient bound on each initial prefix.
It does not assume the second-order bootstrap or endpoint alternative.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- A positive mild solution on the half-open interval used by the final predicate. -/
structure IsMildSolution (H : NeumannHeat Ω φ) (P : Parameters)
    (T : ℝ) (f : KFun Ω) (U : ℝ → KFun Ω) : Prop where
  /-- The exact initial value. -/
  initial : U 0 = f
  /-- Value-space continuity includes the initial time. -/
  continuous : ContinuousOn U (Ico 0 T)
  /-- Strict positivity on the entire half-open interval. -/
  positive : ∀ t ∈ Ico 0 T, ∀ x : ↥(closure Ω), 0 < U t x
  /-- First-order regularity at positive times. -/
  c1 : ∀ t ∈ Ioo 0 T, C1Regular Ω (ambient Ω (U t))
  /-- Positive-time continuity in the concrete first-order norm. -/
  c1_continuous : ∀ t ∈ Ioo 0 T,
    Tendsto (fun s => c1Norm Ω (ambient Ω (U s - U t)))
      (𝓝[Ioo 0 T] t) (𝓝 0)
  /-- The initial gradient singularity is at most the heat scale on every prefix. -/
  weighted : ∀ S : ℝ, 0 < S → S < T →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 S,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (U t))) ≤ A
  /-- The exact value-space Duhamel equation. -/
  mild : ∀ t ∈ Ico 0 T,
    U t = H.op t f +
      ∫ s in Ioo (0 : ℝ) t, H.op (t - s) (nonlinearForcing H P (U s))

/-- Compact initial prefixes lie in a common positive value band. -/
theorem mild_prefix_band
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hS : 0 ≤ S) (hST : S < T) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ M ∧
      ∀ t ∈ Icc 0 S, InValueBand δ M (U t) := by
  letI : CompactSpace (↥(closure Ω)) :=
    isCompact_iff_compactSpace.mp (compact_closure hΩ)
  let K : Set (ℝ × ↥(closure Ω)) := Icc 0 S ×ˢ univ
  let F : ℝ × ↥(closure Ω) → ℝ := fun p => U p.1 p.2
  have hsub : Icc 0 S ⊆ Ico 0 T := by
    intro t ht
    exact ⟨ht.1, ht.2.trans_lt hST⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨x₀, hx₀⟩ := domain_nonempty hΩ
  have hKn : K.Nonempty :=
    ⟨(0, ⟨x₀, subset_closure hx₀⟩), ⟨⟨le_rfl, hS⟩, mem_univ _⟩⟩
  have hF : ContinuousOn F K := by
    have hfst : ContinuousOn (fun p : ℝ × ↥(closure Ω) => U p.1) K :=
      (hU.continuous.mono hsub).comp continuous_fst.continuousOn
        (fun p hp => hp.1)
    exact hfst.eval continuous_snd.continuousOn
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hKn hF
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hKn hF
  have hpos : 0 < F p := hU.positive p.1 (hsub hp.1) p.2
  refine ⟨F p, F q, hpos, isMinOn_iff.mp hmin q hq, ?_⟩
  intro t ht x
  have htx : (t, x) ∈ K := ⟨ht, mem_univ _⟩
  exact ⟨isMinOn_iff.mp hmin (t, x) htx, isMaxOn_iff.mp hmax (t, x) htx⟩


open InnerProductSpace
open scoped BigOperators

/-- The concrete supremum bounds every norm on the closure when it is finite. -/
private lemma mc_point_le_sup {Y : Type*} [NormedAddCommGroup Y]
    {F : E n → Y} (hF : ValuesBounded Ω F) {x : E n} (hx : x ∈ closure Ω) :
    ‖F x‖ ≤ supNorm Ω F := by
  change ‖F x‖ ≤ sSup (normValues Ω F)
  apply le_csSup hF
  exact Set.mem_insert_iff.mpr (Or.inr ⟨x, hx, rfl⟩)

/-- The insertion of zero makes each finite concrete supremum nonnegative. -/
private lemma mc_sup_nonneg {Y : Type*} [NormedAddCommGroup Y]
    {F : E n → Y} (hF : ValuesBounded Ω F) : 0 ≤ supNorm Ω F := by
  change 0 ≤ sSup (normValues Ω F)
  exact le_csSup hF (by simp [normValues])

/-- Differences of bounded fields are bounded, so their concrete suprema apply pointwise. -/
private lemma mc_point_sub_le {Y : Type*} [NormedAddCommGroup Y]
    {F G : E n → Y} (hF : ValuesBounded Ω F) (hG : ValuesBounded Ω G)
    {x : E n} (hx : x ∈ closure Ω) :
    ‖F x - G x‖ ≤ supNorm Ω (fun y => F y - G y) := by
  have hbd : ValuesBounded Ω (fun y => F y - G y) := by
    change BddAbove (normValues Ω (fun y => F y - G y))
    refine ⟨supNorm Ω F + supNorm Ω G, ?_⟩
    intro r hr
    change r ∈ insert 0 {q | ∃ y ∈ closure Ω, q = ‖F y - G y‖} at hr
    rcases Set.mem_insert_iff.mp hr with h0 | hrest
    · rw [h0]
      exact add_nonneg (mc_sup_nonneg hF) (mc_sup_nonneg hG)
    · rcases hrest with ⟨y, hy, rfl⟩
      exact (norm_sub_le _ _).trans
        (add_le_add (mc_point_le_sup hF hy) (mc_point_le_sup hG hy))
  exact mc_point_le_sup hbd hx

/-- A dimension-dependent bound for the finite sum defining the within gradient. -/
private noncomputable def mcGradFactor (n : ℕ) : ℝ :=
  ∑ i : Fin n, ‖basisVector i‖ * ‖basisVector i‖

/-- The finite-dimensional gradient factor is nonnegative. -/
private lemma mc_gradFactor_nonneg (n : ℕ) : 0 ≤ mcGradFactor n := by
  unfold mcGradFactor
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The first derivative trace controls the norm of the within gradient. -/
private lemma mc_grad_le {f : Scalar n}
    (hf : ValuesBounded Ω (dWithin Ω f)) {x : E n} (hx : x ∈ closure Ω) :
    ‖gradWithin Ω f x‖ ≤ supNorm Ω (dWithin Ω f) * mcGradFactor n := by
  have hD := mc_point_le_sup hf hx
  unfold gradWithin
  calc
    ‖∑ i : Fin n, (dWithin Ω f x (basisVector i)) • basisVector i‖ ≤
        ∑ i : Fin n, ‖(dWithin Ω f x (basisVector i)) • basisVector i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin n, supNorm Ω (dWithin Ω f) * (‖basisVector i‖ * ‖basisVector i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have h₁ := (dWithin Ω f x).le_opNorm (basisVector i)
      have h₂ := mul_le_mul_of_nonneg_right hD (norm_nonneg (basisVector i))
      have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) (norm_nonneg (basisVector i))
      simpa only [mul_assoc] using h₃
    _ = _ := by rw [mcGradFactor, Finset.mul_sum]

/-- Zero ambient representatives commute with subtraction, including outside the closure. -/
private lemma mc_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]

/-- The difference of two first-order slices has the required finite derivative trace. -/
private lemma mc_c1_sub (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : KFun Ω} (hf : C1Regular Ω (ambient Ω f))
    (hg : C1Regular Ω (ambient Ω g)) :
    C1Regular Ω (ambient Ω (f - g)) := by
  apply c1Regular_of_contDiffOn hΩ
  rw [mc_ambient_sub]
  exact hf.1.sub hg.1

/-- Unique within derivatives make the gradient linear on first-order slices. -/
private lemma mc_grad_sub (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : KFun Ω} (hf : C1Regular Ω (ambient Ω f))
    (hg : C1Regular Ω (ambient Ω g)) {x : E n} (hx : x ∈ closure Ω) :
    gradWithin Ω (ambient Ω (f - g)) x =
      gradWithin Ω (ambient Ω f) x - gradWithin Ω (ambient Ω g) x := by
  have hd : dWithin Ω (ambient Ω (f - g)) x =
      dWithin Ω (ambient Ω f) x - dWithin Ω (ambient Ω g) x := by
    rw [mc_ambient_sub]
    exact fderivWithin_sub (uniqueDiffOn_closure hΩ x hx)
      (hf.1.differentiableOn_one x hx) (hg.1.differentiableOn_one x hx)
  simp only [gradWithin, hd, ContinuousLinearMap.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- The inner positive band is contained in the wider coefficient band. -/
private lemma mc_widen_band {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f) :
    InValueBand (δ / 2) (2 * M) f := by
  intro x
  have hx := hf x
  exact ⟨by linarith only [hδ, hx.1], by linarith only [hδ, hδM, hx.2]⟩

/-- The coefficient bounds give a forcing estimate linear in the first derivative norm. -/
private lemma mc_forcing_norm_le (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) {δ M : ℝ}
    (C : CoefficientBounds H P δ M) {f : KFun Ω}
    (hf : PositiveC1Slice f) (hfB : InValueBand (δ / 2) (2 * M) f) :
    ‖nonlinearForcing H P f‖ ≤
      C.B0 * (supNorm Ω (dWithin Ω (ambient Ω f)) * mcGradFactor n) + C.C0 := by
  have hB0 : 0 ≤ C.B0 := C.nonneg.1
  have hC0 : 0 ≤ C.C0 := C.nonneg.2.1
  have hD0 := mc_sup_nonneg hf.1.2.2
  have hN := mc_gradFactor_nonneg n
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  have hx : (x : E n) ∈ closure Ω := x.property
  have hc := C.bounds f hfB
  have hB := (mc_point_le_sup hc.1 hx).trans hc.2.2.1
  have hC := (mc_point_le_sup hc.2.1 hx).trans hc.2.2.2
  have hG := mc_grad_le hf.1.2.2 hx
  rw [nonlinearForcing_apply hn hΩ H P hf x, rawNonlinearForcing]
  calc
    ‖inner ℝ (driftValue H P f x) (gradWithin Ω (ambient Ω f) x) +
        reactionValue H P f x‖ ≤
        ‖inner ℝ (driftValue H P f x) (gradWithin Ω (ambient Ω f) x)‖ +
          ‖reactionValue H P f x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul hB hG (norm_nonneg _) hB0)) hC

/-- The forcing difference is controlled by the first-jet distance, with the second slice fixed. -/
private lemma mc_forcing_sub_le (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) {δ M : ℝ}
    (C : CoefficientBounds H P δ M) {f g : KFun Ω}
    (hf : PositiveC1Slice f) (hg : PositiveC1Slice g)
    (hfB : InValueBand (δ / 2) (2 * M) f)
    (hgB : InValueBand (δ / 2) (2 * M) g) :
    ‖nonlinearForcing H P f - nonlinearForcing H P g‖ ≤
      (C.B0 * mcGradFactor n +
        C.LB * (supNorm Ω (dWithin Ω (ambient Ω g)) * mcGradFactor n) + C.LC) *
        c1Norm Ω (ambient Ω (f - g)) := by
  let D : ℝ := c1Norm Ω (ambient Ω (f - g))
  let J : ℝ := supNorm Ω (dWithin Ω (ambient Ω g)) * mcGradFactor n
  have hreg := mc_c1_sub hΩ hf.1 hg.1
  have hvalue : ‖f - g‖ ≤ D := by
    have h := c1_controls_values hreg
    rw [(supNorm_ambient Ω (f - g)).2] at h
    exact h
  have hd : supNorm Ω (dWithin Ω (ambient Ω (f - g))) ≤ D := by
    change _ ≤ supNorm Ω (ambient Ω (f - g)) + _
    rw [(supNorm_ambient Ω (f - g)).2]
    linarith only [norm_nonneg (f - g)]
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hvalue
  have hN := mc_gradFactor_nonneg n
  have hJ0 : 0 ≤ J := mul_nonneg (mc_sup_nonneg hg.1.2.2) hN
  have hB0 : 0 ≤ C.B0 := C.nonneg.1
  have hLB : 0 ≤ C.LB := C.nonneg.2.2.1
  have hLC : 0 ≤ C.LC := C.nonneg.2.2.2
  change ‖nonlinearForcing H P f - nonlinearForcing H P g‖ ≤
    (C.B0 * mcGradFactor n + C.LB * J + C.LC) * D
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  have hx : (x : E n) ∈ closure Ω := x.property
  have hcf := C.bounds f hfB
  have hcg := C.bounds g hgB
  have hdiff := C.differences f g hfB hgB
  let Bf := driftValue H P f x
  let Bg := driftValue H P g x
  let Gf := gradWithin Ω (ambient Ω f) x
  let Gg := gradWithin Ω (ambient Ω g) x
  let Rf := reactionValue H P f x
  let Rg := reactionValue H P g x
  have hBf : ‖Bf‖ ≤ C.B0 := (mc_point_le_sup hcf.1 hx).trans hcf.2.2.1
  have hBd : ‖Bf - Bg‖ ≤ C.LB * D :=
    ((mc_point_sub_le hcf.1 hcg.1 hx).trans hdiff.1).trans
      (mul_le_mul_of_nonneg_left hvalue hLB)
  have hRd : ‖Rf - Rg‖ ≤ C.LC * D :=
    ((mc_point_sub_le hcf.2.1 hcg.2.1 hx).trans hdiff.2).trans
      (mul_le_mul_of_nonneg_left hvalue hLC)
  have hGg : ‖Gg‖ ≤ J := mc_grad_le hg.1.2.2 hx
  have hGd : ‖Gf - Gg‖ ≤ D * mcGradFactor n := by
    change ‖gradWithin Ω (ambient Ω f) x - gradWithin Ω (ambient Ω g) x‖ ≤ _
    rw [← mc_grad_sub hΩ hf.1 hg.1 hx]
    exact (mc_grad_le hreg.2.2 hx).trans (mul_le_mul_of_nonneg_right hd hN)
  change ‖nonlinearForcing H P f x - nonlinearForcing H P g x‖ ≤ _
  rw [nonlinearForcing_apply hn hΩ H P hf x, nonlinearForcing_apply hn hΩ H P hg x]
  change ‖inner ℝ Bf Gf + Rf - (inner ℝ Bg Gg + Rg)‖ ≤ _
  have heq : inner ℝ Bf Gf + Rf - (inner ℝ Bg Gg + Rg) =
      inner ℝ Bf (Gf - Gg) + inner ℝ (Bf - Bg) Gg + (Rf - Rg) := by
    rw [inner_sub_right, inner_sub_left]
    ring
  rw [heq]
  calc
    ‖inner ℝ Bf (Gf - Gg) + inner ℝ (Bf - Bg) Gg + (Rf - Rg)‖ ≤
        ‖inner ℝ Bf (Gf - Gg)‖ + ‖inner ℝ (Bf - Bg) Gg‖ + ‖Rf - Rg‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C.B0 * (D * mcGradFactor n) + (C.LB * D) * J + C.LC * D := by
      exact add_le_add (add_le_add
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul hBf hGd (norm_nonneg _) hB0))
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul hBd hGg (norm_nonneg _) (mul_nonneg hLB hD0)))) hRd
    _ = _ := by ring

/-- The nonlinear forcing is continuous on every compact positive-time slab. -/
theorem mild_forcing_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    ContinuousOn (fun t => nonlinearForcing H P (U t)) (Icc a b) := by
  obtain ⟨δ, M, hδ, hδM, hband⟩ :=
    mild_prefix_band hΩ H P hU (ha.le.trans hab) hbT
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hδ hδM
  have hsub : Icc a b ⊆ Ioo 0 T := by
    intro t ht
    exact ⟨ha.trans_le ht.1, ht.2.trans_lt hbT⟩
  have hslice (t : ℝ) (ht : t ∈ Icc a b) : PositiveC1Slice (U t) :=
    ⟨hU.c1 t (hsub ht), hU.positive t ⟨(hsub ht).1.le, (hsub ht).2⟩⟩
  have hb (t : ℝ) (ht : t ∈ Icc a b) : InValueBand (δ / 2) (2 * M) (U t) :=
    mc_widen_band hδ hδM (hband t ⟨ha.le.trans ht.1, ht.2⟩)
  intro t ht
  let J : ℝ := supNorm Ω (dWithin Ω (ambient Ω (U t))) * mcGradFactor n
  let L : ℝ := C.B0 * mcGradFactor n + C.LB * J + C.LC
  have hJ : 0 ≤ J :=
    mul_nonneg (mc_sup_nonneg (hslice t ht).1.2.2) (mc_gradFactor_nonneg n)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (add_nonneg (mul_nonneg C.nonneg.1 (mc_gradFactor_nonneg n))
      (mul_nonneg C.nonneg.2.2.1 hJ)) C.nonneg.2.2.2
  have hconv := (hU.c1_continuous t (hsub ht)).mono_left (nhdsWithin_mono t hsub)
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hL1 : 0 < L + 1 := by linarith only [hL]
  have hevt := Metric.tendsto_nhds.mp hconv (e / (L + 1)) (div_pos he hL1)
  have hmem : ∀ᶠ s in 𝓝[Icc a b] t, s ∈ Icc a b := self_mem_nhdsWithin
  filter_upwards [hmem, hevt] with s hs hs'
  let D : ℝ := c1Norm Ω (ambient Ω (U s - U t))
  have hsmall : |D| < e / (L + 1) := by
    simpa only [D, Real.dist_eq, sub_zero] using hs'
  have hsmall' : |D| * (L + 1) < e := (lt_div_iff₀ hL1).mp hsmall
  have hdiff : ‖nonlinearForcing H P (U s) - nonlinearForcing H P (U t)‖ ≤ L * D :=
    mc_forcing_sub_le hn hΩ H P C (hslice s hs) (hslice t ht) (hb s hs) (hb t ht)
  rw [dist_eq_norm]
  calc
    ‖nonlinearForcing H P (U s) - nonlinearForcing H P (U t)‖ ≤ L * D := hdiff
    _ ≤ L * |D| := mul_le_mul_of_nonneg_left (le_abs_self _) hL
    _ < e := by nlinarith only [hsmall', abs_nonneg D]

/-- The forcing has the integrable weighted growth required by Duhamel slicing. -/
theorem mild_prefix_forcing_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hS : 0 < S) (hST : S < T) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ t ∈ Ioc 0 S, ‖nonlinearForcing H P (U t)‖ ≤ A * t ^ (-(1 / 2 : ℝ)) + B := by
  obtain ⟨δ, M, hδ, hδM, hband⟩ := mild_prefix_band hΩ H P hU hS.le hST
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hδ hδM
  obtain ⟨W, hW0, hW⟩ := hU.weighted S hS hST
  have hN := mc_gradFactor_nonneg n
  have hB0 : 0 ≤ C.B0 := C.nonneg.1
  refine ⟨C.B0 * mcGradFactor n * W, C.C0, by positivity, C.nonneg.2.1, ?_⟩
  intro t ht
  have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_lt hST⟩
  have hf : PositiveC1Slice (U t) :=
    ⟨hU.c1 t htT, hU.positive t ⟨ht.1.le, htT.2⟩⟩
  have hfB := mc_widen_band hδ hδM (hband t ⟨ht.1.le, ht.2⟩)
  have hsqrt := Real.sqrt_pos.2 ht.1
  have hw : supNorm Ω (dWithin Ω (ambient Ω (U t))) ≤ W / Real.sqrt t :=
    (le_div_iff₀ hsqrt).mpr (by simpa only [mul_comm] using hW t ht)
  have hp : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
  calc
    ‖nonlinearForcing H P (U t)‖ ≤
        C.B0 * (supNorm Ω (dWithin Ω (ambient Ω (U t))) * mcGradFactor n) + C.C0 :=
      mc_forcing_norm_le hn hΩ H P C hf hfB
    _ ≤ C.B0 * ((W / Real.sqrt t) * mcGradFactor n) + C.C0 :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hw hN) hB0) le_rfl
    _ = _ := by
      rw [hp, div_eq_mul_inv]
      ring

end

end ShenWork.HigherDim.Existence
