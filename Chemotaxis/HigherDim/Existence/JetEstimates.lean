import Chemotaxis.HigherDim.Existence.NormalBoundaryCharts
import Chemotaxis.HigherDim.Divergence
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Completeness, finite-order extensions, and Hölder estimates

This file contains G04--G07. Function spaces are subtypes of bounded
continuous functions on the closure; their elements therefore do not
distinguish arbitrary exterior representatives. Completeness is recorded
with explicit norm Cauchy and convergence predicates.
-/

open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators
open scoped Manifold

namespace Chemotaxis.HigherDim.Existence

noncomputable section

variable {n : ℕ}

/-- Hölder functions on the closure, with the finiteness predicate from `Base`. -/
def HolderSpace (Ω : Set (E n)) (θ : ℝ) :=
  {f : KFun Ω // HolderRegular Ω θ (ambient Ω f)}

/-- Functions with one continuous derivative trace on the closure. -/
def C1Space (Ω : Set (E n)) :=
  {f : KFun Ω // C1Regular Ω (ambient Ω f)}

/-- Functions with two continuous derivative traces on the closure. -/
def C2Space (Ω : Set (E n)) :=
  {f : KFun Ω // C2Regular Ω (ambient Ω f)}

/-- Functions whose first derivative trace is Hölder continuous. -/
def C1HolderSpace (Ω : Set (E n)) (θ : ℝ) :=
  {f : KFun Ω // C1HolderRegular Ω θ (ambient Ω f)}

/-- The Cauchy condition for an explicitly specified real distance. -/
def CauchyFor {X : Type*} (d : X → X → ℝ) (f : ℕ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, d (f i) (f j) < ε

/-- Convergence for an explicitly specified real distance. -/
def ConvergesFor {X : Type*} (d : X → X → ℝ) (f : ℕ → X) (g : X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ i ≥ N, d (f i) g < ε

section JetAuxiliary

variable {Ω : Set (E n)} {φ : Scalar n}

/-- The inserted zero makes the finite value supremum nonnegative. -/
private lemma je_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) : 0 ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert 0 _)

/-- Each pointwise norm is bounded by the finite value supremum. -/
private lemma je_point {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) {x : E n} (hx : x ∈ closure Ω) :
    ‖g x‖ ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)

/-- A pointwise bound supplies finiteness and the corresponding supremum bound. -/
private lemma je_sup_from {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ closure Ω, ‖g x‖ ≤ B) :
    ValuesBounded Ω g ∧ supNorm Ω g ≤ B := by
  have hb : ∀ r ∈ normValues Ω g, r ≤ B := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖g x‖} at hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact hB
    · obtain ⟨x, hx, rfl⟩ := he
      exact h x hx
  exact ⟨⟨B, hb⟩, csSup_le ⟨0, Set.mem_insert 0 _⟩ hb⟩

/-- Continuous fields on the compact closure have bounded norm values. -/
private lemma je_bounded {Y : Type*} [NormedAddCommGroup Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {g : E n → Y}
    (hg : ContinuousOn g (closure Ω)) : ValuesBounded Ω g := by
  obtain ⟨B, hB⟩ := (compact_closure hΩ).exists_bound_of_continuousOn hg
  exact (je_sup_from (le_max_left 0 B)
    (fun x hx => (hB x hx).trans (le_max_right 0 B))).1

/-- The inserted zero makes the finite Hölder seminorm nonnegative. -/
private lemma je_semi_nonneg {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {θ : ℝ} (hg : HolderFinite Ω θ g) : 0 ≤ holderSeminorm Ω θ g :=
  le_csSup hg (Set.mem_insert 0 _)

/-- A finite Hölder seminorm controls all increments, including equal points. -/
private lemma je_inc {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {θ : ℝ} (hg : HolderFinite Ω θ g) {x y : E n}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ‖g x - g y‖ ≤ holderSeminorm Ω θ g * ‖x - y‖ ^ θ := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    exact mul_nonneg (je_semi_nonneg hg)
      (Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) θ)
  · have hp := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) θ
    have hm : ‖g x - g y‖ / ‖x - y‖ ^ θ ∈ holderValues Ω θ g :=
      Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ hp).mp (le_csSup hg hm)

/-- A uniform increment bound supplies finiteness and a Hölder seminorm bound. -/
private lemma je_semi_from {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {θ B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖g x - g y‖ ≤ B * ‖x - y‖ ^ θ) :
    HolderFinite Ω θ g ∧ holderSeminorm Ω θ g ≤ B := by
  have hb : ∀ r ∈ holderValues Ω θ g, r ≤ B := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ v = ‖g x - g y‖ / ‖x - y‖ ^ θ} at hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact hB
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := he
      exact (div_le_iff₀ (Real.rpow_pos_of_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) θ)).mpr (h x hx y hy)
  exact ⟨⟨B, hb⟩, csSup_le ⟨0, Set.mem_insert 0 _⟩ hb⟩

/-- Finite norm bounds and increment bounds give a concrete Hölder norm bound. -/
private lemma je_holder_from {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {θ A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hc : ContinuousOn g (closure Ω)) (hv : ∀ x ∈ closure Ω, ‖g x‖ ≤ A)
    (hd : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖g x - g y‖ ≤ L * ‖x - y‖ ^ θ) :
    HolderRegular Ω θ g ∧ holderNorm Ω θ g ≤ A + L := by
  obtain ⟨hvb, hvs⟩ := je_sup_from hA hv
  obtain ⟨hdb, hds⟩ := je_semi_from hL hd
  exact ⟨⟨hc, hvb, hdb⟩, add_le_add hvs hds⟩

/-- Difference estimates for Hölder fields. -/
private lemma je_holder_sub {Y : Type*} [NormedAddCommGroup Y] {f g : E n → Y}
    {θ : ℝ} (hf : HolderRegular Ω θ f) (hg : HolderRegular Ω θ g) :
    HolderRegular Ω θ (fun x => f x - g x) ∧
      holderNorm Ω θ (fun x => f x - g x) ≤ holderNorm Ω θ f + holderNorm Ω θ g := by
  have hv (x : E n) (hx : x ∈ closure Ω) :
      ‖f x - g x‖ ≤ supNorm Ω f + supNorm Ω g :=
    (norm_sub_le _ _).trans (add_le_add (je_point hf.2.1 hx) (je_point hg.2.1 hx))
  have hd (x : E n) (hx : x ∈ closure Ω) (y : E n) (hy : y ∈ closure Ω) :
      ‖(f x - g x) - (f y - g y)‖ ≤
        (holderSeminorm Ω θ f + holderSeminorm Ω θ g) * ‖x - y‖ ^ θ := by
    have he : (f x - g x) - (f y - g y) = (f x - f y) - (g x - g y) := by abel
    rw [he, add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (je_inc hf.2.2 hx hy) (je_inc hg.2.2 hx hy))
  obtain ⟨hr, hb⟩ := je_holder_from
    (add_nonneg (je_sup_nonneg hf.2.1) (je_sup_nonneg hg.2.1))
    (add_nonneg (je_semi_nonneg hf.2.2) (je_semi_nonneg hg.2.2))
    (hf.1.sub hg.1) hv hd
  refine ⟨hr, hb.trans_eq ?_⟩
  unfold holderNorm
  ring

/-- The product estimate follows from a two-term bilinear increment estimate. -/
private lemma je_holder_product {Y Z W : Type*} [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [NormedAddCommGroup W]
    {θ : ℝ} {f : E n → Y} {g : E n → Z} {p : Y → Z → W}
    (hf : HolderRegular Ω θ f) (hg : HolderRegular Ω θ g)
    (hc : ContinuousOn (fun x => p (f x) (g x)) (closure Ω))
    (hp : ∀ u v, ‖p u v‖ ≤ ‖u‖ * ‖v‖)
    (hd : ∀ u u' v v', ‖p u v - p u' v'‖ ≤
      ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖) :
    HolderRegular Ω θ (fun x => p (f x) (g x)) ∧
      holderNorm Ω θ (fun x => p (f x) (g x)) ≤
        2 * holderNorm Ω θ f * holderNorm Ω θ g := by
  let A := supNorm Ω f
  let B := supNorm Ω g
  let L := holderSeminorm Ω θ f
  let K := holderSeminorm Ω θ g
  have hA : 0 ≤ A := je_sup_nonneg hf.2.1
  have hB : 0 ≤ B := je_sup_nonneg hg.2.1
  have hL : 0 ≤ L := je_semi_nonneg hf.2.2
  have hK : 0 ≤ K := je_semi_nonneg hg.2.2
  obtain ⟨hr, hb⟩ := je_holder_from (mul_nonneg hA hB)
    (add_nonneg (mul_nonneg hL hB) (mul_nonneg hA hK))
    hc (fun x hx => (hp (f x) (g x)).trans
      (mul_le_mul (je_point hf.2.1 hx) (je_point hg.2.1 hx) (norm_nonneg _) hA))
    (fun x hx y hy => by
      calc
        _ ≤ ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ := hd _ _ _ _
        _ ≤ (L * ‖x - y‖ ^ θ) * B + A * (K * ‖x - y‖ ^ θ) :=
          add_le_add
            (mul_le_mul (je_inc hf.2.2 hx hy) (je_point hg.2.1 hx)
              (norm_nonneg _) (mul_nonneg hL (Real.rpow_nonneg (norm_nonneg _) _)))
            (mul_le_mul (je_point hf.2.1 hy) (je_inc hg.2.2 hx hy)
              (norm_nonneg _) hA)
        _ = (L * B + A * K) * ‖x - y‖ ^ θ := by ring)
  refine ⟨hr, hb.trans ?_⟩
  change A * B + (L * B + A * K) ≤ 2 * (A + L) * (B + K)
  nlinarith only [mul_nonneg hA hB, mul_nonneg hA hK,
    mul_nonneg hL hB, mul_nonneg hL hK]

/-- The ambient representative of a value-space difference is pointwise subtraction. -/
private lemma je_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = fun x => ambient Ω f x - ambient Ω g x := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]

/-- An ambient representative is continuous relative to the closure. -/
private lemma je_ambient_cont (f : KFun Ω) : ContinuousOn (ambient Ω f) (closure Ω) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : ↥(closure Ω) => ambient Ω f x)
  have he : (fun x : ↥(closure Ω) => ambient Ω f x) = fun x => f x :=
    funext fun x => ambient_apply f x.property
  rw [he]
  exact f.continuous

/-- Relative C¹ regularity gives both finite suprema by compactness. -/
private lemma je_c1_reg {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {g : E n → Y}
    (hg : ContDiffOn ℝ 1 g (closure Ω)) : C1Regular Ω g :=
  ⟨hg, je_bounded hΩ hg.continuousOn,
    je_bounded hΩ (hg.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl)⟩

/-- Relative C² regularity gives all three finite suprema by compactness. -/
private lemma je_c2_reg {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {g : E n → Y}
    (hg : ContDiffOn ℝ 2 g (closure Ω)) : C2Regular Ω g := by
  have h₁ : ContDiffOn ℝ 1 (dWithin Ω g) (closure Ω) :=
    hg.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hr := je_c1_reg hΩ h₁
  exact ⟨hg, je_bounded hΩ hg.continuousOn, hr.2.1, hr.2.2⟩

/-- Within first derivatives commute with subtraction on the closure. -/
private lemma je_deriv_sub {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {f g : E n → Y}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) (hg : ContDiffOn ℝ 1 g (closure Ω))
    {x : E n} (hx : x ∈ closure Ω) :
    dWithin Ω (fun y => f y - g y) x = dWithin Ω f x - dWithin Ω g x :=
  fderivWithin_fun_sub (uniqueDiffOn_closure hΩ x hx)
    (hf.differentiableOn_one x hx) (hg.differentiableOn_one x hx)

/-- Equality on the closure gives identical concrete value suprema. -/
private lemma je_sup_congr {Y : Type*} [NormedAddCommGroup Y] {f g : E n → Y}
    (he : EqOn f g (closure Ω)) : supNorm Ω f = supNorm Ω g := by
  have h : normValues Ω f = normValues Ω g := by
    ext r
    simp only [normValues, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, by rw [he hx]⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, by rw [he hx]⟩
  exact congrArg sSup h

/-- Equality on the closure gives identical Hölder seminorms and finiteness. -/
private lemma je_semi_congr {Y : Type*} [NormedAddCommGroup Y] {f g : E n → Y}
    {θ : ℝ} (he : EqOn f g (closure Ω)) :
    (HolderFinite Ω θ f ↔ HolderFinite Ω θ g) ∧
      holderSeminorm Ω θ f = holderSeminorm Ω θ g := by
  have h : holderValues Ω θ f = holderValues Ω θ g := by
    ext r
    simp only [holderValues, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨x, hx, y, hy, hxy, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, y, hy, hxy, by rw [he hx, he hy]⟩
    · rintro (rfl | ⟨x, hx, y, hy, hxy, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, y, hy, hxy, by rw [he hx, he hy]⟩
  refine ⟨?_, congrArg sSup h⟩
  unfold HolderFinite
  rw [h]

/-- For a first-order difference the derivative supremum is bounded by its C¹ norm. -/
private lemma je_c1_components {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E n → Y} (hf : C1Regular Ω f) :
    supNorm Ω f ≤ c1Norm Ω f ∧ supNorm Ω (dWithin Ω f) ≤ c1Norm Ω f :=
  ⟨le_add_of_nonneg_right (je_sup_nonneg hf.2.2),
    le_add_of_nonneg_left (je_sup_nonneg hf.2.1)⟩

/-- Real interpolation of two nonnegative upper bounds, valid also at zero. -/
private lemma je_mix {a b z q : ℝ} (hz : 0 ≤ z) (ha : z ≤ a) (hb : z ≤ b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    z ≤ a ^ (1 - q) * b ^ q := by
  have hq : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  calc
    z = z ^ (1 - q) * z ^ q := by
      rw [← Real.rpow_add_of_nonneg hz hq hq0]
      have he : 1 - q + q = 1 := by ring
      rw [he, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hz ha hq)
      (Real.rpow_le_rpow hz hb hq0) (Real.rpow_nonneg hz _)
      (Real.rpow_nonneg (hz.trans ha) _)

/-- A uniform Hölder Cauchy estimate passes to the pointwise limit. -/
private lemma je_holder_limit {Y : Type*} [NormedAddCommGroup Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ} {F : ℕ → E n → Y} {g : E n → Y}
    (hF : ∀ j, HolderRegular Ω θ (F j)) (hg : ContinuousOn g (closure Ω))
    (hlim : ∀ x ∈ closure Ω, Tendsto (fun j => F j x) atTop (𝓝 (g x)))
    (hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      holderSeminorm Ω θ (fun x => F i x - F j x) < ε) :
    HolderRegular Ω θ g ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N,
        HolderFinite Ω θ (fun x => F i x - g x) ∧
          holderSeminorm Ω θ (fun x => F i x - g x) ≤ ε := by
  have hs (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ i ≥ N,
      HolderFinite Ω θ (fun x => F i x - g x) ∧
        holderSeminorm Ω θ (fun x => F i x - g x) ≤ ε := by
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi
    apply je_semi_from hε.le
    intro x hx y hy
    have hl : Tendsto (fun j => ‖(F i x - F j x) - (F i y - F j y)‖)
        atTop (𝓝 ‖(F i x - g x) - (F i y - g y)‖) :=
      ((tendsto_const_nhds.sub (hlim x hx)).sub
        (tendsto_const_nhds.sub (hlim y hy))).norm
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop N] with j hj
    have hr := (je_holder_sub (hF i) (hF j)).1
    exact (je_inc hr.2.2 hx hy).trans
      (mul_le_mul_of_nonneg_right (hN i hi j hj).le (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨N, hN⟩ := hs 1 zero_lt_one
  obtain ⟨hNf, hNb⟩ := hN N le_rfl
  have hθ := je_semi_nonneg (hF N).2.2
  have hgs : HolderFinite Ω θ g := by
    apply (je_semi_from (add_nonneg hθ zero_le_one) ?_).1
    intro x hx y hy
    have he : g x - g y = (F N x - F N y) - ((F N x - g x) - (F N y - g y)) := by abel
    rw [he, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (je_inc (hF N).2.2 hx hy)
      ((je_inc hNf hx hy).trans
        (mul_le_mul_of_nonneg_right hNb (Real.rpow_nonneg (norm_nonneg _) _))))
  exact ⟨⟨hg, je_bounded hΩ hg, hgs⟩, hs⟩

end JetAuxiliary

section JetLimitAuxiliary

variable {Ω : Set (E n)} {φ : Scalar n}

/-- The coordinate box is an open set. -/
private lemma je_box_open (r : ℝ) : IsOpen (coordBox n r) := by
  have he : coordBox n r = ⋂ j : Fin n, {z : E n | |z j| < r} := by
    ext z
    simp [coordBox]
  rw [he]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).abs continuous_const

/-- Each chart model is convex. -/
private lemma je_model_convex {k : Fin n} (c : NormalChart Ω φ k) :
    Convex ℝ (chartModel c) := by
  cases hb : c.boundary
  · simpa [chartModel, hb] using (convex_univ : Convex ℝ (univ : Set (E n)))
  · have h : Convex ℝ
        ((PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin n => ℝ) 2 k) ⁻¹'
          Ici (0 : ℝ)) :=
      (convex_Ici (0 : ℝ)).linear_preimage _
    have hsimpa := h
    first
      | exact hsimpa
      | (have hsimpa := hsimpa; simp only [chartModel, hb, ↓reduceIte, modelHalfSpace] at hsimpa ⊢;
         exact hsimpa)

/-- A model point in a chart source represents a point of the closure. -/
private lemma je_of_model {k : Fin n} (c : NormalChart Ω φ k) {z : E n}
    (hz : z ∈ coordBox n c.radius) (hm : z ∈ chartModel c) :
    c.ofChart z ∈ closure Ω := by
  by_cases hb : c.boundary = true
  · have h0 : 0 ≤ z k := by simpa [chartModel, hb, modelHalfSpace] using hm
    rcases eq_or_lt_of_le h0 with he | he
    · exact frontier_subset_closure ((c.boundary_frontier hb z hz).2 he.symm)
    · exact subset_closure ((c.boundary_domain hb z hz).2 he)
  · have hb' : c.boundary = false := by cases h : c.boundary <;> simp_all
    exact subset_closure (c.interior_domain hb' (c.maps_of hz))

/-- A physical point of the closure in a chart target has model coordinates. -/
private lemma je_to_model (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (c : NormalChart Ω φ k) {x : E n} (hx : x ∈ closure Ω) (ht : x ∈ c.target) :
    c.toChart x ∈ chartModel c := by
  by_cases hb : c.boundary = true
  · have hz := c.maps_to ht
    have hi := c.right_inv x ht
    have h0 : 0 ≤ (c.toChart x) k := by
      by_cases h : x ∈ Ω
      · have hp : c.ofChart (c.toChart x) ∈ Ω := hi.symm ▸ h
        exact ((c.boundary_domain hb _ hz).1 hp).le
      · have hf : x ∈ frontier Ω := by
          rw [frontier, hΩ.isOpen.interior_eq]
          exact ⟨hx, h⟩
        have hf' : c.ofChart (c.toChart x) ∈ frontier Ω := hi.symm ▸ hf
        exact ((c.boundary_frontier hb _ hz).1 hf').ge
    simpa [chartModel, hb, modelHalfSpace] using h0
  · have hb' : c.boundary = false := by cases h : c.boundary <;> simp_all
    simp [chartModel, hb']

/-- Small physical and coordinate balls lie inside a chart, with bounded chart jets. -/
private lemma je_chart_ball (hΩ : IsSmoothBoundedDomain Ω φ) (hn : 0 < n)
    (x : E n) (hx : x ∈ closure Ω) :
    ∃ (k : Fin n) (c : NormalChart Ω φ k) (r ρ A B : ℝ),
      0 < r ∧ 0 < ρ ∧ 0 ≤ A ∧ 0 ≤ B ∧
      x ∈ c.target ∧ c.ofChart 0 = x ∧ c.toChart x = 0 ∧
      Metric.ball 0 r ⊆ coordBox n c.radius ∧
      (∀ z ∈ Metric.ball 0 r, ‖fderiv ℝ c.ofChart z‖ ≤ A) ∧
      Metric.ball x ρ ⊆ c.target ∧
      MapsTo c.toChart (Metric.ball x ρ) (Metric.ball 0 r) ∧
      (∀ y ∈ Metric.ball x ρ, ‖fderiv ℝ c.toChart y‖ ≤ B) := by
  let k : Fin n := ⟨0, hn⟩
  have hex : ∃ c : NormalChart Ω φ k, c.ofChart 0 = x := by
    by_cases hi : x ∈ Ω
    · obtain ⟨c, _, hc⟩ := exists_interior_chart hΩ k hi
      exact ⟨c, hc⟩
    · have hf : x ∈ frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]
        exact ⟨hx, hi⟩
      obtain ⟨c, _, hc⟩ := exists_boundary_normal_chart hΩ k hf
      exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hex
  have hQ : IsOpen (coordBox n c.radius) := je_box_open c.radius
  have h0 : (0 : E n) ∈ coordBox n c.radius := by
    intro j
    simpa only [PiLp.zero_apply, abs_zero] using c.radius_pos
  have hxt : x ∈ c.target := hc ▸ c.maps_of h0
  have hxto : c.toChart x = 0 := by rw [← hc, c.left_inv 0 h0]
  let A := ‖fderiv ℝ c.ofChart 0‖ + 1
  let B := ‖fderiv ℝ c.toChart x‖ + 1
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hDof : ContinuousAt (fderiv ℝ c.ofChart) 0 :=
    ((c.smooth_of.continuousOn_fderiv_of_isOpen hQ (by simp)) 0 h0).continuousAt
      (hQ.mem_nhds h0)
  have hAm : ∀ᶠ z in 𝓝 (0 : E n), ‖fderiv ℝ c.ofChart z‖ < A :=
    hDof.norm.eventually (gt_mem_nhds (by dsimp only [A]; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hQ.mem_nhds h0) hAm)
  have hqr : Metric.ball 0 r ⊆ coordBox n c.radius := fun _ hz => (hball hz).1
  have hAr : ∀ z ∈ Metric.ball 0 r, ‖fderiv ℝ c.ofChart z‖ ≤ A :=
    fun z hz => (hball hz).2.le
  have hDto : ContinuousAt (fderiv ℝ c.toChart) x :=
    ((c.smooth_to.continuousOn_fderiv_of_isOpen c.target_open (by simp)) x hxt).continuousAt
      (c.target_open.mem_nhds hxt)
  have hBm : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ c.toChart y‖ < B :=
    hDto.norm.eventually (gt_mem_nhds (by dsimp only [B]; linarith))
  have hto : ContinuousAt c.toChart x :=
    (c.smooth_to.continuousOn x hxt).continuousAt (c.target_open.mem_nhds hxt)
  have hmap : ∀ᶠ y in 𝓝 x, c.toChart y ∈ Metric.ball 0 r := by
    apply hto.eventually
    rw [hxto]
    exact Metric.ball_mem_nhds 0 hr
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (c.target_open.mem_nhds hxt) (inter_mem hmap hBm))
  exact ⟨k, c, r, ρ, A, B, hr, hρ, hA, hB, hxt, hc, hxto, hqr, hAr,
    fun _ hy => (hρb hy).1, fun _ hy => (hρb hy).2.1, fun y hy => (hρb hy).2.2.le⟩

/-- Uniform derivative convergence and pointwise value convergence on a convex set
give the within derivative, including points on the boundary of that set. -/
private lemma je_convex_limit {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set (E n)} (hS : Convex ℝ S)
    {F : ℕ → E n → Y} {D : ℕ → E n → E n →L[ℝ] Y}
    {g : E n → Y} {J : E n → E n →L[ℝ] Y}
    (hF : ∀ j, ∀ x ∈ S, HasFDerivWithinAt (F j) (D j x) S x)
    (hval : ∀ x ∈ S, Tendsto (fun j => F j x) atTop (𝓝 (g x)))
    (hJ : ContinuousOn J S)
    (hD : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ S, ‖D j x - J x‖ ≤ ε)
    {x : E n} (hx : x ∈ S) : HasFDerivWithinAt g (J x) S x := by
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousWithinAt_iff.mp (hJ x hx) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := hD (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)]
    with y hy hyb
  let T := S ∩ Metric.ball x δ
  have hxT : x ∈ T := ⟨hx, Metric.mem_ball_self hδ⟩
  have hyT : y ∈ T := ⟨hy, hyb⟩
  have hT : Convex ℝ T := hS.inter (convex_ball x δ)
  have hbound (j : ℕ) (hj : N ≤ j) (z : E n) (hz : z ∈ T) :
      ‖D j z - J x‖ ≤ ε := by
    have h := hcont hz.1 hz.2
    rw [dist_eq_norm] at h
    have he : D j z - J x = (D j z - J z) + (J z - J x) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (by linarith only [hN j hj z hz.1, h])
  have hb (j : ℕ) (hj : N ≤ j) :
      ‖F j y - F j x - J x (y - x)‖ ≤ ε * ‖y - x‖ :=
    hT.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hF j z hz.1).mono (fun _ hw => hw.1))
      (hbound j hj) hxT hyT
  change ‖g y - g x - J x (y - x)‖ ≤ ε * ‖y - x‖
  have hl : Tendsto (fun j => ‖F j y - F j x - J x (y - x)‖) atTop
      (𝓝 ‖g y - g x - J x (y - x)‖) :=
    (((hval y hy).sub (hval x hx)).sub tendsto_const_nhds).norm
  exact le_of_tendsto hl ((eventually_ge_atTop N).mono fun j hj => hb j hj)

/-- The same first-jet limit theorem on the smooth closure, by convex chart localization. -/
private lemma je_domain_limit {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F : ℕ → E n → Y} {D : ℕ → E n → E n →L[ℝ] Y}
    {g : E n → Y} {J : E n → E n →L[ℝ] Y}
    (hF : ∀ j, ∀ x ∈ closure Ω, HasFDerivWithinAt (F j) (D j x) (closure Ω) x)
    (hval : ∀ x ∈ closure Ω, Tendsto (fun j => F j x) atTop (𝓝 (g x)))
    (hJ : ContinuousOn J (closure Ω))
    (hD : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ closure Ω, ‖D j x - J x‖ ≤ ε)
    {x : E n} (hx : x ∈ closure Ω) : HasFDerivWithinAt g (J x) (closure Ω) x := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    apply hasFDerivWithinAt_iff_isLittleO.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    apply Eventually.of_forall
    intro y
    have he : y = x := by
      ext i
      exact Fin.elim0 i
    subst y
    simp
  · obtain ⟨k, c, r, ρ, A, B, hr, hρ, hA, hB, hxt, hc, hxto, hqr, hAr,
      hρt, hmap, hBρ⟩ := je_chart_ball hΩ hn x hx
    let S := Metric.ball (0 : E n) r ∩ chartModel c
    have hS : Convex ℝ S := (convex_ball 0 r).inter (je_model_convex c)
    have hS0 : (0 : E n) ∈ S := by
      refine ⟨Metric.mem_ball_self hr, ?_⟩
      simpa only [hxto] using je_to_model hΩ c hx hxt
    have hof : MapsTo c.ofChart S (closure Ω) :=
      fun _ hz => je_of_model c (hqr hz.1) hz.2
    have hQ : IsOpen (coordBox n c.radius) := je_box_open c.radius
    have hdof (z : E n) (hz : z ∈ Metric.ball 0 r) :
        HasFDerivAt c.ofChart (fderiv ℝ c.ofChart z) z :=
      ((c.smooth_of.contDiffAt (hQ.mem_nhds (hqr hz))).differentiableAt
        (by simp)).hasFDerivAt
    let F' : ℕ → E n → Y := fun j z => F j (c.ofChart z)
    let D' : ℕ → E n → E n →L[ℝ] Y := fun j z =>
      (D j (c.ofChart z)).comp (fderiv ℝ c.ofChart z)
    let g' := g ∘ c.ofChart
    let J' : E n → E n →L[ℝ] Y := fun z =>
      (J (c.ofChart z)).comp (fderiv ℝ c.ofChart z)
    have hF' (j : ℕ) (z : E n) (hz : z ∈ S) :
        HasFDerivWithinAt (F' j) (D' j z) S z :=
      (hF j (c.ofChart z) (hof hz)).comp z (hdof z hz.1).hasFDerivWithinAt hof
    have hv' (z : E n) (hz : z ∈ S) : Tendsto (fun j => F' j z) atTop (𝓝 (g' z)) :=
      hval _ (hof hz)
    have hJ' : ContinuousOn J' S :=
      (hJ.comp (c.smooth_of.continuousOn.mono (fun _ hz => hqr hz.1)) hof).clm_comp
        ((c.smooth_of.continuousOn_fderiv_of_isOpen hQ (by simp)).mono
          (fun _ hz => hqr hz.1))
    have hD' (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ j ≥ N, ∀ z ∈ S,
        ‖D' j z - J' z‖ ≤ ε := by
      have hA1 : 0 < A + 1 := by linarith
      obtain ⟨N, hN⟩ := hD (ε / (A + 1)) (div_pos hε hA1)
      refine ⟨N, ?_⟩
      intro j hj z hz
      have he : D' j z - J' z =
          (D j (c.ofChart z) - J (c.ofChart z)).comp (fderiv ℝ c.ofChart z) := by
        ext v
        simp [D', J', ContinuousLinearMap.comp_apply]
      rw [he]
      calc
        _ ≤ ‖D j (c.ofChart z) - J (c.ofChart z)‖ * ‖fderiv ℝ c.ofChart z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (ε / (A + 1)) * A :=
          mul_le_mul (hN j hj _ (hof hz)) (hAr z hz.1) (norm_nonneg _)
            (div_nonneg hε.le hA1.le)
        _ ≤ (ε / (A + 1)) * (A + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le hA1.le)
        _ = ε := by field_simp [hA1.ne']
    have hlim := je_convex_limit hS hF' hv' hJ' hD' hS0
    have hdto : HasFDerivAt c.toChart (fderiv ℝ c.toChart x) x :=
      ((c.smooth_to.contDiffAt (c.target_open.mem_nhds hxt)).differentiableAt
        (by simp)).hasFDerivAt
    have hdof' : HasFDerivAt c.ofChart (fderiv ℝ c.ofChart 0) (c.toChart x) := by
      rw [hxto]
      exact hdof 0 hS0.1
    have hinv : (fderiv ℝ c.ofChart 0).comp (fderiv ℝ c.toChart x) =
        ContinuousLinearMap.id ℝ (E n) := by
      have hh := hdof'.comp x hdto
      have hh' := hh.congr_of_eventuallyEq (f₁ := fun y : E n => y) (by
        filter_upwards [c.target_open.mem_nhds hxt] with y hy
        exact (c.right_inv y hy).symm)
      exact hh'.unique (hasFDerivAt_id x)
    let T := closure Ω ∩ Metric.ball x ρ
    have hxT : x ∈ T := ⟨hx, Metric.mem_ball_self hρ⟩
    have hmaps : MapsTo c.toChart T S :=
      fun _ hy => ⟨hmap hy.2, je_to_model hΩ c hy.1 (hρt hy.2)⟩
    have hlim' : HasFDerivWithinAt g' ((J x).comp (fderiv ℝ c.ofChart 0))
        S (c.toChart x) := by
      rw [hxto]
      simpa only [J', hc] using hlim
    have hh := hlim'.comp x hdto.hasFDerivWithinAt hmaps
    have he : ((J x).comp (fderiv ℝ c.ofChart 0)).comp (fderiv ℝ c.toChart x) = J x := by
      rw [ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.comp_id]
    have hEq : EqOn g (g' ∘ c.toChart) T := by
      intro y hy
      change g y = g (c.ofChart (c.toChart y))
      rw [c.right_inv y (hρt hy.2)]
    exact ((hh.congr_fderiv he).congr' hEq hxT).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hρ)))

/-- The zero ambient representative for a general bounded continuous trace. -/
private def je_extend {Y : Type*} [NormedAddCommGroup Y]
    (g : BoundedContinuousFunction (↥(closure Ω)) Y) : E n → Y := by
  classical
  exact fun x => if hx : x ∈ closure Ω then g ⟨x, hx⟩ else 0

/-- Evaluation of the general representative on the closure. -/
private lemma je_extend_apply {Y : Type*} [NormedAddCommGroup Y]
    (g : BoundedContinuousFunction (↥(closure Ω)) Y) {x : E n} (hx : x ∈ closure Ω) :
    je_extend g x = g ⟨x, hx⟩ := by
  classical
  simp [je_extend, hx]

/-- The general representative is continuous on the closure. -/
private lemma je_extend_cont {Y : Type*} [NormedAddCommGroup Y]
    (g : BoundedContinuousFunction (↥(closure Ω)) Y) :
    ContinuousOn (je_extend g) (closure Ω) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : ↥(closure Ω) => je_extend g x)
  have he : (fun x : ↥(closure Ω) => je_extend g x) = fun x => g x :=
    funext fun x => je_extend_apply g x.property
  rw [he]
  exact g.continuous

/-- A continuous bounded field determines a bounded continuous function. -/
private def je_pack {Y : Type*} [NormedAddCommGroup Y] (g : E n → Y)
    (hc : ContinuousOn g (closure Ω)) (hb : ValuesBounded Ω g) :
    BoundedContinuousFunction (↥(closure Ω)) Y :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => g x)
    (continuousOn_iff_continuous_domRestrict.mp hc) (supNorm Ω g)
    (fun x => je_point hb x.property)

/-- The norm of the bounded trace equals the concrete value supremum. -/
private lemma je_bcf_sup {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (u : BoundedContinuousFunction (↥(closure Ω)) Y)
    (he : ∀ x : ↥(closure Ω), g x = u x) : supNorm Ω g = ‖u‖ := by
  obtain ⟨hb, hle⟩ := je_sup_from (Ω := Ω) (g := g) (norm_nonneg u)
    (fun x hx => by
      have h := he ⟨x, hx⟩
      change g x = u ⟨x, hx⟩ at h
      rw [h]
      exact BoundedContinuousFunction.norm_coe_le_norm u _)
  refine le_antisymm hle ?_
  apply (BoundedContinuousFunction.norm_le (je_sup_nonneg hb)).2
  intro x
  rw [← he x]
  exact je_point hb x.property

/-- A generic first-jet Cauchy sequence converges in the concrete first-jet norm. -/
private lemma je_first_complete {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (hΩ : IsSmoothBoundedDomain Ω φ) {F : ℕ → E n → Y}
    (hf : ∀ j, ContDiffOn ℝ 1 (F j) (closure Ω))
    (hC : CauchyFor (fun u v => c1Norm Ω (fun x => u x - v x)) F) :
    ∃ g : BoundedContinuousFunction (↥(closure Ω)) Y,
      C1Regular Ω (je_extend g) ∧
      ConvergesFor (fun u v => c1Norm Ω (fun x => u x - v x)) F (je_extend g) := by
  let V (j : ℕ) := je_pack (F j) (hf j).continuousOn (je_bounded hΩ (hf j).continuousOn)
  let D (j : ℕ) := je_pack (dWithin Ω (F j))
    ((hf j).continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl)
    (je_c1_reg hΩ (hf j)).2.2
  have he (i j : ℕ) :
      c1Norm Ω (fun x => F i x - F j x) = ‖V i - V j‖ + ‖D i - D j‖ := by
    unfold c1Norm
    rw [je_bcf_sup (g := fun x => F i x - F j x) (V i - V j) (fun _ => rfl)]
    rw [je_bcf_sup (g := dWithin Ω (fun x => F i x - F j x)) (D i - D j)
      (fun x => je_deriv_sub hΩ (hf i) (hf j) x.property)]
  have hV : CauchySeq V := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    rw [dist_eq_norm]
    have h := hN i hi j hj
    change c1Norm Ω (fun x => F i x - F j x) < ε at h
    rw [he] at h
    linarith only [h, norm_nonneg (D i - D j)]
  have hD : CauchySeq D := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    rw [dist_eq_norm]
    have h := hN i hi j hj
    change c1Norm Ω (fun x => F i x - F j x) < ε at h
    rw [he] at h
    linarith only [h, norm_nonneg (V i - V j)]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hV
  obtain ⟨J, hJ⟩ := cauchySeq_tendsto_of_complete hD
  have hval (x : E n) (hx : x ∈ closure Ω) :
      Tendsto (fun j => F j x) atTop (𝓝 (je_extend g x)) := by
    rw [je_extend_apply g hx]
    exact ((BoundedContinuousFunction.lipschitz_eval_const ⟨x, hx⟩).continuous.tendsto
      g).comp hg
  have hd (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ closure Ω,
      ‖dWithin Ω (F j) x - je_extend J x‖ ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hJ ε hε
    refine ⟨N, ?_⟩
    intro j hj x hx
    rw [je_extend_apply J hx]
    change ‖(D j - J) ⟨x, hx⟩‖ ≤ ε
    exact (BoundedContinuousFunction.norm_coe_le_norm (D j - J) _).trans
      (by simpa only [dist_eq_norm] using (hN j hj).le)
  have hder (x : E n) (hx : x ∈ closure Ω) :
      HasFDerivWithinAt (je_extend g) (je_extend J x) (closure Ω) x :=
    je_domain_limit hΩ (fun j y hy => ((hf j).differentiableOn_one y hy).hasFDerivWithinAt)
      hval (je_extend_cont J) hd hx
  have hderEq : EqOn (dWithin Ω (je_extend g)) (je_extend J) (closure Ω) :=
    fun x hx => (hder x hx).fderivWithin (uniqueDiffOn_closure hΩ x hx)
  have hcontD : ContinuousOn (dWithin Ω (je_extend g)) (closure Ω) :=
    (je_extend_cont J).congr hderEq
  have hreg : ContDiffOn ℝ 1 (je_extend g) (closure Ω) := by
    have h := contDiffOn_succ_of_fderivWithin (n := 0)
      (fun x hx => (hder x hx).differentiableWithinAt) (by simp)
      (contDiffOn_zero.mpr hcontD)
    simpa using h
  refine ⟨g, je_c1_reg hΩ hreg, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hJ (ε / 3) (by positivity)
  refine ⟨max N M, ?_⟩
  intro j hj
  have hv := hN j ((le_max_left N M).trans hj)
  have hd' := hM j ((le_max_right N M).trans hj)
  rw [dist_eq_norm] at hv hd'
  change c1Norm Ω (fun x => F j x - je_extend g x) < ε
  unfold c1Norm
  rw [je_bcf_sup (g := fun x => F j x - je_extend g x) (V j - g) (fun x => by
    change F j (x : E n) - je_extend g (x : E n) = F j (x : E n) - g x
    rw [je_extend_apply g x.property])]
  rw [je_bcf_sup (g := dWithin Ω (fun x => F j x - je_extend g x)) (D j - J)
    (fun x => by
      change dWithin Ω (fun y => F j y - je_extend g y) (x : E n) =
        dWithin Ω (F j) (x : E n) - J x
      have hJx : dWithin Ω (je_extend g) (x : E n) = J x :=
        (hderEq x.property).trans (je_extend_apply J x.property)
      rw [je_deriv_sub hΩ (hf j) hreg x.property, hJx])]
  linarith only [hv, hd', hε]

/-- The generic representative agrees with the original scalar representative. -/
private lemma je_extend_scalar (g : KFun Ω) : je_extend g = ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [je_extend, ambient, hx]

/-- A C¹ convergence bound implies pointwise value and derivative convergence. -/
private lemma je_first_point_limits {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {F : ℕ → E n → Y} {g : E n → Y}
    (hF : ∀ j, ContDiffOn ℝ 1 (F j) (closure Ω))
    (hg : ContDiffOn ℝ 1 g (closure Ω))
    (hlim : ConvergesFor (fun u v => c1Norm Ω (fun x => u x - v x)) F g)
    {x : E n} (hx : x ∈ closure Ω) :
    Tendsto (fun j => F j x) atTop (𝓝 (g x)) ∧
      Tendsto (fun j => dWithin Ω (F j) x) atTop (𝓝 (dWithin Ω g x)) := by
  constructor
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have hr := je_c1_reg hΩ ((hF j).sub hg)
    rw [dist_eq_norm]
    exact ((je_point hr.2.1 hx).trans (je_c1_components hr).1).trans_lt (hN j hj)
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have hr := je_c1_reg hΩ ((hF j).sub hg)
    rw [dist_eq_norm, ← je_deriv_sub hΩ (hF j) hg hx]
    exact ((je_point hr.2.2 hx).trans (je_c1_components hr).2).trans_lt (hN j hj)

/-- A second-jet difference equals the derivative of the first-jet difference on the closure. -/
private lemma je_second_sub {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {f g : E n → Y}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) (hg : ContDiffOn ℝ 1 g (closure Ω)) :
    EqOn (d2Within Ω (fun x => f x - g x))
      (dWithin Ω (fun x => dWithin Ω f x - dWithin Ω g x)) (closure Ω) := by
  intro x hx
  exact fderivWithin_congr' (𝕜 := ℝ) (fun y hy => je_deriv_sub hΩ hf hg hy) hx

end JetLimitAuxiliary

section JetInterpolationAuxiliary

variable {Ω : Set (E n)} {φ : Scalar n}

/-- A small chart neighborhood has a Lipschitz estimate for every first-order field. -/
private lemma je_local_lip {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) (hn : 0 < n) (x : E n) (hx : x ∈ closure Ω) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 ≤ L ∧
      ∀ f : E n → Y, C1Regular Ω f →
        ∀ y ∈ closure Ω, ∀ z ∈ closure Ω,
          y ∈ Metric.ball x ρ → z ∈ Metric.ball x ρ →
            ‖f y - f z‖ ≤ L * supNorm Ω (dWithin Ω f) * ‖y - z‖ := by
  obtain ⟨k, c, r, ρ, A, B, hr, hρ, hA, hB, hxt, hc, hxto, hqr, hAr,
    hρt, hmap, hBρ⟩ := je_chart_ball hΩ hn x hx
  let S := Metric.ball (0 : E n) r ∩ chartModel c
  have hS : Convex ℝ S := (convex_ball 0 r).inter (je_model_convex c)
  have hof : MapsTo c.ofChart S (closure Ω) :=
    fun _ hz => je_of_model c (hqr hz.1) hz.2
  have hQ : IsOpen (coordBox n c.radius) := je_box_open c.radius
  refine ⟨ρ, A * B, hρ, mul_nonneg hA hB, ?_⟩
  intro f hf y hy z hz hyb hzb
  let M := supNorm Ω (dWithin Ω f)
  have hM : 0 ≤ M := je_sup_nonneg hf.2.2
  let F := f ∘ c.ofChart
  let D : E n → E n →L[ℝ] Y := fun u =>
    (dWithin Ω f (c.ofChart u)).comp (fderiv ℝ c.ofChart u)
  have hF (u : E n) (hu : u ∈ S) : HasFDerivWithinAt F (D u) S u := by
    have hdof : HasFDerivAt c.ofChart (fderiv ℝ c.ofChart u) u :=
      ((c.smooth_of.contDiffAt (hQ.mem_nhds (hqr hu.1))).differentiableAt
        (by simp)).hasFDerivAt
    exact (hf.1.differentiableOn_one _ (hof hu)).hasFDerivWithinAt.comp
      u hdof.hasFDerivWithinAt hof
  have hD (u : E n) (hu : u ∈ S) : ‖D u‖ ≤ M * A :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (je_point hf.2.2 (hof hu)) (hAr u hu.1) (norm_nonneg _) hM)
  have hyS : c.toChart y ∈ S := ⟨hmap hyb, je_to_model hΩ c hy (hρt hyb)⟩
  have hzS : c.toChart z ∈ S := ⟨hmap hzb, je_to_model hΩ c hz (hρt hzb)⟩
  have hloc := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hF hD hzS hyS
  have hloc' : ‖f y - f z‖ ≤ M * A * ‖c.toChart y - c.toChart z‖ := by
    simpa only [F, Function.comp_apply, c.right_inv y (hρt hyb),
      c.right_inv z (hρt hzb)] using hloc
  have hto : ‖c.toChart y - c.toChart z‖ ≤ B * ‖y - z‖ :=
    (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => (c.smooth_to.contDiffAt
        (c.target_open.mem_nhds (hρt hu))).differentiableAt (by simp)) hBρ hzb hyb
  calc
    _ ≤ M * A * ‖c.toChart y - c.toChart z‖ := hloc'
    _ ≤ M * A * (B * ‖y - z‖) := mul_le_mul_of_nonneg_left hto (mul_nonneg hM hA)
    _ = _ := by dsimp only [M]; ring

/-- A finite cover and its Lebesgue number turn local chart bounds into one global
Lipschitz estimate. Distant pairs are controlled by the value norm. -/
private lemma je_global_lip {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ f : E n → Y, C1Regular Ω f →
      ∀ y ∈ closure Ω, ∀ z ∈ closure Ω,
        ‖f y - f z‖ ≤ L * c1Norm Ω f * ‖y - z‖ := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    refine ⟨1, le_rfl, ?_⟩
    intro f hf y hy z hz
    have he : z = y := by
      ext i
      exact Fin.elim0 i
    subst z
    simp
  · have hloc (x : ↥(closure Ω)) := je_local_lip (Y := Y) hΩ hn x x.property
    choose ρ C hρ hC hlocal using hloc
    let U (x : ↥(closure Ω)) : Set (E n) := Metric.ball x (ρ x)
    have hU (x : ↥(closure Ω)) : IsOpen (U x) := Metric.isOpen_ball
    have hcover : closure Ω ⊆ ⋃ x, U x := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ ⟨x, hx⟩)⟩
    obtain ⟨s, hs⟩ := (compact_closure hΩ).elim_finite_subcover U hU hcover
    let V (i : ↥s) := U i.val
    have hV : closure Ω ⊆ ⋃ i : ↥s, V i := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨his, hix⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i, his⟩, hix⟩
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
      (compact_closure hΩ) (fun i : ↥s => hU i.val) hV
    let L := 1 + (∑ i ∈ s, C i) + 2 / δ
    have hsum : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg fun i _ => hC i
    have hdiv : 0 ≤ 2 / δ := div_nonneg (by norm_num) hδ.le
    have hL : 1 ≤ L := by dsimp only [L]; linarith
    have hCL (i : ↥s) : C i.val ≤ L := by
      have hi : C i.val ≤ ∑ j ∈ s, C j :=
        Finset.single_le_sum (fun j _ => hC j) i.property
      dsimp only [L]
      linarith
    refine ⟨L, hL, ?_⟩
    intro f hf y hy z hz
    have hN : 0 ≤ c1Norm Ω f :=
      add_nonneg (je_sup_nonneg hf.2.1) (je_sup_nonneg hf.2.2)
    by_cases hnear : ‖y - z‖ < δ
    · obtain ⟨i, hi⟩ := hball y hy
      have hyV := hi (Metric.mem_ball_self hδ)
      have hzV := hi (by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        exact hnear : z ∈ Metric.ball y δ)
      have h := hlocal i.val f hf y hy z hz hyV hzV
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (hCL i) (je_c1_components hf).2 (je_sup_nonneg hf.2.2)
          (zero_le_one.trans hL)) (norm_nonneg _))
    · have hfar : δ ≤ ‖y - z‖ := le_of_not_gt hnear
      have hdivL : 2 / δ ≤ L := by dsimp only [L]; linarith
      have htwo : 2 ≤ L * ‖y - z‖ := by
        calc
          2 = (2 / δ) * δ := by field_simp [hδ.ne']
          _ ≤ L * ‖y - z‖ := mul_le_mul hdivL hfar hδ.le (zero_le_one.trans hL)
      calc
        _ ≤ supNorm Ω f + supNorm Ω f :=
          (norm_sub_le _ _).trans (add_le_add (je_point hf.2.1 hy) (je_point hf.2.1 hz))
        _ = 2 * supNorm Ω f := by ring
        _ ≤ 2 * c1Norm Ω f :=
          mul_le_mul_of_nonneg_left (je_c1_components hf).1 (by norm_num)
        _ ≤ (L * ‖y - z‖) * c1Norm Ω f := mul_le_mul_of_nonneg_right htwo hN
        _ = _ := by ring

/-- Interpolating a value bound with the global first-jet Lipschitz bound gives
a Hölder norm estimate for general normed-space-valued fields. -/
private lemma je_c1_interpolate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ I : ℝ, 1 ≤ I ∧ ∀ f : E n → Y, C1Regular Ω f →
      HolderRegular Ω θ f ∧
        holderNorm Ω θ f ≤ I * (supNorm Ω f) ^ (1 - θ) * (c1Norm Ω f) ^ θ := by
  obtain ⟨L, hL, hlip⟩ := je_global_lip (Y := Y) hΩ
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  refine ⟨1 + 2 * L, by linarith, ?_⟩
  intro f hf
  let A := supNorm Ω f
  let B := c1Norm Ω f
  let P := A ^ (1 - θ) * B ^ θ
  have hA : 0 ≤ A := je_sup_nonneg hf.2.1
  have hAB : A ≤ B := (je_c1_components hf).1
  have hB : 0 ≤ B := hA.trans hAB
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  have hAP : A ≤ P := je_mix hA le_rfl hAB hθ.le hθ1.le
  have htwo : (2 : ℝ) ^ (1 - θ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hθ] : 1 - θ ≤ 1)
  have hLpow : L ^ θ ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hθ1.le
  have hd (x : E n) (hx : x ∈ closure Ω) (y : E n) (hy : y ∈ closure Ω) :
      ‖f x - f y‖ ≤ (2 * L * P) * ‖x - y‖ ^ θ := by
    have h₁ : ‖f x - f y‖ ≤ 2 * A := by
      have h := (norm_sub_le _ _).trans
        (add_le_add (je_point hf.2.1 hx) (je_point hf.2.1 hy))
      linarith only [h]
    have h₂ : ‖f x - f y‖ ≤ (L * B) * ‖x - y‖ := hlip f hf x hx y hy
    calc
      _ ≤ (2 * A) ^ (1 - θ) * ((L * B) * ‖x - y‖) ^ θ :=
        je_mix (norm_nonneg _) h₁ h₂ hθ.le hθ1.le
      _ = (2 : ℝ) ^ (1 - θ) * L ^ θ * P * ‖x - y‖ ^ θ := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hA,
          Real.mul_rpow (mul_nonneg hL0 hB) (norm_nonneg _),
          Real.mul_rpow hL0 hB]
        dsimp only [P]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul htwo hLpow (Real.rpow_nonneg hL0 _) (by norm_num)) hP)
        (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hr, hb⟩ := je_holder_from hA (by positivity : 0 ≤ 2 * L * P)
    hf.1.continuousOn (fun x hx => je_point hf.2.1 hx) hd
  refine ⟨hr, hb.trans ?_⟩
  calc
    A + 2 * L * P ≤ P + 2 * L * P := by linarith only [hAP]
    _ = (1 + 2 * L) * A ^ (1 - θ) * B ^ θ := by dsimp only [P]; ring

end JetInterpolationAuxiliary

/-- The Hölder norm gives a complete space on the compact closure. -/
theorem holder_complete {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ}
    (_hθ : 0 < θ) (_hθ1 : θ < 1) {f : ℕ → KFun Ω}
    (hf : ∀ j, HolderRegular Ω θ (ambient Ω (f j)))
    (hC : CauchyFor
      (fun u v => holderNorm Ω θ (ambient Ω (u - v))) f) :
    ∃ g : KFun Ω, HolderRegular Ω θ (ambient Ω g) ∧
      ConvergesFor
        (fun u v => holderNorm Ω θ (ambient Ω (u - v))) f g := by
  have hCval : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    have hr := (je_holder_sub (hf i) (hf j)).1
    have h := hN i hi j hj
    change holderNorm Ω θ (ambient Ω (f i - f j)) < ε at h
    rw [je_ambient_sub] at h
    rw [dist_eq_norm, ← (supNorm_ambient Ω (f i - f j)).2, je_ambient_sub]
    exact (le_add_of_nonneg_right (je_semi_nonneg hr.2.2)).trans_lt h
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hCval
  have hlim (x : E n) (hx : x ∈ closure Ω) :
      Tendsto (fun j => ambient Ω (f j) x) atTop (𝓝 (ambient Ω g x)) := by
    have hsimpa :=
      ((BoundedContinuousFunction.lipschitz_eval_const ⟨x, hx⟩).continuous.tendsto g).comp hg
    first
      | exact hsimpa
      | (have hsimpa := hsimpa; simp only [ambient_apply _ hx] at hsimpa ⊢; exact hsimpa)
  have hCsemi (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      holderSeminorm Ω θ (fun x => ambient Ω (f i) x - ambient Ω (f j) x) < ε := by
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    have hr := (je_holder_sub (hf i) (hf j)).1
    have h := hN i hi j hj
    change holderNorm Ω θ (ambient Ω (f i - f j)) < ε at h
    rw [je_ambient_sub] at h
    exact (le_add_of_nonneg_left (je_sup_nonneg hr.2.1)).trans_lt h
  obtain ⟨hr, hs⟩ := je_holder_limit hΩ hf (je_ambient_cont g) hlim hCsemi
  refine ⟨g, hr, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := hs (ε / 3) (by positivity)
  refine ⟨max N M, ?_⟩
  intro j hj
  have hv := hN j ((le_max_left N M).trans hj)
  have hd := (hM j ((le_max_right N M).trans hj)).2
  change holderNorm Ω θ (ambient Ω (f j - g)) < ε
  unfold holderNorm
  rw [(supNorm_ambient Ω (f j - g)).2, je_ambient_sub]
  rw [dist_eq_norm] at hv
  linarith only [hv, hd, hε]

/-- Uniform convergence of first jets makes the `C¹` space complete. -/
theorem c1_complete {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : ℕ → KFun Ω}
    (hf : ∀ j, C1Regular Ω (ambient Ω (f j)))
    (hC : CauchyFor
      (fun u v => c1Norm Ω (ambient Ω (u - v))) f) :
    ∃ g : KFun Ω, C1Regular Ω (ambient Ω g) ∧
      ConvergesFor
        (fun u v => c1Norm Ω (ambient Ω (u - v))) f g := by
  let F : ℕ → E n → ℝ := fun j => ambient Ω (f j)
  have hC' : CauchyFor (fun u v => c1Norm Ω (fun x => u x - v x)) F := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    have h := hN i hi j hj
    change c1Norm Ω (ambient Ω (f i - f j)) < ε at h
    rw [je_ambient_sub] at h
    exact h
  obtain ⟨g, hg, hlim⟩ := je_first_complete (F := F) hΩ (fun j => (hf j).1) hC'
  rw [je_extend_scalar] at hg hlim
  refine ⟨g, hg, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, ?_⟩
  intro j hj
  change c1Norm Ω (ambient Ω (f j - g)) < ε
  rw [je_ambient_sub]
  exact hN j hj

/-- Uniform convergence of second jets makes the `C²` space complete. -/
theorem c2_complete {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : ℕ → KFun Ω}
    (hf : ∀ j, C2Regular Ω (ambient Ω (f j)))
    (hC : CauchyFor
      (fun u v => c2Norm Ω (ambient Ω (u - v))) f) :
    ∃ g : KFun Ω, C2Regular Ω (ambient Ω g) ∧
      ConvergesFor
        (fun u v => c2Norm Ω (ambient Ω (u - v))) f g := by
  have h1 (j : ℕ) : C1Regular Ω (ambient Ω (f j)) :=
    ⟨(hf j).1.of_le (by norm_num), (hf j).2.1, (hf j).2.2.1⟩
  have hC1 : CauchyFor (fun u v => c1Norm Ω (ambient Ω (u - v))) f := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    have hr := je_c2_reg hΩ (g := ambient Ω (f i - f j)) (by
      rw [je_ambient_sub]
      exact (hf i).1.sub (hf j).1 :
        ContDiffOn ℝ 2 (ambient Ω (f i - f j)) (closure Ω))
    exact (le_add_of_nonneg_right (je_sup_nonneg hr.2.2.2)).trans_lt (hN i hi j hj)
  obtain ⟨g, hg, hlim⟩ := c1_complete hΩ h1 hC1
  let D : ℕ → E n → E n →L[ℝ] ℝ := fun j => dWithin Ω (ambient Ω (f j))
  have hD (j : ℕ) : ContDiffOn ℝ 1 (D j) (closure Ω) :=
    (hf j).1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hC2 : CauchyFor (fun u v => c1Norm Ω (fun x => u x - v x)) D := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    have he1 : EqOn (dWithin Ω (ambient Ω (f i - f j)))
        (fun x => D i x - D j x) (closure Ω) := by
      intro x hx
      rw [je_ambient_sub]
      exact je_deriv_sub hΩ (h1 i).1 (h1 j).1 hx
    have he2 : EqOn (d2Within Ω (ambient Ω (f i - f j)))
        (dWithin Ω (fun x => D i x - D j x)) (closure Ω) :=
      fun x hx => fderivWithin_congr' (𝕜 := ℝ) he1 hx
    have h := hN i hi j hj
    change c2Norm Ω (ambient Ω (f i - f j)) < ε at h
    unfold c2Norm c1Norm at h
    rw [je_sup_congr he1, je_sup_congr he2] at h
    change c1Norm Ω (fun x => D i x - D j x) < ε
    unfold c1Norm
    linarith only [h, je_sup_nonneg (supNorm_ambient Ω (f i - f j)).1]
  obtain ⟨J, hJ, hlimJ⟩ := je_first_complete (F := D) hΩ hD hC2
  have hlim' : ConvergesFor (fun u v => c1Norm Ω (fun x => u x - v x))
      (fun j => ambient Ω (f j)) (ambient Ω g) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have h := hN j hj
    change c1Norm Ω (ambient Ω (f j - g)) < ε at h
    rw [je_ambient_sub] at h
    exact h
  have he : EqOn (dWithin Ω (ambient Ω g)) (je_extend J) (closure Ω) := by
    intro x hx
    have ha := (je_first_point_limits hΩ (fun j => (h1 j).1) hg.1 hlim' hx).2
    have hb := (je_first_point_limits hΩ hD hJ.1 hlimJ hx).1
    exact tendsto_nhds_unique ha hb
  have hder : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω g)) (closure Ω) :=
    hJ.1.congr he
  have hg2 : ContDiffOn ℝ 2 (ambient Ω g) (closure Ω) := by
    have h := contDiffOn_succ_of_fderivWithin (n := 1) hg.1.differentiableOn_one
      (by simp) hder
    have hsimpa := h
    exact hsimpa
  refine ⟨g, je_c2_reg hΩ hg2, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hlim (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := hlimJ (ε / 3) (by positivity)
  refine ⟨max N M, ?_⟩
  intro j hj
  have ha := hN j ((le_max_left N M).trans hj)
  have hb := hM j ((le_max_right N M).trans hj)
  have he1 : EqOn (dWithin Ω (ambient Ω (f j - g)))
      (fun x => D j x - je_extend J x) (closure Ω) := by
    intro x hx
    rw [je_ambient_sub, je_deriv_sub hΩ (h1 j).1 hg.1 hx, he hx]
  have he2 : EqOn (d2Within Ω (ambient Ω (f j - g)))
      (dWithin Ω (fun x => D j x - je_extend J x)) (closure Ω) :=
    fun x hx => fderivWithin_congr' (𝕜 := ℝ) he1 hx
  have hr := je_c1_reg hΩ ((hD j).sub hJ.1)
  have hb' := (je_c1_components hr).2.trans_lt hb
  change c2Norm Ω (ambient Ω (f j - g)) < ε
  unfold c2Norm
  rw [je_sup_congr he2]
  linarith only [ha, hb', hε]

/-- The first-derivative Hölder norm gives a complete space. -/
theorem c1Holder_complete {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ}
    (_hθ : 0 < θ) (_hθ1 : θ < 1) {f : ℕ → KFun Ω}
    (hf : ∀ j, C1HolderRegular Ω θ (ambient Ω (f j)))
    (hC : CauchyFor
      (fun u v => c1HolderNorm Ω θ (ambient Ω (u - v))) f) :
    ∃ g : KFun Ω, C1HolderRegular Ω θ (ambient Ω g) ∧
      ConvergesFor
        (fun u v => c1HolderNorm Ω θ (ambient Ω (u - v))) f g := by
  have hC1 : CauchyFor (fun u v => c1Norm Ω (ambient Ω (u - v))) f := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    have h := hN i hi j hj
    have he : EqOn (dWithin Ω (ambient Ω (f i - f j)))
        (fun x => dWithin Ω (ambient Ω (f i)) x - dWithin Ω (ambient Ω (f j)) x)
        (closure Ω) := by
      intro x hx
      rw [je_ambient_sub]
      exact je_deriv_sub hΩ (hf i).1.1 (hf j).1.1 hx
    have hreg (i : ℕ) : HolderRegular Ω θ (dWithin Ω (ambient Ω (f i))) :=
      ⟨(hf i).1.1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl,
        (hf i).1.2.2, (hf i).2⟩
    have hfin := (je_semi_congr (θ := θ) he).1.mpr
      (je_holder_sub (hreg i) (hreg j)).1.2.2
    exact (le_add_of_nonneg_right (je_semi_nonneg hfin)).trans_lt h
  obtain ⟨g, hg, hconv⟩ := c1_complete hΩ (fun j => (hf j).1) hC1
  let D : ℕ → E n → (E n →L[ℝ] ℝ) := fun j => dWithin Ω (ambient Ω (f j))
  let G := dWithin Ω (ambient Ω g)
  have hD (i : ℕ) : HolderRegular Ω θ (D i) :=
    ⟨(hf i).1.1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl,
      (hf i).1.2.2, (hf i).2⟩
  have hdiff (i : ℕ) : EqOn (dWithin Ω (ambient Ω (f i - g)))
      (fun x => D i x - G x) (closure Ω) := by
    intro x hx
    rw [je_ambient_sub]
    exact je_deriv_sub hΩ (hf i).1.1 hg.1 hx
  have hlim (x : E n) (hx : x ∈ closure Ω) :
      Tendsto (fun j => D j x) atTop (𝓝 (G x)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have hr := je_c1_reg hΩ (g := ambient Ω (f j - g)) (by
      rw [je_ambient_sub]
      exact (hf j).1.1.sub hg.1 : ContDiffOn ℝ 1 (ambient Ω (f j - g)) (closure Ω))
    have he : dWithin Ω (ambient Ω (f j - g)) x = D j x - G x :=
      hdiff j hx
    rw [dist_eq_norm, ← he]
    exact ((je_point hr.2.2 hx).trans (je_c1_components hr).2).trans_lt (hN j hj)
  have hCsemi (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      holderSeminorm Ω θ (fun x => D i x - D j x) < ε := by
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    have he : EqOn (dWithin Ω (ambient Ω (f i - f j)))
        (fun x => D i x - D j x) (closure Ω) := by
      intro x hx
      rw [je_ambient_sub]
      exact je_deriv_sub hΩ (hf i).1.1 (hf j).1.1 hx
    have hr := je_c1_reg hΩ (g := ambient Ω (f i - f j)) (by
      rw [je_ambient_sub]
      exact (hf i).1.1.sub (hf j).1.1 :
        ContDiffOn ℝ 1 (ambient Ω (f i - f j)) (closure Ω))
    have h0 := add_nonneg (je_sup_nonneg hr.2.1) (je_sup_nonneg hr.2.2)
    have hh := hN i hi j hj
    change c1Norm Ω (ambient Ω (f i - f j)) +
      holderSeminorm Ω θ (dWithin Ω (ambient Ω (f i - f j))) < ε at hh
    rw [(je_semi_congr (θ := θ) he).2] at hh
    exact (le_add_of_nonneg_left h0).trans_lt hh
  obtain ⟨hG, hsemi⟩ := je_holder_limit hΩ hD
    (hg.1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl) hlim hCsemi
  refine ⟨g, ⟨hg, hG.2.2⟩, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hconv (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := hsemi (ε / 3) (by positivity)
  refine ⟨max N M, ?_⟩
  intro j hj
  have h₁ := hN j ((le_max_left N M).trans hj)
  have h₂ := (hM j ((le_max_right N M).trans hj)).2
  change c1Norm Ω (ambient Ω (f j - g)) < ε / 3 at h₁
  change holderSeminorm Ω θ (fun x => D j x - G x) ≤ ε / 3 at h₂
  change c1Norm Ω (ambient Ω (f j - g)) +
    holderSeminorm Ω θ (dWithin Ω (ambient Ω (f j - g))) < ε
  rw [(je_semi_congr (θ := θ) (hdiff j)).2]
  linarith only [h₁, h₂, hε]

/-- Forgetting second derivatives preserves regularity and decreases the norm. -/
theorem c2_controls_c1 {Ω : Set (E n)} {φ f : Scalar n}
    (_hΩ : IsSmoothBoundedDomain Ω φ) (hf : C2Regular Ω f) :
    C1Regular Ω f ∧ c1Norm Ω f ≤ c2Norm Ω f := by
  refine ⟨⟨hf.1.of_le (by norm_num), hf.2.1, hf.2.2.1⟩, ?_⟩
  exact le_add_of_nonneg_right (je_sup_nonneg hf.2.2.2)

/-- The homogeneous Neumann condition is closed in the first-jet norm. -/
theorem neumann_closed_c1 {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : ℕ → KFun Ω} {g : KFun Ω}
    (hf : ∀ j, C1Regular Ω (ambient Ω (f j)))
    (hg : C1Regular Ω (ambient Ω g))
    (hbc : ∀ j, NeumannBC Ω φ (ambient Ω (f j)))
    (hlim : ConvergesFor
      (fun u v => c1Norm Ω (ambient Ω (u - v))) f g) :
    NeumannBC Ω φ (ambient Ω g) := by
  intro x hx
  have hx' := frontier_subset_closure hx
  have hlimD : Tendsto (fun j => dWithin Ω (ambient Ω (f j)) x)
      atTop (𝓝 (dWithin Ω (ambient Ω g) x)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have hr := je_c1_reg hΩ (g := ambient Ω (f j - g)) (by
      rw [je_ambient_sub]
      exact (hf j).1.sub hg.1 : ContDiffOn ℝ 1 (ambient Ω (f j - g)) (closure Ω))
    have he : dWithin Ω (ambient Ω (f j - g)) x =
        dWithin Ω (ambient Ω (f j)) x - dWithin Ω (ambient Ω g) x := by
      rw [je_ambient_sub]
      exact je_deriv_sub hΩ (hf j).1 hg.1 hx'
    rw [dist_eq_norm, ← he]
    exact ((je_point hr.2.2 hx').trans (je_c1_components hr).2).trans_lt (hN j hj)
  let L : (E n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (gradient φ x)
  have h := (L.continuous.tendsto (dWithin Ω (ambient Ω g) x)).comp hlimD
  have he : (fun j => L (dWithin Ω (ambient Ω (f j)) x)) = fun _ : ℕ => (0 : ℝ) :=
    funext fun j => hbc j x hx
  change Tendsto (fun j => L (dWithin Ω (ambient Ω (f j)) x)) atTop
    (𝓝 (L (dWithin Ω (ambient Ω g) x))) at h
  rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Scaling only the distinguished normal coordinate. -/
noncomputable def normalScale (k : Fin n) (a : ℝ) (z : E n) : E n :=
  z + ((a - 1) * z k) • coordBasis n k

/-- The closed positive half of a closed coordinate box. -/
def closedHalfBox (k : Fin n) (R : ℝ) : Set (E n) :=
  closedCoordBox n R ∩ modelHalfSpace k

/-- Explicit order-two extension across the normal coordinate hyperplane. -/
noncomputable def secondOrderReflection (k : Fin n) (f : Scalar n) (z : E n) : ℝ :=
  if 0 ≤ z k then f z
  else
    6 * f (normalScale k (-1) z) -
      8 * f (normalScale k (-2) z) +
        3 * f (normalScale k (-3) z)

/-- The explicit reflection leaves the function unchanged on its positive half. -/
theorem secondOrderReflection_eq {k : Fin n} {f : Scalar n} {z : E n}
    (hz : 0 ≤ z k) :
    secondOrderReflection k f z = f z := by
  simp only [secondOrderReflection, if_pos hz]

/-- The open and closed coordinate boxes are convex. -/
private lemma je_reflect_boxes_convex (r : ℝ) :
    Convex ℝ (coordBox n r) ∧ Convex ℝ (closedCoordBox n r) := by
  have ho : coordBox n r =
      ⋂ j : Fin n, (PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin n => ℝ) 2 j) ⁻¹'
        Ioo (-r) r := by
    ext z
    simp only [coordBox, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo]
    exact forall_congr' fun j => abs_lt
  have hc : closedCoordBox n r =
      ⋂ j : Fin n, (PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin n => ℝ) 2 j) ⁻¹'
        Icc (-r) r := by
    ext z
    simp only [closedCoordBox, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Icc]
    exact forall_congr' fun j => abs_le
  constructor
  · rw [ho]
    exact convex_iInter fun j => (convex_Ioo (-r) r).linear_preimage _
  · rw [hc]
    exact convex_iInter fun j => (convex_Icc (-r) r).linear_preimage _

/-- A convex box containing an open box has unique derivatives on either closed half. -/
private lemma je_reflect_half_unique {B : Set (E n)} {r : ℝ}
    (hr : 0 < r) (hB : Convex ℝ B) (hsub : coordBox n r ⊆ B)
    (k : Fin n) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    UniqueDiffOn ℝ (B ∩ {x : E n | 0 ≤ σ * x k}) := by
  classical
  let L : E n →ₗ[ℝ] ℝ :=
    σ • PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin n => ℝ) 2 k
  have hcv : Convex ℝ {x : E n | 0 ≤ σ * x k} := by
    change Convex ℝ (L ⁻¹' Ici (0 : ℝ))
    exact (convex_Ici (0 : ℝ)).linear_preimage L
  apply uniqueDiffOn_convex (hB.inter hcv)
  let W := coordBox n r ∩ {x : E n | 0 < σ * x k}
  have hW : IsOpen W := (je_box_open r).inter
    (isOpen_lt continuous_const
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k)))
  have hWS : W ⊆ B ∩ {x : E n | 0 ≤ σ * x k} := by
    intro x hx
    refine ⟨hsub hx.1, ?_⟩
    change 0 ≤ σ * x k
    have hp : 0 < σ * x k := hx.2
    exact hp.le
  let z : E n := (σ * (r / 2)) • coordBasis n k
  have ha : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hz : z ∈ W := by
    constructor
    · intro j
      change |((σ * (r / 2)) • coordBasis n k) j| < r
      by_cases hj : j = k
      · subst j
        rw [PiLp.smul_apply, coordBasis, PiLp.single_apply, if_pos rfl, smul_eq_mul,
          mul_one, abs_mul, ha, one_mul, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      · rw [PiLp.smul_apply, coordBasis, PiLp.single_apply, if_neg hj,
          smul_eq_mul, mul_zero, abs_zero]
        exact hr
    · change 0 < σ * (((σ * (r / 2)) • coordBasis n k) k)
      rw [PiLp.smul_apply, coordBasis, PiLp.single_apply, if_pos rfl,
        smul_eq_mul, mul_one, ← mul_assoc, hs, one_mul]
      exact half_pos hr
  exact ⟨z, interior_maximal hWS hW hz⟩

/-- The audited normal scaling is a continuous linear map. -/
private def je_scaleCLM (k : Fin n) (a : ℝ) : E n →L[ℝ] E n :=
  ContinuousLinearMap.id ℝ (E n) +
    (a - 1) • ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k).smulRight
      (coordBasis n k))

/-- Evaluation of the linear scaling agrees with the original definition. -/
private lemma je_scaleCLM_apply (k : Fin n) (a : ℝ) (z : E n) :
    je_scaleCLM k a z = normalScale k a z := by
  change z + (a - 1) • (z k • coordBasis n k) =
    z + ((a - 1) * z k) • coordBasis n k
  rw [smul_smul]

/-- Normal scaling changes only the distinguished coordinate. -/
private lemma je_scale_coord (k j : Fin n) (a : ℝ) (z : E n) :
    normalScale k a z j = if j = k then a * z k else z j := by
  classical
  by_cases hj : j = k
  · subst j
    simp only [normalScale, PiLp.add_apply, PiLp.smul_apply, coordBasis,
      PiLp.single_apply, if_true, smul_eq_mul, mul_one]
    ring
  · simp only [normalScale, PiLp.add_apply, PiLp.smul_apply, coordBasis,
      PiLp.single_apply, if_neg hj, smul_eq_mul, mul_zero, add_zero]

/-- The three reflected source maps send the smaller negative half-box into the data box. -/
private lemma je_scale_maps (k : Fin n) {R a : ℝ} (hR : 0 < R)
    (ha : -3 ≤ a) (ha' : a ≤ 0) :
    MapsTo (je_scaleCLM k a)
      (coordBox n (R / 3) ∩ {z : E n | z k ≤ 0}) (closedHalfBox k R) := by
  intro z hz
  rw [je_scaleCLM_apply]
  constructor
  · intro j
    rw [je_scale_coord]
    split_ifs with hj
    · rw [abs_mul]
      have hab : |a| ≤ 3 := by rw [abs_of_nonpos ha']; linarith only [ha]
      calc
        |a| * |z k| ≤ 3 * (R / 3) :=
          mul_le_mul hab (hz.1 k).le (abs_nonneg _) (by norm_num)
        _ = R := by ring
    · exact (hz.1 j).le.trans (by linarith only [hR])
  · change 0 ≤ normalScale k a z k
    rw [je_scale_coord, if_pos rfl]
    exact mul_nonneg_of_nonpos_of_nonpos ha' hz.2

/-- Precomposition of a first derivative with a fixed continuous linear map. -/
private def je_jetPrecomp (L : E n →L[ℝ] E n) :
    (E n →L[ℝ] ℝ) →L[ℝ] (E n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (E n) (E n) ℝ).flip L

/-- Precomposition increases the operator norm by at most the norm of the fixed map. -/
private lemma je_jetPrecomp_norm (L : E n →L[ℝ] E n) :
    ‖je_jetPrecomp L‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
  intro J
  change ‖J.comp L‖ ≤ ‖L‖ * ‖J‖
  rw [mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le J L

/-- The first jet of a function precomposed with a linear map. -/
private def je_scaleJet (S : Set (E n)) (f : Scalar n) (L : E n →L[ℝ] E n)
    (x : E n) : E n →L[ℝ] ℝ :=
  (fderivWithin ℝ f S (L x)).comp L

/-- The second jet of a function precomposed with a linear map. -/
private def je_scaleJet2 (S : Set (E n)) (f : Scalar n) (L : E n →L[ℝ] E n)
    (x : E n) : E n →L[ℝ] (E n →L[ℝ] ℝ) :=
  ((je_jetPrecomp L).comp (fderivWithin ℝ (fderivWithin ℝ f S) S (L x))).comp L

/-- Two applications of the within chain rule for a linear source map. -/
private lemma je_scaleJet_deriv {S T : Set (E n)} {f : Scalar n}
    (hf : ContDiffOn ℝ 2 f S) (hS : UniqueDiffOn ℝ S)
    (L : E n →L[ℝ] E n) (hm : MapsTo L T S) {x : E n} (hx : x ∈ T) :
    HasFDerivWithinAt (fun y => f (L y)) (je_scaleJet S f L x) T x ∧
      HasFDerivWithinAt (je_scaleJet S f L) (je_scaleJet2 S f L x) T x := by
  have hD : ContDiffOn ℝ 1 (fderivWithin ℝ f S) S :=
    hf.fderivWithin hS (by norm_num)
  have hL : HasFDerivWithinAt L L T x := L.hasFDerivAt.hasFDerivWithinAt
  have h1 := (hf.differentiableOn (by norm_num) (L x) (hm hx)).hasFDerivWithinAt.comp
    x hL hm
  have h2 := (hD.differentiableOn_one (L x) (hm hx)).hasFDerivWithinAt.comp
    x hL hm
  have hP : HasFDerivAt (je_jetPrecomp L) (je_jetPrecomp L)
      (fderivWithin ℝ f S (L x)) := (je_jetPrecomp L).hasFDerivAt
  refine ⟨h1, ?_⟩
  have hh := hP.comp_hasFDerivWithinAt x h2
  have hsimpa := hh
  simp only [
    Function.comp_def] at hsimpa
  exact hsimpa

/-- Normal scaling fixes each point of the interface. -/
private lemma je_reflect_scale_fixed (k : Fin n) (a : ℝ) {z : E n}
    (hz : z k = 0) : je_scaleCLM k a z = z := by
  rw [je_scaleCLM_apply]
  simp only [normalScale, hz, mul_zero, zero_smul, add_zero]

/-- The reflection coefficients reproduce the first jet on the interface. -/
private lemma je_reflect_first_values (k : Fin n) (D : E n →L[ℝ] ℝ) (v : E n) :
    6 * D (je_scaleCLM k (-1) v) - 8 * D (je_scaleCLM k (-2) v) +
      3 * D (je_scaleCLM k (-3) v) = D v := by
  simp only [je_scaleCLM_apply, normalScale, map_add, map_smul, smul_eq_mul]
  ring

/-- The reflection coefficients reproduce the full bilinear second jet at the
interface, including its mixed components, without assuming symmetry. -/
private lemma je_reflect_second_values (k : Fin n)
    (D : E n →L[ℝ] (E n →L[ℝ] ℝ)) (v w : E n) :
    6 * D (je_scaleCLM k (-1) v) (je_scaleCLM k (-1) w) -
      8 * D (je_scaleCLM k (-2) v) (je_scaleCLM k (-2) w) +
      3 * D (je_scaleCLM k (-3) v) (je_scaleCLM k (-3) w) = D v w := by
  simp only [je_scaleCLM_apply, normalScale, map_add, map_smul,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Derivatives on two relatively closed pieces glue if the prescribed derivative
agrees at their intersection. Outside a piece's closure its within derivative is vacuous. -/
private lemma je_reflect_glue_deriv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P N U : Set (E n)} {g : E n → V} {J : E n → E n →L[ℝ] V}
    (hcover : P ∪ N = U)
    (hmissP : ∀ x ∈ U, x ∉ P → x ∉ closure P)
    (hmissN : ∀ x ∈ U, x ∉ N → x ∉ closure N)
    (hP : ∀ x ∈ P, HasFDerivWithinAt g (J x) P x)
    (hN : ∀ x ∈ N, HasFDerivWithinAt g (J x) N x) :
    ∀ x ∈ U, HasFDerivWithinAt g (J x) U x := by
  intro x hx
  have hleft : HasFDerivWithinAt g (J x) P x := by
    by_cases h : x ∈ P
    · exact hP x h
    · exact HasFDerivWithinAt.of_notMem_closure (hmissP x hx h)
  have hright : HasFDerivWithinAt g (J x) N x := by
    by_cases h : x ∈ N
    · exact hN x h
    · exact HasFDerivWithinAt.of_notMem_closure (hmissN x hx h)
  rw [← hcover]
  exact hleft.union hright

/-- Continuity likewise glues across two relatively closed pieces. -/
private lemma je_reflect_glue_cont {V : Type*} [TopologicalSpace V]
    {P N U : Set (E n)} {H : E n → V}
    (hcover : P ∪ N = U)
    (hmissP : ∀ x ∈ U, x ∉ P → x ∉ closure P)
    (hmissN : ∀ x ∈ U, x ∉ N → x ∉ closure N)
    (hP : ContinuousOn H P) (hN : ContinuousOn H N) :
    ContinuousOn H U := by
  intro x hx
  have hleft : ContinuousWithinAt H P x := by
    by_cases h : x ∈ P
    · exact hP x h
    · exact continuousWithinAt_of_notMem_closure (hmissP x hx h)
  have hright : ContinuousWithinAt H N x := by
    by_cases h : x ∈ N
    · exact hN x h
    · exact continuousWithinAt_of_notMem_closure (hmissN x hx h)
  rw [← hcover]
  exact hleft.union hright

/-- The second pullback jet is continuous whenever the original second jet is. -/
private lemma je_reflect_scaleJet2_cont {S T : Set (E n)} {f : Scalar n}
    (h : ContinuousOn (fderivWithin ℝ (fderivWithin ℝ f S) S) S)
    (L : E n →L[ℝ] E n) (hm : MapsTo L T S) :
    ContinuousOn (je_scaleJet2 S f L) T := by
  let A : (E n →L[ℝ] (E n →L[ℝ] ℝ)) →L[ℝ] (E n →L[ℝ] (E n →L[ℝ] ℝ)) :=
    ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] ℝ) (E n →L[ℝ] ℝ) (je_jetPrecomp L)
  let B : (E n →L[ℝ] (E n →L[ℝ] ℝ)) →L[ℝ] (E n →L[ℝ] (E n →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ (E n) (E n) (E n →L[ℝ] ℝ)).flip L
  have hc : ContinuousOn (fun x => fderivWithin ℝ (fderivWithin ℝ f S) S (L x)) T :=
    h.comp L.continuous.continuousOn hm
  exact B.continuous.comp_continuousOn (A.continuous.comp_continuousOn hc)

-- The two gluing steps elaborate nested continuous-linear-map spaces and their pullback jets.
/-- The order-two reflection has matching derivatives through the interface. -/
theorem secondOrderReflection_contDiff {k : Fin n} {R : ℝ}
    (hR : 0 < R) {f : Scalar n}
    (hf : ContDiffOn ℝ 2 f (closedHalfBox k R)) :
    ContDiffOn ℝ 2 (secondOrderReflection k f) (coordBox n (R / 3)) := by
  classical
  let S := closedHalfBox k R
  let U := coordBox n (R / 3)
  let P := U ∩ {z : E n | 0 ≤ z k}
  let N := U ∩ {z : E n | z k ≤ 0}
  let g := secondOrderReflection k f
  let L₁ := je_scaleCLM k (-1)
  let L₂ := je_scaleCLM k (-2)
  let L₃ := je_scaleCLM k (-3)
  have hU : IsOpen U := je_box_open _
  have hsub : coordBox n R ⊆ closedCoordBox n R :=
    fun z hz j => (hz j).le
  have hS : UniqueDiffOn ℝ S := by
    simpa only [S, closedHalfBox, modelHalfSpace, one_mul] using
      je_reflect_half_unique hR (je_reflect_boxes_convex R).2 hsub k 1 (Or.inl rfl)
  have hPS : P ⊆ S := by
    intro z hz
    exact ⟨fun j => (hz.1 j).le.trans (by linarith only [hR]), hz.2⟩
  have hm₁ : MapsTo L₁ N S := je_scale_maps k hR (by norm_num) (by norm_num)
  have hm₂ : MapsTo L₂ N S := je_scale_maps k hR (by norm_num) (by norm_num)
  have hm₃ : MapsTo L₃ N S := je_scale_maps k hR (by norm_num) (by norm_num)
  have hcover : P ∪ N = U := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.1
    · intro hx
      rcases le_total 0 (x k) with hp | hn
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, hn⟩
  have hcoord : Continuous (fun z : E n => z k) :=
    PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k
  have hcP : IsClosed {z : E n | 0 ≤ z k} := isClosed_le continuous_const hcoord
  have hcN : IsClosed {z : E n | z k ≤ 0} := isClosed_le hcoord continuous_const
  have hPc : closure P ⊆ {z : E n | 0 ≤ z k} := closure_minimal inter_subset_right hcP
  have hNc : closure N ⊆ {z : E n | z k ≤ 0} := closure_minimal inter_subset_right hcN
  have hmissP (x : E n) (hx : x ∈ U) (hp : x ∉ P) : x ∉ closure P :=
    fun h => hp ⟨hx, hPc h⟩
  have hmissN (x : E n) (hx : x ∈ U) (hn : x ∉ N) : x ∉ closure N :=
    fun h => hn ⟨hx, hNc h⟩
  let Jp : E n → E n →L[ℝ] ℝ := fderivWithin ℝ f S
  let Hp : E n → E n →L[ℝ] (E n →L[ℝ] ℝ) := fderivWithin ℝ Jp S
  let F : Scalar n := fun y => 6 * f (L₁ y) - 8 * f (L₂ y) + 3 * f (L₃ y)
  let Jn : E n → E n →L[ℝ] ℝ := fun y =>
    (6 : ℝ) • je_scaleJet S f L₁ y - (8 : ℝ) • je_scaleJet S f L₂ y +
      (3 : ℝ) • je_scaleJet S f L₃ y
  let Hn : E n → E n →L[ℝ] (E n →L[ℝ] ℝ) := fun y =>
    (6 : ℝ) • je_scaleJet2 S f L₁ y - (8 : ℝ) • je_scaleJet2 S f L₂ y +
      (3 : ℝ) • je_scaleJet2 S f L₃ y
  let J : E n → E n →L[ℝ] ℝ := fun y => if 0 ≤ y k then Jp y else Jn y
  let H : E n → E n →L[ℝ] (E n →L[ℝ] ℝ) :=
    fun y => if 0 ≤ y k then Hp y else Hn y
  have hJp : ContDiffOn ℝ 1 Jp S := hf.fderivWithin hS (by norm_num)
  have hHp : ContDiffOn ℝ 0 Hp S := hJp.fderivWithin hS (by norm_num)
  have hgP : EqOn g f P := fun _ hy => secondOrderReflection_eq hy.2
  have hgN : EqOn g F N := by
    intro y hy
    change secondOrderReflection k f y =
      6 * f (L₁ y) - 8 * f (L₂ y) + 3 * f (L₃ y)
    simp only [L₁, L₂, L₃, je_scaleCLM_apply]
    by_cases hy0 : 0 ≤ y k
    · have hz : y k = 0 := le_antisymm hy.2 hy0
      rw [secondOrderReflection_eq hy0]
      simp only [normalScale, hz, mul_zero, zero_smul, add_zero]
      ring
    · rw [secondOrderReflection, if_neg hy0]
  have hJP : EqOn J Jp P := by
    intro y hy
    have hy0 : 0 ≤ y k := hy.2
    change (if 0 ≤ y k then Jp y else Jn y) = Jp y
    exact if_pos hy0
  have hHP : EqOn H Hp P := by
    intro y hy
    have hy0 : 0 ≤ y k := hy.2
    change (if 0 ≤ y k then Hp y else Hn y) = Hp y
    exact if_pos hy0
  have hJN : EqOn J Jn N := by
    intro y hy
    change (if 0 ≤ y k then Jp y else Jn y) = Jn y
    by_cases hy0 : 0 ≤ y k
    · rw [if_pos hy0]
      have hz : y k = 0 := le_antisymm hy.2 hy0
      have h₁ : L₁ y = y := je_reflect_scale_fixed k (-1) hz
      have h₂ : L₂ y = y := je_reflect_scale_fixed k (-2) hz
      have h₃ : L₃ y = y := je_reflect_scale_fixed k (-3) hz
      apply ContinuousLinearMap.ext
      intro v
      change Jp y v = 6 * Jp (L₁ y) (L₁ v) -
        8 * Jp (L₂ y) (L₂ v) + 3 * Jp (L₃ y) (L₃ v)
      rw [h₁, h₂, h₃]
      exact (je_reflect_first_values k (Jp y) v).symm
    · rw [if_neg hy0]
  have hHN : EqOn H Hn N := by
    intro y hy
    change (if 0 ≤ y k then Hp y else Hn y) = Hn y
    by_cases hy0 : 0 ≤ y k
    · rw [if_pos hy0]
      have hz : y k = 0 := le_antisymm hy.2 hy0
      have h₁ : L₁ y = y := je_reflect_scale_fixed k (-1) hz
      have h₂ : L₂ y = y := je_reflect_scale_fixed k (-2) hz
      have h₃ : L₃ y = y := je_reflect_scale_fixed k (-3) hz
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      change Hp y v w = 6 * Hp (L₁ y) (L₁ v) (L₁ w) -
        8 * Hp (L₂ y) (L₂ v) (L₂ w) + 3 * Hp (L₃ y) (L₃ v) (L₃ w)
      rw [h₁, h₂, h₃]
      exact (je_reflect_second_values k (Hp y) v w).symm
    · rw [if_neg hy0]
  have hdP (x : E n) (hx : x ∈ P) : HasFDerivWithinAt g (J x) P x := by
    rw [hJP hx]
    have hd : HasFDerivWithinAt f (Jp x) P x :=
      ((hf.differentiableOn (by norm_num) x (hPS hx)).hasFDerivWithinAt).mono hPS
    exact hd.congr' hgP hx
  have hddP (x : E n) (hx : x ∈ P) : HasFDerivWithinAt J (H x) P x := by
    rw [hHP hx]
    have hd : HasFDerivWithinAt Jp (Hp x) P x :=
      ((hJp.differentiableOn_one x (hPS hx)).hasFDerivWithinAt).mono hPS
    exact hd.congr' hJP hx
  have hdN (x : E n) (hx : x ∈ N) : HasFDerivWithinAt g (J x) N x := by
    rw [hJN hx]
    have h₁ := (je_scaleJet_deriv hf hS L₁ hm₁ hx).1.const_smul (6 : ℝ)
    have h₂ := (je_scaleJet_deriv hf hS L₂ hm₂ hx).1.const_smul (8 : ℝ)
    have h₃ := (je_scaleJet_deriv hf hS L₃ hm₃ hx).1.const_smul (3 : ℝ)
    have hd : HasFDerivWithinAt F (Jn x) N x := (h₁.sub h₂).add h₃
    exact hd.congr' hgN hx
  have hddN (x : E n) (hx : x ∈ N) : HasFDerivWithinAt J (H x) N x := by
    rw [hHN hx]
    have h₁ := (je_scaleJet_deriv hf hS L₁ hm₁ hx).2.const_smul (6 : ℝ)
    have h₂ := (je_scaleJet_deriv hf hS L₂ hm₂ hx).2.const_smul (8 : ℝ)
    have h₃ := (je_scaleJet_deriv hf hS L₃ hm₃ hx).2.const_smul (3 : ℝ)
    have hd : HasFDerivWithinAt Jn (Hn x) N x := (h₁.sub h₂).add h₃
    exact hd.congr' hJN hx
  have hJall : ∀ x ∈ U, HasFDerivWithinAt g (J x) U x :=
    je_reflect_glue_deriv hcover hmissP hmissN hdP hdN
  have hHall : ∀ x ∈ U, HasFDerivWithinAt J (H x) U x :=
    je_reflect_glue_deriv hcover hmissP hmissN hddP hddN
  have hHpc : ContinuousOn H P := (hHp.continuousOn.mono hPS).congr hHP
  have hc₁ := je_reflect_scaleJet2_cont (f := f) hHp.continuousOn L₁ hm₁
  have hc₂ := je_reflect_scaleJet2_cont (f := f) hHp.continuousOn L₂ hm₂
  have hc₃ := je_reflect_scaleJet2_cont (f := f) hHp.continuousOn L₃ hm₃
  have h₁ := (continuousOn_const : ContinuousOn (fun _ : E n => (6 : ℝ)) N).smul hc₁
  have h₂ := (continuousOn_const : ContinuousOn (fun _ : E n => (8 : ℝ)) N).smul hc₂
  have h₃ := (continuousOn_const : ContinuousOn (fun _ : E n => (3 : ℝ)) N).smul hc₃
  have hHn : ContinuousOn Hn N := (h₁.sub h₂).add h₃
  have hHc : ContinuousOn H U :=
    je_reflect_glue_cont hcover hmissP hmissN hHpc (hHn.congr hHN)
  have hJ1 : ContDiffOn ℝ 1 J U := by
    have hj : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) J U :=
      (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn).2
        ⟨by simp, H, contDiffOn_zero.mpr hHc, hHall⟩
    simpa only [zero_add] using hj
  have hg : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) g U :=
    (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn).2
      ⟨by simp, J, hJ1, hJall⟩
  change ContDiffOn ℝ 2 g U
  simpa only [one_add_one_eq_two] using hg

/-- Norm bounds for the first and second linear pullback jets. -/
private lemma je_scaleJet_bounds {S : Set (E n)} {f : Scalar n}
    (L : E n →L[ℝ] E n) {x : E n} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : ‖L‖ ≤ B)
    (h1 : ‖fderivWithin ℝ f S (L x)‖ ≤ A)
    (h2 : ‖fderivWithin ℝ (fderivWithin ℝ f S) S (L x)‖ ≤ A) :
    ‖je_scaleJet S f L x‖ ≤ B * A ∧ ‖je_scaleJet2 S f L x‖ ≤ B ^ 2 * A := by
  refine ⟨?_, ?_⟩
  · unfold je_scaleJet
    calc
      _ ≤ ‖fderivWithin ℝ f S (L x)‖ * ‖L‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ A * B := mul_le_mul h1 hL (norm_nonneg _) hA
      _ = _ := mul_comm _ _
  · unfold je_scaleJet2
    have hP : ‖je_jetPrecomp L‖ ≤ B := (je_jetPrecomp_norm L).trans hL
    calc
      _ ≤ ‖(je_jetPrecomp L).comp
          (fderivWithin ℝ (fderivWithin ℝ f S) S (L x))‖ * ‖L‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖je_jetPrecomp L‖ *
          ‖fderivWithin ℝ (fderivWithin ℝ f S) S (L x)‖) * ‖L‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (B * A) * B :=
        mul_le_mul (mul_le_mul hP h2 (norm_nonneg _) hB) hL
          (norm_nonneg _) (mul_nonneg hB hA)
      _ = _ := by ring

/-- Ordinary jets of an ambient smooth function are identified on a smaller
set by its unique within derivatives, even at the interface. -/
private lemma je_transfer_reflect_jets {U T : Set (E n)} {g F : Scalar n}
    {J : E n → E n →L[ℝ] ℝ} {H : E n → E n →L[ℝ] (E n →L[ℝ] ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) (hT : UniqueDiffOn ℝ T)
    (hm : T ⊆ U) (he : EqOn g F T)
    (hJ : ∀ x ∈ T, HasFDerivWithinAt F (J x) T x)
    (hH : ∀ x ∈ T, HasFDerivWithinAt J (H x) T x) :
    ∀ x ∈ T, g x = F x ∧ fderiv ℝ g x = J x ∧
      fderiv ℝ (fderiv ℝ g) x = H x := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ g) U :=
    hg.fderiv_of_isOpen hU (by norm_num)
  have hfirst : EqOn (fderiv ℝ g) J T := by
    intro x hx
    have hdif : DifferentiableAt ℝ g x :=
      (hg.differentiableOn (by norm_num) x (hm hx)).differentiableAt (hU.mem_nhds (hm hx))
    rw [← fderivWithin_eq_fderiv (hT x hx) hdif]
    exact ((hJ x hx).congr' he hx).fderivWithin (hT x hx)
  intro x hx
  refine ⟨he hx, hfirst hx, ?_⟩
  have hdif : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hd.differentiableOn_one x (hm hx)).differentiableAt (hU.mem_nhds (hm hx))
  rw [← fderivWithin_eq_fderiv (hT x hx) hdif]
  exact ((hH x hx).congr' hfirst hx).fderivWithin (hT x hx)

/-- The reflection's three coefficients have sum of absolute values seventeen. -/
private lemma je_reflect_sum_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v w : V} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖(6 : ℝ) • u - (8 : ℝ) • v + (3 : ℝ) • w‖ ≤ 17 * M := by
  calc
    _ ≤ ‖(6 : ℝ) • u - (8 : ℝ) • v‖ + ‖(3 : ℝ) • w‖ := norm_add_le _ _
    _ ≤ (‖(6 : ℝ) • u‖ + ‖(8 : ℝ) • v‖) + ‖(3 : ℝ) • w‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ = 6 * ‖u‖ + 8 * ‖v‖ + 3 * ‖w‖ := by
      norm_num [norm_smul, Real.norm_eq_abs]
    _ ≤ _ := by linarith only [hu, hv, hw]

/-- The explicit reflection has a bounded order-two extension operator norm. -/
theorem secondOrderReflection_bound (k : Fin n) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ R : ℝ, 0 < R →
      ∀ f : Scalar n, ContDiffOn ℝ 2 f (closedHalfBox k R) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ x ∈ closedHalfBox k R,
        |f x| ≤ A ∧
        ‖fderivWithin ℝ f (closedHalfBox k R) x‖ ≤ A ∧
        ‖fderivWithin ℝ
          (fun y => fderivWithin ℝ f (closedHalfBox k R) y)
          (closedHalfBox k R) x‖ ≤ A) →
      ∀ x ∈ coordBox n (R / 3),
        |secondOrderReflection k f x| ≤ C * A ∧
        ‖fderiv ℝ (secondOrderReflection k f) x‖ ≤ C * A ∧
        ‖fderiv ℝ (fderiv ℝ (secondOrderReflection k f)) x‖ ≤ C * A := by
  classical
  let L₁ := je_scaleCLM k (-1)
  let L₂ := je_scaleCLM k (-2)
  let L₃ := je_scaleCLM k (-3)
  let B := 1 + ‖L₁‖ + ‖L₂‖ + ‖L₃‖
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith only [norm_nonneg L₁, norm_nonneg L₂, norm_nonneg L₃]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hB₁ : ‖L₁‖ ≤ B := by
    dsimp only [B]
    linarith only [norm_nonneg L₂, norm_nonneg L₃]
  have hB₂ : ‖L₂‖ ≤ B := by
    dsimp only [B]
    linarith only [norm_nonneg L₁, norm_nonneg L₃]
  have hB₃ : ‖L₃‖ ≤ B := by
    dsimp only [B]
    linarith only [norm_nonneg L₁, norm_nonneg L₂]
  have hBB : B ≤ B ^ 2 := by
    calc
      B = B * 1 := (mul_one B).symm
      _ ≤ B * B := mul_le_mul_of_nonneg_left hB hB0
      _ = B ^ 2 := (pow_two B).symm
  let C := 17 * B ^ 2
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith only [hB, hBB]
  have hC₀ : 17 ≤ C := by dsimp only [C]; linarith only [hB, hBB]
  have hC₁ : 17 * B ≤ C := by dsimp only [C]; linarith only [hBB]
  refine ⟨C, hC, ?_⟩
  intro R hR f hf A hA hb x hx
  let S := closedHalfBox k R
  let U := coordBox n (R / 3)
  let P := U ∩ {z : E n | 0 ≤ z k}
  let N := U ∩ {z : E n | z k ≤ 0}
  let g := secondOrderReflection k f
  have hU : IsOpen U := je_box_open _
  have hg : ContDiffOn ℝ 2 g U := secondOrderReflection_contDiff hR hf
  have hsub : coordBox n R ⊆ closedCoordBox n R :=
    fun z hz j => (hz j).le
  have hS : UniqueDiffOn ℝ S := by
    simpa only [S, closedHalfBox, modelHalfSpace, one_mul] using
      je_reflect_half_unique hR (je_reflect_boxes_convex R).2 hsub k 1 (Or.inl rfl)
  have hsmall : 0 < R / 3 := by linarith only [hR]
  have hP : UniqueDiffOn ℝ P := by
    simpa only [P, U, one_mul] using
      je_reflect_half_unique hsmall (je_reflect_boxes_convex (R / 3)).1
        (subset_rfl : coordBox n (R / 3) ⊆ coordBox n (R / 3)) k 1 (Or.inl rfl)
  have hN : UniqueDiffOn ℝ N := by
    simpa only [N, U, neg_mul, one_mul, neg_nonneg] using
      je_reflect_half_unique hsmall (je_reflect_boxes_convex (R / 3)).1
        (subset_rfl : coordBox n (R / 3) ⊆ coordBox n (R / 3)) k (-1) (Or.inr rfl)
  have hPS : P ⊆ S := by
    intro z hz
    exact ⟨fun j => (hz.1 j).le.trans (by linarith only [hR]), hz.2⟩
  have hD : ContDiffOn ℝ 1 (fderivWithin ℝ f S) S :=
    hf.fderivWithin hS (by norm_num)
  by_cases hxk : 0 ≤ x k
  · have hxP : x ∈ P := ⟨hx, hxk⟩
    have he : EqOn g f P := fun y hy => secondOrderReflection_eq hy.2
    have hJ (y : E n) (hy : y ∈ P) :
        HasFDerivWithinAt f (fderivWithin ℝ f S y) P y :=
      ((hf.differentiableOn (by norm_num) y (hPS hy)).hasFDerivWithinAt).mono hPS
    have hH (y : E n) (hy : y ∈ P) :
        HasFDerivWithinAt (fderivWithin ℝ f S)
          (fderivWithin ℝ (fderivWithin ℝ f S) S y) P y :=
      ((hD.differentiableOn_one y (hPS hy)).hasFDerivWithinAt).mono hPS
    obtain ⟨h0, h1, h2⟩ := je_transfer_reflect_jets hU hg hP inter_subset_left
      he hJ hH x hxP
    change |g x| ≤ C * A ∧ ‖fderiv ℝ g x‖ ≤ C * A ∧
      ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C * A
    rw [h0, h1, h2]
    have hAC : A ≤ C * A := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hA
    obtain ⟨b₀, b₁, b₂⟩ := hb x (hPS hxP)
    exact ⟨b₀.trans hAC, b₁.trans hAC, b₂.trans hAC⟩
  · have hxN : x ∈ N := ⟨hx, le_of_not_ge hxk⟩
    have hm₁ : MapsTo L₁ N S := je_scale_maps k hR (by norm_num) (by norm_num)
    have hm₂ : MapsTo L₂ N S := je_scale_maps k hR (by norm_num) (by norm_num)
    have hm₃ : MapsTo L₃ N S := je_scale_maps k hR (by norm_num) (by norm_num)
    let F : Scalar n := fun y => 6 * f (L₁ y) - 8 * f (L₂ y) + 3 * f (L₃ y)
    let J : E n → E n →L[ℝ] ℝ := fun y =>
      (6 : ℝ) • je_scaleJet S f L₁ y - (8 : ℝ) • je_scaleJet S f L₂ y +
        (3 : ℝ) • je_scaleJet S f L₃ y
    let H : E n → E n →L[ℝ] (E n →L[ℝ] ℝ) := fun y =>
      (6 : ℝ) • je_scaleJet2 S f L₁ y - (8 : ℝ) • je_scaleJet2 S f L₂ y +
        (3 : ℝ) • je_scaleJet2 S f L₃ y
    have he : EqOn g F N := by
      intro y hy
      change secondOrderReflection k f y =
        6 * f (L₁ y) - 8 * f (L₂ y) + 3 * f (L₃ y)
      simp only [L₁, L₂, L₃, je_scaleCLM_apply]
      by_cases hy0 : 0 ≤ y k
      · have hz : y k = 0 := le_antisymm hy.2 hy0
        rw [secondOrderReflection_eq hy0]
        simp only [normalScale, hz, mul_zero, zero_smul, add_zero]
        ring
      · rw [secondOrderReflection, if_neg hy0]
    have hJ (y : E n) (hy : y ∈ N) : HasFDerivWithinAt F (J y) N y := by
      have h₁ := (je_scaleJet_deriv hf hS L₁ hm₁ hy).1.const_smul (6 : ℝ)
      have h₂ := (je_scaleJet_deriv hf hS L₂ hm₂ hy).1.const_smul (8 : ℝ)
      have h₃ := (je_scaleJet_deriv hf hS L₃ hm₃ hy).1.const_smul (3 : ℝ)
      exact (h₁.sub h₂).add h₃
    have hH (y : E n) (hy : y ∈ N) : HasFDerivWithinAt J (H y) N y := by
      have h₁ := (je_scaleJet_deriv hf hS L₁ hm₁ hy).2.const_smul (6 : ℝ)
      have h₂ := (je_scaleJet_deriv hf hS L₂ hm₂ hy).2.const_smul (8 : ℝ)
      have h₃ := (je_scaleJet_deriv hf hS L₃ hm₃ hy).2.const_smul (3 : ℝ)
      exact (h₁.sub h₂).add h₃
    obtain ⟨h0, h1, h2⟩ := je_transfer_reflect_jets hU hg hN inter_subset_left
      he hJ hH x hxN
    obtain ⟨b₁, d₁, e₁⟩ := hb (L₁ x) (hm₁ hxN)
    obtain ⟨b₂, d₂, e₂⟩ := hb (L₂ x) (hm₂ hxN)
    obtain ⟨b₃, d₃, e₃⟩ := hb (L₃ x) (hm₃ hxN)
    have hval : |F x| ≤ 17 * A := by
      rw [← Real.norm_eq_abs]
      exact je_reflect_sum_bound (by simpa only [Real.norm_eq_abs] using b₁)
        (by simpa only [Real.norm_eq_abs] using b₂)
        (by simpa only [Real.norm_eq_abs] using b₃)
    obtain ⟨j₁, q₁⟩ := je_scaleJet_bounds L₁ hA hB0 hB₁ d₁ e₁
    obtain ⟨j₂, q₂⟩ := je_scaleJet_bounds L₂ hA hB0 hB₂ d₂ e₂
    obtain ⟨j₃, q₃⟩ := je_scaleJet_bounds L₃ hA hB0 hB₃ d₃ e₃
    have hj : ‖J x‖ ≤ 17 * (B * A) := je_reflect_sum_bound j₁ j₂ j₃
    have hh : ‖H x‖ ≤ 17 * (B ^ 2 * A) := je_reflect_sum_bound q₁ q₂ q₃
    change |g x| ≤ C * A ∧ ‖fderiv ℝ g x‖ ≤ C * A ∧
      ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C * A
    rw [h0, h1, h2]
    refine ⟨hval.trans (mul_le_mul_of_nonneg_right hC₀ hA), ?_, ?_⟩
    · exact hj.trans ((mul_assoc 17 B A).symm.le.trans
        (mul_le_mul_of_nonneg_right hC₁ hA))
    · simpa only [C, mul_assoc] using hh

/-- Every point has a neighbourhood with a local order-two extension of the
closed-domain data. At boundary points the reflection is used in a strictly
smaller coordinate box, so all reflected source points stay in the chart. -/
private lemma je_local_c2_extension {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (hf : ContDiffOn ℝ 2 f (closure Ω))
    (x : E n) :
    ∃ U : Set (E n), U ∈ 𝓝 x ∧
      ∃ g : Scalar n, ContDiffOn ℝ 2 g U ∧
        ∀ y ∈ U, y ∈ closure Ω → g y = f y := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    refine ⟨univ, univ_mem, fun _ => f x, contDiffOn_const, ?_⟩
    intro y _ _
    have he : x = y := by
      ext i
      exact Fin.elim0 i
    exact congrArg f he
  · by_cases hx : x ∈ closure Ω
    · by_cases hi : x ∈ Ω
      · exact ⟨Ω, hΩ.isOpen.mem_nhds hi, f, hf.mono subset_closure, fun _ _ _ => rfl⟩
      · have hbdy : x ∈ frontier Ω := by
          rw [frontier, hΩ.isOpen.interior_eq]
          exact ⟨hx, hi⟩
        let k : Fin n := ⟨0, hn⟩
        obtain ⟨c, hb, hc⟩ := exists_boundary_normal_chart hΩ k hbdy
        have h0 : (0 : E n) ∈ coordBox n c.radius := by
          intro j
          simpa only [PiLp.zero_apply, abs_zero] using c.radius_pos
        have hxt : x ∈ c.target := hc ▸ c.maps_of h0
        have hxto : c.toChart x = 0 := by rw [← hc, c.left_inv 0 h0]
        let R := c.radius / 2
        have hR : 0 < R := half_pos c.radius_pos
        have hRlt : R < c.radius := half_lt_self c.radius_pos
        let S := closedHalfBox k R
        have hSQ : S ⊆ coordBox n c.radius := by
          intro z hz j
          exact (hz.1 j).trans_lt hRlt
        have hm : MapsTo c.ofChart S (closure Ω) := by
          intro z hz
          apply je_of_model c (hSQ hz)
          have hz0 : 0 ≤ z k := hz.2
          simpa [chartModel, hb, modelHalfSpace] using hz0
        let F : Scalar n := fun z => f (c.ofChart z)
        have hco : ContDiffOn ℝ 2 c.ofChart S :=
          (contDiffOn_infty.mp c.smooth_of 2).mono hSQ
        have hF : ContDiffOn ℝ 2 F S := hf.comp hco hm
        have hr := secondOrderReflection_contDiff hR hF
        have hsmall : 0 < R / 3 := by linarith only [hR]
        have hz0 : (0 : E n) ∈ coordBox n (R / 3) := by
          intro j
          simpa only [PiLp.zero_apply, abs_zero] using hsmall
        let U := c.target ∩ c.toChart ⁻¹' coordBox n (R / 3)
        have hto : ContinuousAt c.toChart x :=
          (c.smooth_to.continuousOn x hxt).continuousAt (c.target_open.mem_nhds hxt)
        have hnear : ∀ᶠ y in 𝓝 x, c.toChart y ∈ coordBox n (R / 3) := by
          apply hto.eventually
          rw [hxto]
          exact (je_box_open _).mem_nhds hz0
        have hU : U ∈ 𝓝 x := inter_mem (c.target_open.mem_nhds hxt) hnear
        have hct : ContDiffOn ℝ 2 c.toChart U :=
          (contDiffOn_infty.mp c.smooth_to 2).mono inter_subset_left
        have hmap : MapsTo c.toChart U (coordBox n (R / 3)) :=
          fun _ hy => hy.2
        let g : Scalar n := fun y => secondOrderReflection k F (c.toChart y)
        have hg : ContDiffOn ℝ 2 g U := hr.comp hct hmap
        refine ⟨U, hU, g, hg, ?_⟩
        intro y hy hycl
        have hy0 : 0 ≤ c.toChart y k := by
          simpa [chartModel, hb, modelHalfSpace] using je_to_model hΩ c hycl hy.1
        change secondOrderReflection k F (c.toChart y) = f y
        rw [secondOrderReflection_eq hy0]
        change f (c.ofChart (c.toChart y)) = f y
        rw [c.right_inv y hy.1]
    · refine ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx,
        fun _ => 0, contDiffOn_const, ?_⟩
      intro y hy hycl
      exact (hy hycl).elim

/-- A `C²` function on the smooth closure has a local ambient `C²` extension. -/
theorem exists_c2_extension {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hf : ContDiffOn ℝ 2 f (closure Ω)) :
    ∃ U : Set (E n), IsOpen U ∧ closure Ω ⊆ U ∧
      ∃ g : Scalar n, ContDiffOn ℝ 2 g U ∧
        EqOn g f (closure Ω) ∧
        ∀ x ∈ closure Ω,
          fderiv ℝ g x = dWithin Ω f x ∧
          fderiv ℝ (fderiv ℝ g) x = d2Within Ω f x := by
  classical
  let T (x : E n) : Set ℝ := if x ∈ closure Ω then {f x} else univ
  have hT (x : E n) : Convex ℝ (T x) := by
    by_cases hx : x ∈ closure Ω
    · simpa only [T, if_pos hx] using (convex_singleton (𝕜 := ℝ) (f x))
    · simpa only [T, if_neg hx] using (convex_univ : Convex ℝ (univ : Set ℝ))
  obtain ⟨g, hmem⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (𝓘(ℝ, E n)) (n := 2) hT (by
      intro x
      obtain ⟨U, hU, g, hg, he⟩ := je_local_c2_extension hΩ hf x
      refine ⟨U, hU, g, hg.contMDiffOn, ?_⟩
      intro y hy
      by_cases hycl : y ∈ closure Ω
      · simpa only [T, if_pos hycl, mem_singleton_iff] using he y hy hycl
      · simp only [T, if_neg hycl, mem_univ])
  have hg : ContDiff ℝ 2 (g : E n → ℝ) := g.contMDiff.contDiff
  have he : EqOn (g : E n → ℝ) f (closure Ω) := by
    intro x hx
    simpa only [T, if_pos hx, mem_singleton_iff] using hmem x
  have hfirst : EqOn (dWithin Ω (g : E n → ℝ))
      (fderiv ℝ (g : E n → ℝ)) (closure Ω) := by
    intro x hx
    exact fderivWithin_eq_fderiv (uniqueDiffOn_closure hΩ x hx)
      (hg.differentiable (by norm_num) x)
  have hd : ContDiff ℝ 1 (fderiv ℝ (g : E n → ℝ)) :=
    hg.fderiv_right (by norm_num)
  obtain ⟨h₁, h₂⟩ := within_jets_congr hΩ he
  refine ⟨univ, isOpen_univ, subset_univ _, g, hg.contDiffOn, he, ?_⟩
  intro x hx
  refine ⟨(hfirst hx).symm.trans (h₁ hx), ?_⟩
  have hsecond : d2Within Ω (g : E n → ℝ) x =
      fderiv ℝ (fderiv ℝ (g : E n → ℝ)) x := by
    unfold d2Within
    rw [fderivWithin_congr' (𝕜 := ℝ) hfirst hx]
    exact fderivWithin_eq_fderiv (uniqueDiffOn_closure hΩ x hx)
      (hd.differentiable (by norm_num) x)
  exact hsecond.symm.trans (h₂ hx)

/-- Order-two extensions can be chosen with a uniform bound near the closure. -/
theorem exists_bounded_c2_extension {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ f : Scalar n, C2Regular Ω f →
        ∃ U : Set (E n), IsOpen U ∧ closure Ω ⊆ U ∧
          ∃ g : Scalar n, ContDiffOn ℝ 2 g U ∧ EqOn g f (closure Ω) ∧
            ∀ x ∈ U,
              |g x| + ‖fderiv ℝ g x‖ +
                ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C * c2Norm Ω f := by
  refine ⟨2, by norm_num, ?_⟩
  intro f hf
  let N := c2Norm Ω f
  have hN0 : 0 ≤ N := add_nonneg
    (add_nonneg (je_sup_nonneg hf.2.1) (je_sup_nonneg hf.2.2.1))
    (je_sup_nonneg hf.2.2.2)
  rcases eq_or_lt_of_le hN0 with hzero | hpos
  · have hV : supNorm Ω f = 0 := by
      have h₁ := je_sup_nonneg hf.2.1
      have h₂ := je_sup_nonneg hf.2.2.1
      have h₃ := je_sup_nonneg hf.2.2.2
      change 0 = supNorm Ω f + supNorm Ω (dWithin Ω f) +
        supNorm Ω (d2Within Ω f) at hzero
      linarith only [hzero, h₁, h₂, h₃]
    have he : EqOn (fun _ : E n => (0 : ℝ)) f (closure Ω) := by
      intro x hx
      have h := je_point hf.2.1 hx
      rw [hV, norm_le_zero_iff] at h
      exact h.symm
    refine ⟨univ, isOpen_univ, subset_univ _, fun _ => 0, contDiffOn_const, he, ?_⟩
    intro x hx
    change |(0 : ℝ)| + ‖fderiv ℝ (fun _ : E n => (0 : ℝ)) x‖ +
      ‖fderiv ℝ (fderiv ℝ (fun _ : E n => (0 : ℝ))) x‖ ≤ 2 * N
    simpa using (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hN0)
  · obtain ⟨U, hU, hsub, g, hg, he, hj⟩ := exists_c2_extension hΩ hf.1
    let J : E n → ℝ := fun x => |g x| + ‖fderiv ℝ g x‖ +
      ‖fderiv ℝ (fderiv ℝ g) x‖
    have h₁ : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by norm_num)
    have h₂ : ContinuousOn (fderiv ℝ (fderiv ℝ g)) U :=
      h₁.continuousOn_fderiv_of_isOpen hU le_rfl
    have hJ : ContinuousOn J U := (hg.continuousOn.abs.add h₁.continuousOn.norm).add h₂.norm
    let V := {x | x ∈ U ∧ J x < 2 * N}
    have hV : IsOpen V := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      exact inter_mem (hU.mem_nhds hx.1)
        (((hJ x hx.1).continuousAt (hU.mem_nhds hx.1)).eventually (gt_mem_nhds hx.2))
    refine ⟨V, hV, ?_, g, hg.mono (fun _ hx => hx.1), he, fun x hx => hx.2.le⟩
    intro x hx
    have hv : J x ≤ N := by
      dsimp only [J, N, c2Norm, c1Norm]
      rw [← Real.norm_eq_abs, he hx, (hj x hx).1, (hj x hx).2]
      exact add_le_add (add_le_add (je_point hf.2.1 hx) (je_point hf.2.2.1 hx))
        (je_point hf.2.2.2 hx)
    exact ⟨hsub hx, hv.trans_lt (by linarith only [hpos])⟩

/-- Changing exterior values preserves the within derivative and regularity data. -/
theorem c2_representative_congr {Ω : Set (E n)} {φ f g : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (hfg : EqOn f g (closure Ω)) :
    (C2Regular Ω f ↔ C2Regular Ω g) ∧
      (∀ x ∈ closure Ω, dWithin Ω f x = dWithin Ω g x) ∧
      (∀ x ∈ closure Ω, d2Within Ω f x = d2Within Ω g x) := by
  obtain ⟨h₁, h₂⟩ := within_jets_congr hΩ hfg
  refine ⟨⟨fun hf => je_c2_reg hΩ (hf.1.congr (fun x hx => (hfg hx).symm)),
    fun hg => je_c2_reg hΩ (hg.1.congr (fun x hx => hfg hx))⟩, ?_, ?_⟩
  · intro x hx
    exact h₁ hx
  · intro x hx
    exact h₂ hx

/-- Scalar Hölder spaces are algebras under pointwise multiplication. -/
theorem holder_mul {Ω : Set (E n)} {θ : ℝ}
    (_hθ : 0 < θ) (_hθ1 : θ < 1) {f g : Scalar n}
    (hf : HolderRegular Ω θ f) (hg : HolderRegular Ω θ g) :
    HolderRegular Ω θ (fun x => f x * g x) ∧
      holderNorm Ω θ (fun x => f x * g x) ≤
        2 * holderNorm Ω θ f * holderNorm Ω θ g := by
  apply je_holder_product (p := fun u v : ℝ => u * v) hf hg (hf.1.mul hg.1)
  · intro u v
    exact (norm_mul u v).le
  · intro u u' v v'
    have he : u * v - u' * v' = (u - u') * v + u' * (v - v') := by ring
    rw [he]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])

/-- Inner products of Hölder vector fields obey the product estimate. -/
theorem holder_inner {Ω : Set (E n)} {θ : ℝ}
    (_hθ : 0 < θ) (_hθ1 : θ < 1) {F G : E n → E n}
    (hF : HolderRegular Ω θ F) (hG : HolderRegular Ω θ G) :
    HolderRegular Ω θ (fun x => inner ℝ (F x) (G x)) ∧
      holderNorm Ω θ (fun x => inner ℝ (F x) (G x)) ≤
        2 * holderNorm Ω θ F * holderNorm Ω θ G := by
  apply je_holder_product (p := fun u v : E n => inner ℝ u v) hF hG
    (hF.1.inner hG.1)
  · exact norm_inner_le_norm
  · intro u u' v v'
    have he : inner ℝ u v - inner ℝ u' v' =
        inner ℝ (u - u') v + inner ℝ u' (v - v') := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [he]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

/-- A scalar derivative bound gives a sup norm composition difference bound. -/
theorem composition_sup_difference {Ω : Set (E n)}
    {p : ℝ → ℝ} {l r L : ℝ} (_hlr : l ≤ r) (hL : 0 ≤ L)
    (hp : ∀ y ∈ Icc l r, DifferentiableAt ℝ p y)
    (hp' : ∀ y ∈ Icc l r, |deriv p y| ≤ L)
    {f g : Scalar n}
    (hf : ValuesBounded Ω f) (hg : ValuesBounded Ω g)
    (hfr : ∀ x ∈ closure Ω, f x ∈ Icc l r)
    (hgr : ∀ x ∈ closure Ω, g x ∈ Icc l r) :
    supNorm Ω (fun x => p (f x) - p (g x)) ≤
      L * supNorm Ω (fun x => f x - g x) := by
  have hv := je_sup_from (Ω := Ω) (g := fun x => f x - g x)
    (add_nonneg (je_sup_nonneg hf) (je_sup_nonneg hg))
    (fun x hx => (norm_sub_le (f x) (g x)).trans
      (add_le_add (je_point hf hx) (je_point hg hx)))
  apply (je_sup_from (mul_nonneg hL (je_sup_nonneg hv.1)) ?_).2
  intro x hx
  have h := (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le
    hp (fun y hy => by simpa only [Real.norm_eq_abs] using hp' y hy) (hgr x hx) (hfr x hx)
  exact h.trans (mul_le_mul_of_nonneg_left (je_point hv.1 hx) hL)

/-- A scalar derivative bound controls composition in the spatial Hölder norm. -/
theorem composition_holder {Ω : Set (E n)} {θ : ℝ}
    (_hθ : 0 < θ) (_hθ1 : θ < 1)
    {p : ℝ → ℝ} {l r A L : ℝ} (_hlr : l ≤ r)
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hp : ∀ y ∈ Icc l r, DifferentiableAt ℝ p y)
    (hp0 : ∀ y ∈ Icc l r, |p y| ≤ A)
    (hp1 : ∀ y ∈ Icc l r, |deriv p y| ≤ L)
    {f : Scalar n} (hf : HolderRegular Ω θ f)
    (hfr : ∀ x ∈ closure Ω, f x ∈ Icc l r) :
    HolderRegular Ω θ (fun x => p (f x)) ∧
      holderNorm Ω θ (fun x => p (f x)) ≤
        A + L * holderSeminorm Ω θ f := by
  have hc : ContinuousOn p (Icc l r) :=
    fun x hx => (hp x hx).continuousAt.continuousWithinAt
  apply je_holder_from hA (mul_nonneg hL (je_semi_nonneg hf.2.2))
    (hc.comp hf.1 hfr)
  · intro x hx
    have hsimpa := hp0 (f x) (hfr x hx)
    exact hsimpa
  · intro x hx y hy
    have h := (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le
      hp (fun z hz => by simpa only [Real.norm_eq_abs] using hp1 z hz) (hfr y hy) (hfr x hx)
    exact h.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (je_inc hf.2.2 hx hy) hL)

/-- Smooth scalar composition is Lipschitz on bounded positive-order sets. -/
theorem composition_c1_difference {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {p : ℝ → ℝ} {l r R : ℝ} (_hlr : l < r) (hR : 0 ≤ R)
    (hp : ∀ y ∈ Icc l r, ContDiffAt ℝ 2 p y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f g : Scalar n, C1Regular Ω f → C1Regular Ω g →
        c1Norm Ω f ≤ R → c1Norm Ω g ≤ R →
        (∀ x ∈ closure Ω, f x ∈ Icc l r) →
        (∀ x ∈ closure Ω, g x ∈ Icc l r) →
        C1Regular Ω (fun x => p (f x)) ∧
        C1Regular Ω (fun x => p (g x)) ∧
        c1Norm Ω (fun x => p (f x) - p (g x)) ≤
          C * c1Norm Ω (fun x => f x - g x) := by
  have hp' (y : ℝ) (hy : y ∈ Icc l r) : ContDiffAt ℝ 1 (deriv p) y := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ p) y := (hp y hy).fderiv_right (by norm_num)
    have hh := h.clm_apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => (1 : ℝ)) y)
    simpa only [fderiv_apply_one_eq_deriv] using hh
  have hpcont : ContinuousOn (deriv p) (Icc l r) :=
    fun y hy => (hp' y hy).continuousAt.continuousWithinAt
  have hp2cont : ContinuousOn (deriv (deriv p)) (Icc l r) := by
    intro y hy
    have h : ContDiffAt ℝ 0 (fderiv ℝ (deriv p)) y :=
      (hp' y hy).fderiv_right (by norm_num)
    have hc := h.continuousAt.clm_apply (continuousAt_const :
      ContinuousAt (fun _ : ℝ => (1 : ℝ)) y)
    simpa only [fderiv_apply_one_eq_deriv] using hc.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hpcont
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hp2cont
  let B := max 0 B₀
  let D := max 0 D₀
  have hB : 0 ≤ B := le_max_left _ _
  have hD : 0 ≤ D := le_max_left _ _
  have hB' (y : ℝ) (hy : y ∈ Icc l r) : ‖deriv p y‖ ≤ B :=
    (hB₀ y hy).trans (le_max_right _ _)
  have hD' (y : ℝ) (hy : y ∈ Icc l r) : ‖deriv (deriv p) y‖ ≤ D :=
    (hD₀ y hy).trans (le_max_right _ _)
  have hpc : ContDiffOn ℝ 1 p (Icc l r) :=
    fun y hy => ((hp y hy).of_le (by norm_num)).contDiffWithinAt
  have hpd (y : ℝ) (hy : y ∈ Icc l r) : DifferentiableAt ℝ p y :=
    (hp y hy).differentiableAt (by norm_num)
  have hpdd (y : ℝ) (hy : y ∈ Icc l r) : DifferentiableAt ℝ (deriv p) y :=
    (hp' y hy).differentiableAt_one
  refine ⟨B + D * R, add_nonneg hB (mul_nonneg hD hR), ?_⟩
  intro f g hf hg hfR hgR hfr hgr
  have hpf : C1Regular Ω (fun x => p (f x)) := je_c1_reg hΩ (hpc.comp hf.1 hfr)
  have hpg : C1Regular Ω (fun x => p (g x)) := je_c1_reg hΩ (hpc.comp hg.1 hgr)
  have hfg := je_c1_reg hΩ (hf.1.sub hg.1)
  let U := supNorm Ω (fun x => f x - g x)
  let V := supNorm Ω (dWithin Ω (fun x => f x - g x))
  have hU : 0 ≤ U := je_sup_nonneg hfg.2.1
  have hV : 0 ≤ V := je_sup_nonneg hfg.2.2
  have hdF (x : E n) (hx : x ∈ closure Ω) :
      dWithin Ω (fun y => p (f y)) x = deriv p (f x) • dWithin Ω f x :=
    (((hpd (f x) (hfr x hx)).hasDerivAt).comp_hasFDerivWithinAt x
      (hf.1.differentiableOn_one x hx).hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_closure hΩ x hx)
  have hdG (x : E n) (hx : x ∈ closure Ω) :
      dWithin Ω (fun y => p (g y)) x = deriv p (g x) • dWithin Ω g x :=
    (((hpd (g x) (hgr x hx)).hasDerivAt).comp_hasFDerivWithinAt x
      (hg.1.differentiableOn_one x hx).hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_closure hΩ x hx)
  have hv : supNorm Ω (fun x => p (f x) - p (g x)) ≤ B * U := by
    apply (je_sup_from (mul_nonneg hB hU) ?_).2
    intro x hx
    exact ((convex_Icc l r).norm_image_sub_le_of_norm_deriv_le hpd hB'
      (hgr x hx) (hfr x hx)).trans
        (mul_le_mul_of_nonneg_left (je_point hfg.2.1 hx) hB)
  have hd : supNorm Ω (dWithin Ω (fun x => p (f x) - p (g x))) ≤
      B * V + D * R * U := by
    apply (je_sup_from (by positivity : 0 ≤ B * V + D * R * U) ?_).2
    intro x hx
    rw [je_deriv_sub hΩ hpf.1 hpg.1 hx, hdF x hx, hdG x hx]
    have hsplit : deriv p (f x) • dWithin Ω f x - deriv p (g x) • dWithin Ω g x =
        deriv p (f x) • (dWithin Ω f x - dWithin Ω g x) +
          (deriv p (f x) - deriv p (g x)) • dWithin Ω g x := by
      rw [smul_sub, sub_smul]
      abel
    rw [hsplit]
    have hDf : ‖dWithin Ω f x - dWithin Ω g x‖ ≤ V := by
      rw [← je_deriv_sub hΩ hf.1 hg.1 hx]
      exact je_point hfg.2.2 hx
    have hDg : ‖dWithin Ω g x‖ ≤ R :=
      (je_point hg.2.2 hx).trans ((je_c1_components hg).2.trans hgR)
    have hpdif : ‖deriv p (f x) - deriv p (g x)‖ ≤ D * U :=
      ((convex_Icc l r).norm_image_sub_le_of_norm_deriv_le hpdd hD'
        (hgr x hx) (hfr x hx)).trans
          (mul_le_mul_of_nonneg_left (je_point hfg.2.1 hx) hD)
    calc
      _ ≤ ‖deriv p (f x) • (dWithin Ω f x - dWithin Ω g x)‖ +
          ‖(deriv p (f x) - deriv p (g x)) • dWithin Ω g x‖ := norm_add_le _ _
      _ ≤ B * V + (D * U) * R := by
        rw [norm_smul, norm_smul]
        exact add_le_add
          (mul_le_mul (hB' _ (hfr x hx)) hDf (norm_nonneg _) hB)
          (mul_le_mul hpdif hDg (norm_nonneg _) (mul_nonneg hD hU))
      _ = _ := by ring
  refine ⟨hpf, hpg, ?_⟩
  change supNorm Ω (fun x => p (f x) - p (g x)) +
    supNorm Ω (dWithin Ω (fun x => p (f x) - p (g x))) ≤ (B + D * R) * (U + V)
  nlinarith only [hv, hd, mul_nonneg (mul_nonneg hD hR) hV]

/-- Hölder exponents can be lowered by interpolation with the sup norm. -/
theorem holder_interpolation {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set (E n)} {η θ : ℝ}
    (hη : 0 < η) (hηθ : η < θ) (_hθ1 : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ f : E n → V, HolderRegular Ω θ f →
        HolderRegular Ω η f ∧
        holderNorm Ω η f ≤
          C * (supNorm Ω f) ^ (1 - η / θ) *
            (holderNorm Ω θ f) ^ (η / θ) := by
  let q := η / θ
  have hθ : 0 < θ := hη.trans hηθ
  have hq0 : 0 < q := div_pos hη hθ
  have hq1 : q < 1 := (div_lt_one hθ).mpr hηθ
  have hq : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  refine ⟨3, by norm_num, ?_⟩
  intro f hf
  let A := supNorm Ω f
  let B := holderNorm Ω θ f
  have hA : 0 ≤ A := je_sup_nonneg hf.2.1
  have hS := je_semi_nonneg hf.2.2
  have hAB : A ≤ B := le_add_of_nonneg_right hS
  have hB : 0 ≤ B := hA.trans hAB
  have hL : holderSeminorm Ω θ f ≤ B := le_add_of_nonneg_left hA
  let P := A ^ (1 - q) * B ^ q
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  have hAP : A ≤ P := je_mix hA le_rfl hAB hq0.le hq1.le
  have htwo : (2 : ℝ) ^ (1 - q) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith only [hq0] : 1 - q ≤ 1)
    simpa only [Real.rpow_one] using h
  have heθ : θ * q = η := by dsimp only [q]; field_simp [hθ.ne']
  have hd (x : E n) (hx : x ∈ closure Ω) (y : E n) (hy : y ∈ closure Ω) :
      ‖f x - f y‖ ≤ (2 * P) * ‖x - y‖ ^ η := by
    have h₁ : ‖f x - f y‖ ≤ 2 * A := by
      have h := (norm_sub_le _ _).trans
        (add_le_add (je_point hf.2.1 hx) (je_point hf.2.1 hy))
      linarith only [h]
    have h₂ : ‖f x - f y‖ ≤ B * ‖x - y‖ ^ θ :=
      (je_inc hf.2.2 hx hy).trans
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (norm_nonneg _) _))
    calc
      _ ≤ (2 * A) ^ (1 - q) * (B * ‖x - y‖ ^ θ) ^ q :=
        je_mix (norm_nonneg _) h₁ h₂ hq0.le hq1.le
      _ = (2 : ℝ) ^ (1 - q) * P * ‖x - y‖ ^ η := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hA,
          Real.mul_rpow hB (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg (x - y)), heθ]
        dsimp only [P]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo hP)
        (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hr, hb⟩ := je_holder_from hA (mul_nonneg (by norm_num) hP)
    hf.1 (fun x hx => je_point hf.2.1 hx) hd
  refine ⟨hr, hb.trans ?_⟩
  calc
    A + 2 * P ≤ 3 * P := by linarith only [hAP]
    _ = 3 * A ^ (1 - q) * B ^ q := by dsimp only [P]; ring

/-- First derivative Hölder bounds interpolate between first and second jets. -/
theorem c1Holder_interpolation {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ f : Scalar n, C2Regular Ω f →
        C1HolderRegular Ω θ f ∧
        c1HolderNorm Ω θ f ≤
          C * (c1Norm Ω f) ^ (1 - θ) * (c2Norm Ω f) ^ θ := by
  obtain ⟨I, hI, hi⟩ := je_c1_interpolate (Y := E n →L[ℝ] ℝ) hΩ hθ hθ1
  refine ⟨1 + I, by linarith, ?_⟩
  intro f hf
  have h1 : C1Regular Ω f := ⟨hf.1.of_le (by norm_num), hf.2.1, hf.2.2.1⟩
  have hder : C1Regular Ω (dWithin Ω f) :=
    ⟨hf.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num),
      hf.2.2.1, hf.2.2.2⟩
  obtain ⟨hr, hb⟩ := hi (dWithin Ω f) hder
  let A := c1Norm Ω f
  let B := c2Norm Ω f
  let P := A ^ (1 - θ) * B ^ θ
  have hA : 0 ≤ A := add_nonneg (je_sup_nonneg hf.2.1) (je_sup_nonneg hf.2.2.1)
  have hAB : A ≤ B := le_add_of_nonneg_right (je_sup_nonneg hf.2.2.2)
  have hB : 0 ≤ B := hA.trans hAB
  have hAP : A ≤ P := je_mix hA le_rfl hAB hθ.le hθ1.le
  have hv : supNorm Ω (dWithin Ω f) ≤ A := (je_c1_components h1).2
  have hd : c1Norm Ω (dWithin Ω f) ≤ B := by
    change supNorm Ω (dWithin Ω f) + supNorm Ω (d2Within Ω f) ≤
      supNorm Ω f + supNorm Ω (dWithin Ω f) + supNorm Ω (d2Within Ω f)
    linarith only [je_sup_nonneg hf.2.1]
  have hs : holderSeminorm Ω θ (dWithin Ω f) ≤ I * P := by
    calc
      _ ≤ holderNorm Ω θ (dWithin Ω f) := le_add_of_nonneg_left (je_sup_nonneg hr.2.1)
      _ ≤ I * (supNorm Ω (dWithin Ω f)) ^ (1 - θ) *
          (c1Norm Ω (dWithin Ω f)) ^ θ := hb
      _ ≤ I * A ^ (1 - θ) * B ^ θ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (je_sup_nonneg hder.2.1) hv (sub_nonneg.mpr hθ1.le))
            (zero_le_one.trans hI)
        · exact Real.rpow_le_rpow
            (add_nonneg (je_sup_nonneg hder.2.1) (je_sup_nonneg hder.2.2)) hd hθ.le
        · exact Real.rpow_nonneg
            (add_nonneg (je_sup_nonneg hder.2.1) (je_sup_nonneg hder.2.2)) θ
        · exact mul_nonneg (zero_le_one.trans hI) (Real.rpow_nonneg hA (1 - θ))
      _ = _ := by dsimp only [P]; ring
  refine ⟨⟨h1, hr.2.2⟩, ?_⟩
  change A + holderSeminorm Ω θ (dWithin Ω f) ≤ (1 + I) * A ^ (1 - θ) * B ^ θ
  calc
    _ ≤ P + I * P := add_le_add hAP hs
    _ = _ := by dsimp only [P]; ring

/-- Uniform Hölder bounds and sup norm continuity imply weaker Hölder continuity. -/
theorem lower_holder_continuity {X : Type*} [TopologicalSpace X]
    {Ω : Set (E n)} {φ : Scalar n}
    (_hΩ : IsSmoothBoundedDomain Ω φ)
    {η θ B : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ1 : θ < 1)
    {A : Set X} {x₀ : X} (hx₀ : x₀ ∈ A) {F : X → KFun Ω}
    (hF : ContinuousWithinAt F A x₀)
    (hreg : ∀ x ∈ A, HolderRegular Ω θ (ambient Ω (F x)))
    (hbound : ∀ x ∈ A, holderNorm Ω θ (ambient Ω (F x)) ≤ B) :
    Tendsto
      (fun x => holderNorm Ω η (ambient Ω (F x - F x₀)))
      (𝓝[A] x₀) (𝓝 0) := by
  obtain ⟨C, hC, hi⟩ := holder_interpolation (V := ℝ) hη hηθ hθ1
  let q := η / θ
  have hθ0 : 0 < θ := hη.trans hηθ
  have hq0 : 0 < q := div_pos hη hθ0
  have hq1 : q < 1 := (div_lt_one hθ0).mpr hηθ
  have hq : 0 < 1 - q := sub_pos.mpr hq1
  have hB0 : 0 ≤ B := (add_nonneg (je_sup_nonneg (hreg x₀ hx₀).2.1)
    (je_semi_nonneg (hreg x₀ hx₀).2.2)).trans (hbound x₀ hx₀)
  have hval : Tendsto (fun x => ‖F x - F x₀‖) (𝓝[A] x₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hF
  have hp : Tendsto (fun x => ‖F x - F x₀‖ ^ (1 - q)) (𝓝[A] x₀) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hq.le).tendsto 0).comp hval
    simpa only [Function.comp_def, Real.zero_rpow hq.ne'] using h
  have hlim : Tendsto (fun x => C * ‖F x - F x₀‖ ^ (1 - q) * (2 * B) ^ q)
      (𝓝[A] x₀) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hp).mul tendsto_const_nhds
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hd := (je_holder_sub (hreg x hx) (hreg x₀ hx₀)).1
    rw [← je_ambient_sub] at hd
    have hr := (hi _ hd).1
    exact add_nonneg (je_sup_nonneg hr.2.1) (je_semi_nonneg hr.2.2)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hd, hb⟩ := je_holder_sub (hreg x hx) (hreg x₀ hx₀)
    rw [← je_ambient_sub] at hd hb
    have hb' : holderNorm Ω θ (ambient Ω (F x - F x₀)) ≤ 2 * B := by
      linarith only [hb, hbound x hx, hbound x₀ hx₀]
    have h0 : 0 ≤ holderNorm Ω θ (ambient Ω (F x - F x₀)) :=
      add_nonneg (je_sup_nonneg hd.2.1) (je_semi_nonneg hd.2.2)
    have hi' := (hi _ hd).2
    rw [(supNorm_ambient Ω (F x - F x₀)).2] at hi'
    exact hi'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 hb' hq0.le)
      (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg (norm_nonneg _) _)))

/-- The Hölder norm controls the value norm. -/
theorem holder_controls_values {Ω : Set (E n)} {θ : ℝ} {f : Scalar n}
    (hf : HolderRegular Ω θ f) :
    supNorm Ω f ≤ holderNorm Ω θ f := by
  exact le_add_of_nonneg_right (je_semi_nonneg hf.2.2)

/-- The first-jet norm controls the value norm. -/
theorem c1_controls_values {Ω : Set (E n)} {f : Scalar n}
    (hf : C1Regular Ω f) : supNorm Ω f ≤ c1Norm Ω f := by
  exact (je_c1_components hf).1

/-- Forgetting first-derivative Hölder regularity decreases the norm. -/
theorem c1Holder_controls_c1 {Ω : Set (E n)} {θ : ℝ} {f : Scalar n}
    (hf : C1HolderRegular Ω θ f) :
    C1Regular Ω f ∧ c1Norm Ω f ≤ c1HolderNorm Ω θ f := by
  exact ⟨hf.1, le_add_of_nonneg_right (je_semi_nonneg hf.2)⟩

/-- Zero first-jet distance identifies value-space elements. -/
theorem c1_distance_eq_zero_iff {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f))
    (hg : C1Regular Ω (ambient Ω g)) :
    c1Norm Ω (ambient Ω (f - g)) = 0 ↔ f = g := by
  constructor
  · intro he
    have hr := je_c1_reg hΩ (g := ambient Ω (f - g)) (by
      rw [je_ambient_sub]
      exact hf.1.sub hg.1 : ContDiffOn ℝ 1 (ambient Ω (f - g)) (closure Ω))
    have h := (je_c1_components hr).1
    rw [(supNorm_ambient Ω (f - g)).2, he, norm_le_zero_iff] at h
    exact sub_eq_zero.mp h
  · intro he
    subst g
    rw [sub_self]
    have hz : ambient Ω (0 : KFun Ω) = fun _ => (0 : ℝ) := by
      classical
      funext x
      by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
    have hd : dWithin Ω (ambient Ω (0 : KFun Ω)) = fun _ => 0 := by
      rw [hz]
      funext x
      simp [dWithin]
    have hb : supNorm Ω (dWithin Ω (ambient Ω (0 : KFun Ω))) = 0 := by
      rw [hd]
      have h := je_sup_from (Ω := Ω) (g := fun _ : E n => (0 : E n →L[ℝ] ℝ))
        le_rfl (fun _ _ => norm_zero.le)
      exact le_antisymm h.2 (je_sup_nonneg h.1)
    unfold c1Norm
    rw [(supNorm_ambient Ω (0 : KFun Ω)).2, norm_zero, hb, add_zero]

/-- First-jet convergence implies uniform convergence. -/
theorem c1_convergence_implies_uniform {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : ℕ → KFun Ω} {g : KFun Ω}
    (hf : ∀ j, C1Regular Ω (ambient Ω (f j)))
    (hg : C1Regular Ω (ambient Ω g))
    (hlim : ConvergesFor
      (fun u v => c1Norm Ω (ambient Ω (u - v))) f g) :
    Tendsto f atTop (𝓝 g) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, ?_⟩
  intro j hj
  have hr := je_c1_reg hΩ (g := ambient Ω (f j - g)) (by
    rw [je_ambient_sub]
    exact (hf j).1.sub hg.1 : ContDiffOn ℝ 1 (ambient Ω (f j - g)) (closure Ω))
  rw [dist_eq_norm, ← (supNorm_ambient Ω (f j - g)).2]
  exact (je_c1_components hr).1.trans_lt (hN j hj)

/-- Finite-chart interpolation from first jets to Hölder values. -/
theorem c1_to_holder_interpolation {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : Scalar n, C1Regular Ω f →
      HolderRegular Ω θ f ∧
      holderNorm Ω θ f ≤
        C * (supNorm Ω f) ^ (1 - θ) * (c1Norm Ω f) ^ θ := by
  exact je_c1_interpolate hΩ hθ hθ1

/-- Compactness and unique within derivatives supply the finite first-jet bounds. -/
theorem c1Regular_of_contDiffOn {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hf : ContDiffOn ℝ 1 f (closure Ω)) : C1Regular Ω f := by
  exact je_c1_reg hΩ hf

/-- Compactness supplies the finite second-jet bounds for classical closure data. -/
theorem c2Regular_of_contDiffOn {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hf : ContDiffOn ℝ 2 f (closure Ω)) : C2Regular Ω f := by
  exact je_c2_reg hΩ hf

end

end Chemotaxis.HigherDim.Existence
