import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.NormalAtlas
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Divergence

/-!
# Completeness, finite-order extensions, and Hölder estimates

This file contains G04--G07. Function spaces are subtypes of bounded
continuous functions on the closure; their elements therefore do not
distinguish arbitrary exterior representatives. Completeness is recorded
with explicit norm Cauchy and convergence predicates.
-/

open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators

namespace ShenWork.HigherDim.Existence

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

/-- The Hölder norm gives a complete space on the compact closure. -/
theorem holder_complete {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) {f : ℕ → KFun Ω}
    (hf : ∀ j, HolderRegular Ω θ (ambient Ω (f j)))
    (hC : CauchyFor
      (fun u v => holderNorm Ω θ (ambient Ω (u - v))) f) :
    ∃ g : KFun Ω, HolderRegular Ω θ (ambient Ω g) ∧
      ConvergesFor
        (fun u v => holderNorm Ω θ (ambient Ω (u - v))) f g := by
  sorry

/-- Uniform convergence of first jets makes the `C¹` space complete. -/
theorem c1_complete {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : ℕ → KFun Ω}
    (hf : ∀ j, C1Regular Ω (ambient Ω (f j)))
    (hC : CauchyFor
      (fun u v => c1Norm Ω (ambient Ω (u - v))) f) :
    ∃ g : KFun Ω, C1Regular Ω (ambient Ω g) ∧
      ConvergesFor
        (fun u v => c1Norm Ω (ambient Ω (u - v))) f g := by
  sorry

/-- Uniform convergence of second jets makes the `C²` space complete. -/
theorem c2_complete {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : ℕ → KFun Ω}
    (hf : ∀ j, C2Regular Ω (ambient Ω (f j)))
    (hC : CauchyFor
      (fun u v => c2Norm Ω (ambient Ω (u - v))) f) :
    ∃ g : KFun Ω, C2Regular Ω (ambient Ω g) ∧
      ConvergesFor
        (fun u v => c2Norm Ω (ambient Ω (u - v))) f g := by
  sorry

/-- The first-derivative Hölder norm gives a complete space. -/
theorem c1Holder_complete {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) {f : ℕ → KFun Ω}
    (hf : ∀ j, C1HolderRegular Ω θ (ambient Ω (f j)))
    (hC : CauchyFor
      (fun u v => c1HolderNorm Ω θ (ambient Ω (u - v))) f) :
    ∃ g : KFun Ω, C1HolderRegular Ω θ (ambient Ω g) ∧
      ConvergesFor
        (fun u v => c1HolderNorm Ω θ (ambient Ω (u - v))) f g := by
  sorry

/-- Forgetting second derivatives preserves regularity and decreases the norm. -/
theorem c2_controls_c1 {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (hf : C2Regular Ω f) :
    C1Regular Ω f ∧ c1Norm Ω f ≤ c2Norm Ω f := by
  sorry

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
  sorry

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

/-- The order-two reflection has matching derivatives through the interface. -/
theorem secondOrderReflection_contDiff {k : Fin n} {R : ℝ}
    (hR : 0 < R) {f : Scalar n}
    (hf : ContDiffOn ℝ 2 f (closedHalfBox k R)) :
    ContDiffOn ℝ 2 (secondOrderReflection k f) (coordBox n (R / 3)) := by
  sorry

/-- The explicit reflection leaves the function unchanged on its positive half. -/
theorem secondOrderReflection_eq {k : Fin n} {f : Scalar n} {z : E n}
    (hz : 0 ≤ z k) :
    secondOrderReflection k f z = f z := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- Changing exterior values preserves the within derivative and regularity data. -/
theorem c2_representative_congr {Ω : Set (E n)} {φ f g : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (hfg : EqOn f g (closure Ω)) :
    (C2Regular Ω f ↔ C2Regular Ω g) ∧
      (∀ x ∈ closure Ω, dWithin Ω f x = dWithin Ω g x) ∧
      (∀ x ∈ closure Ω, d2Within Ω f x = d2Within Ω g x) := by
  sorry

/-- Scalar Hölder spaces are algebras under pointwise multiplication. -/
theorem holder_mul {Ω : Set (E n)} {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) {f g : Scalar n}
    (hf : HolderRegular Ω θ f) (hg : HolderRegular Ω θ g) :
    HolderRegular Ω θ (fun x => f x * g x) ∧
      holderNorm Ω θ (fun x => f x * g x) ≤
        2 * holderNorm Ω θ f * holderNorm Ω θ g := by
  sorry

/-- Inner products of Hölder vector fields obey the product estimate. -/
theorem holder_inner {Ω : Set (E n)} {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) {F G : E n → E n}
    (hF : HolderRegular Ω θ F) (hG : HolderRegular Ω θ G) :
    HolderRegular Ω θ (fun x => inner ℝ (F x) (G x)) ∧
      holderNorm Ω θ (fun x => inner ℝ (F x) (G x)) ≤
        2 * holderNorm Ω θ F * holderNorm Ω θ G := by
  sorry

/-- A scalar derivative bound gives a sup norm composition difference bound. -/
theorem composition_sup_difference {Ω : Set (E n)}
    {p : ℝ → ℝ} {l r L : ℝ} (hlr : l ≤ r) (hL : 0 ≤ L)
    (hp : ∀ y ∈ Icc l r, DifferentiableAt ℝ p y)
    (hp' : ∀ y ∈ Icc l r, |deriv p y| ≤ L)
    {f g : Scalar n}
    (hf : ValuesBounded Ω f) (hg : ValuesBounded Ω g)
    (hfr : ∀ x ∈ closure Ω, f x ∈ Icc l r)
    (hgr : ∀ x ∈ closure Ω, g x ∈ Icc l r) :
    supNorm Ω (fun x => p (f x) - p (g x)) ≤
      L * supNorm Ω (fun x => f x - g x) := by
  sorry

/-- A scalar derivative bound controls composition in the spatial Hölder norm. -/
theorem composition_holder {Ω : Set (E n)} {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1)
    {p : ℝ → ℝ} {l r A L : ℝ} (hlr : l ≤ r)
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hp : ∀ y ∈ Icc l r, DifferentiableAt ℝ p y)
    (hp0 : ∀ y ∈ Icc l r, |p y| ≤ A)
    (hp1 : ∀ y ∈ Icc l r, |deriv p y| ≤ L)
    {f : Scalar n} (hf : HolderRegular Ω θ f)
    (hfr : ∀ x ∈ closure Ω, f x ∈ Icc l r) :
    HolderRegular Ω θ (fun x => p (f x)) ∧
      holderNorm Ω θ (fun x => p (f x)) ≤
        A + L * holderSeminorm Ω θ f := by
  sorry

/-- Smooth scalar composition is Lipschitz on bounded positive-order sets. -/
theorem composition_c1_difference {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {p : ℝ → ℝ} {l r R : ℝ} (hlr : l < r) (hR : 0 ≤ R)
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
  sorry

/-- Hölder exponents can be lowered by interpolation with the sup norm. -/
theorem holder_interpolation {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set (E n)} {η θ : ℝ}
    (hη : 0 < η) (hηθ : η < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ f : E n → V, HolderRegular Ω θ f →
        HolderRegular Ω η f ∧
        holderNorm Ω η f ≤
          C * (supNorm Ω f) ^ (1 - η / θ) *
            (holderNorm Ω θ f) ^ (η / θ) := by
  sorry

/-- First derivative Hölder bounds interpolate between first and second jets. -/
theorem c1Holder_interpolation {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ f : Scalar n, C2Regular Ω f →
        C1HolderRegular Ω θ f ∧
        c1HolderNorm Ω θ f ≤
          C * (c1Norm Ω f) ^ (1 - θ) * (c2Norm Ω f) ^ θ := by
  sorry

/-- Uniform Hölder bounds and sup norm continuity imply weaker Hölder continuity. -/
theorem lower_holder_continuity {X : Type*} [TopologicalSpace X]
    {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {η θ B : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ1 : θ < 1)
    {A : Set X} {x₀ : X} (hx₀ : x₀ ∈ A) {F : X → KFun Ω}
    (hF : ContinuousWithinAt F A x₀)
    (hreg : ∀ x ∈ A, HolderRegular Ω θ (ambient Ω (F x)))
    (hbound : ∀ x ∈ A, holderNorm Ω θ (ambient Ω (F x)) ≤ B) :
    Tendsto
      (fun x => holderNorm Ω η (ambient Ω (F x - F x₀)))
      (𝓝[A] x₀) (𝓝 0) := by
  sorry

/-- The Hölder norm controls the value norm. -/
theorem holder_controls_values {Ω : Set (E n)} {θ : ℝ} {f : Scalar n}
    (hf : HolderRegular Ω θ f) :
    supNorm Ω f ≤ holderNorm Ω θ f := by
  sorry

/-- The first-jet norm controls the value norm. -/
theorem c1_controls_values {Ω : Set (E n)} {f : Scalar n}
    (hf : C1Regular Ω f) : supNorm Ω f ≤ c1Norm Ω f := by
  sorry

/-- Forgetting first-derivative Hölder regularity decreases the norm. -/
theorem c1Holder_controls_c1 {Ω : Set (E n)} {θ : ℝ} {f : Scalar n}
    (hf : C1HolderRegular Ω θ f) :
    C1Regular Ω f ∧ c1Norm Ω f ≤ c1HolderNorm Ω θ f := by
  sorry

/-- Zero first-jet distance identifies value-space elements. -/
theorem c1_distance_eq_zero_iff {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f))
    (hg : C1Regular Ω (ambient Ω g)) :
    c1Norm Ω (ambient Ω (f - g)) = 0 ↔ f = g := by
  sorry

/-- First-jet convergence implies uniform convergence. -/
theorem c1_convergence_implies_uniform {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : ℕ → KFun Ω} {g : KFun Ω}
    (hf : ∀ j, C1Regular Ω (ambient Ω (f j)))
    (hg : C1Regular Ω (ambient Ω g))
    (hlim : ConvergesFor
      (fun u v => c1Norm Ω (ambient Ω (u - v))) f g) :
    Tendsto f atTop (𝓝 g) := by
  sorry

/-- Finite-chart interpolation from first jets to Hölder values. -/
theorem c1_to_holder_interpolation {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : Scalar n, C1Regular Ω f →
      HolderRegular Ω θ f ∧
      holderNorm Ω θ f ≤
        C * (supNorm Ω f) ^ (1 - θ) * (c1Norm Ω f) ^ θ := by
  sorry

/-- Compactness and unique within derivatives supply the finite first-jet bounds. -/
theorem c1Regular_of_contDiffOn {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hf : ContDiffOn ℝ 1 f (closure Ω)) : C1Regular Ω f := by
  sorry

/-- Compactness supplies the finite second-jet bounds for classical closure data. -/
theorem c2Regular_of_contDiffOn {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hf : ContDiffOn ℝ 2 f (closure Ω)) : C2Regular Ω f := by
  sorry

end

end ShenWork.HigherDim.Existence
