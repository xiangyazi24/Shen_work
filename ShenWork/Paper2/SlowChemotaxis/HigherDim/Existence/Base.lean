import ShenWork.Paper2.SlowChemotaxis.HigherDim.Solution
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Divergence

/-!
# Concrete values, within derivatives, and finite norms

The Banach space is the existing space of bounded continuous maps on the closure.
Ambient representatives are used with within derivatives.
All real supremum norms have explicit boundedness predicates.
-/

open MeasureTheory Set Filter Topology Laplacian
open scoped ContDiff BigOperators

namespace ShenWork.HigherDim.Existence

noncomputable section

/-- The ambient Euclidean space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An ambient scalar function. -/
abbrev Scalar (n : ℕ) := E n → ℝ

/-- The Banach space of bounded continuous values on the closure. -/
abbrev KFun {n : ℕ} (Ω : Set (E n)) :=
  BoundedContinuousFunction (↥(closure Ω)) ℝ

/-- The zero ambient representative of a function on the closure. -/
noncomputable def ambient {n : ℕ} (Ω : Set (E n)) (f : KFun Ω) : Scalar n := by
  classical
  exact fun x => if hx : x ∈ closure Ω then f ⟨x, hx⟩ else 0

/-- Restriction of a relatively continuous function is continuous. -/
theorem continuous_restrict {n : ℕ} {Ω : Set (E n)} {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) :
    Continuous (fun x : ↥(closure Ω) => f x) := by
  sorry

/-- A value bound supplies the bounded-diameter field of a bounded continuous map. -/
theorem bounded_restrict {n : ℕ} {Ω : Set (E n)} {f : Scalar n}
    (hf : ∃ C : ℝ, ∀ x ∈ closure Ω, |f x| ≤ C) :
    ∃ C : ℝ, ∀ x y : ↥(closure Ω), dist (f x) (f y) ≤ C := by
  sorry

/-- Form a bounded continuous restriction using explicit proofs. -/
noncomputable def ofAmbient {n : ℕ} (Ω : Set (E n)) (f : Scalar n)
    (hc : ContinuousOn f (closure Ω))
    (hb : ∃ C : ℝ, ∀ x ∈ closure Ω, |f x| ≤ C) : KFun Ω :=
  { toFun := fun x => f x
    continuous_toFun := continuous_restrict hc
    map_bounded' := bounded_restrict hb }

/-- Continuous data on the compact closure are bounded. -/
theorem bounded_of_continuousOn {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) :
    ∃ C : ℝ, ∀ x ∈ closure Ω, |f x| ≤ C := by
  sorry

/-- Restrict continuous ambient data on the fixed smooth bounded domain. -/
noncomputable def restrictContinuous {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (f : Scalar n)
    (hf : ContinuousOn f (closure Ω)) : KFun Ω :=
  ofAmbient Ω f hf (bounded_of_continuousOn hΩ hf)

/-- The representative has the prescribed values on the closure. -/
theorem ambient_apply {n : ℕ} {Ω : Set (E n)} (f : KFun Ω)
    {x : E n} (hx : x ∈ closure Ω) :
    ambient Ω f x = f ⟨x, hx⟩ := by
  sorry

/-- Norm values, with zero inserted to make the set nonempty. -/
def normValues {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (f : E n → Y) : Set ℝ :=
  insert 0 {r | ∃ x ∈ closure Ω, r = ‖f x‖}

/-- Finiteness of the value supremum. -/
def ValuesBounded {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (f : E n → Y) : Prop :=
  BddAbove (normValues Ω f)

/-- The real-valued supremum norm, used together with its finiteness predicate. -/
noncomputable def supNorm {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (f : E n → Y) : ℝ :=
  sSup (normValues Ω f)

/-- Hölder quotients, with zero inserted. -/
def holderValues {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : Set ℝ :=
  insert 0 {r | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
    x ≠ y ∧ r = ‖f x - f y‖ / ‖x - y‖ ^ θ}

/-- Finiteness of the Hölder seminorm. -/
def HolderFinite {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : Prop :=
  BddAbove (holderValues Ω θ f)

/-- The real-valued Hölder seminorm. -/
noncomputable def holderSeminorm {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : ℝ :=
  sSup (holderValues Ω θ f)

/-- The value norm plus Hölder seminorm. -/
noncomputable def holderNorm {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : ℝ :=
  supNorm Ω f + holderSeminorm Ω θ f

/-- First derivative within the closure. -/
noncomputable def dWithin {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) (x : E n) : E n →L[ℝ] Y :=
  fderivWithin ℝ f (closure Ω) x

/-- Derivative of the first derivative trace, within the closure. -/
noncomputable def d2Within {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) (x : E n) :
    E n →L[ℝ] (E n →L[ℝ] Y) :=
  fderivWithin ℝ (dWithin Ω f) (closure Ω) x

/-- The concrete first-order norm. -/
noncomputable def c1Norm {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) : ℝ :=
  supNorm Ω f + supNorm Ω (dWithin Ω f)

/-- The concrete second-order norm. -/
noncomputable def c2Norm {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) : ℝ :=
  c1Norm Ω f + supNorm Ω (d2Within Ω f)

/-- The first-order Hölder norm. -/
noncomputable def c1HolderNorm {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : ℝ :=
  c1Norm Ω f + holderSeminorm Ω θ (dWithin Ω f)

/-- Continuous bounded Hölder values. -/
def HolderRegular {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : Prop :=
  ContinuousOn f (closure Ω) ∧ ValuesBounded Ω f ∧ HolderFinite Ω θ f

/-- First-order classical regularity with the finite suprema used by its norm. -/
def C1Regular {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) : Prop :=
  ContDiffOn ℝ 1 f (closure Ω) ∧ ValuesBounded Ω f ∧
    ValuesBounded Ω (dWithin Ω f)

/-- Second-order classical regularity with all required finite suprema. -/
def C2Regular {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (f : E n → Y) : Prop :=
  ContDiffOn ℝ 2 f (closure Ω) ∧ ValuesBounded Ω f ∧
    ValuesBounded Ω (dWithin Ω f) ∧ ValuesBounded Ω (d2Within Ω f)

/-- First derivatives with a finite Hölder seminorm. -/
def C1HolderRegular {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set (E n)) (θ : ℝ) (f : E n → Y) : Prop :=
  C1Regular Ω f ∧ HolderFinite Ω θ (dWithin Ω f)

/-- Coordinate basis vectors. -/
def basisVector {n : ℕ} (i : Fin n) : E n :=
  EuclideanSpace.single i (1 : ℝ)

/-- The gradient represented by the within derivative. -/
noncomputable def gradWithin {n : ℕ} (Ω : Set (E n)) (f : Scalar n)
    (x : E n) : E n :=
  ∑ i : Fin n, (dWithin Ω f x (basisVector i)) • basisVector i

/-- The trace of the second within derivative. -/
noncomputable def lapWithin {n : ℕ} (Ω : Set (E n)) (f : Scalar n)
    (x : E n) : ℝ :=
  ∑ i : Fin n, d2Within Ω f x (basisVector i) (basisVector i)

/-- The concrete value norm agrees with the existing Banach norm. -/
theorem supNorm_ambient {n : ℕ} (Ω : Set (E n)) (f : KFun Ω) :
    ValuesBounded Ω (ambient Ω f) ∧ supNorm Ω (ambient Ω f) = ‖f‖ := by
  sorry

/-- Within and ambient first derivatives agree at interior points. -/
theorem dWithin_eq_fderiv {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (f : Scalar n) {x : E n} (hx : x ∈ Ω) :
    dWithin Ω f x = fderiv ℝ f x := by
  sorry

/-- The within Laplacian agrees with the ordinary interior Laplacian. -/
theorem lapWithin_eq_laplacian {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : Scalar n}
    (hf : C2Regular Ω f) {x : E n} (hx : x ∈ Ω) :
    lapWithin Ω f x = Δ f x := by
  sorry

/-- Both within derivatives are independent of exterior values. -/
theorem within_jets_congr {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f g : Scalar n}
    (hfg : EqOn f g (closure Ω)) :
    EqOn (dWithin Ω f) (dWithin Ω g) (closure Ω) ∧
      EqOn (d2Within Ω f) (d2Within Ω g) (closure Ω) := by
  sorry

end

end ShenWork.HigherDim.Existence
