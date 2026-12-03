import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.JetEstimates

/-!
# Regularity predicates and the Neumann heat interface

All functions are elements of KFun Ω; their spatial derivatives are taken
within closure Ω after applying ambient. Stronger time continuity is
expressed by real-valued norms, without admitting additional Banach instances.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ}

/-- The trace of the second within derivative on the closure. -/
def heatLaplacian (Ω : Set (E n)) (f : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n,
    d2Within Ω f x (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))

/-- Continuity in the spatial C¹ norm on a time set. -/
def C1TimeContinuous (Ω : Set (E n)) (I : Set ℝ)
    (U : ℝ → KFun Ω) : Prop :=
  (∀ t ∈ I, C1Regular Ω (ambient Ω (U t))) ∧
    ∀ t ∈ I,
      Tendsto (fun s => c1Norm Ω (ambient Ω (U s - U t)))
        (𝓝[I] t) (𝓝 0)

/-- Continuity in the spatial C² norm on a time set. -/
def C2TimeContinuous (Ω : Set (E n)) (I : Set ℝ)
    (U : ℝ → KFun Ω) : Prop :=
  (∀ t ∈ I, C2Regular Ω (ambient Ω (U t))) ∧
    ∀ t ∈ I,
      Tendsto (fun s => c2Norm Ω (ambient Ω (U s - U t)))
        (𝓝[I] t) (𝓝 0)

/-- Continuity in a finite spatial Hölder norm on a time set. -/
def HolderTimeContinuous (Ω : Set (E n)) (θ : ℝ) (I : Set ℝ)
    (U : ℝ → KFun Ω) : Prop :=
  (∀ t ∈ I, HolderFinite Ω θ (ambient Ω (U t))) ∧
    ∀ t ∈ I,
      Tendsto (fun s => holderNorm Ω θ (ambient Ω (U s - U t)))
        (𝓝[I] t) (𝓝 0)

/-- Hölder norms of the images of the closed unit ball. -/
def holderOperatorValues (Ω : Set (E n)) (θ : ℝ)
    (A : KFun Ω →L[ℝ] KFun Ω) : Set ℝ :=
  {r | ∃ f : KFun Ω,
    ‖f‖ ≤ 1 ∧ r = holderNorm Ω θ (ambient Ω (A f))}

/-- Explicit finiteness of an operator with values in the Hölder class. -/
def HolderOperatorFinite (Ω : Set (E n)) (θ : ℝ)
    (A : KFun Ω →L[ℝ] KFun Ω) : Prop :=
  (∀ f, HolderFinite Ω θ (ambient Ω (A f))) ∧
    BddAbove (holderOperatorValues Ω θ A)

/-- The real-valued norm for an operator into the Hölder class. -/
def holderOperatorNorm (Ω : Set (E n)) (θ : ℝ)
    (A : KFun Ω →L[ℝ] KFun Ω) : ℝ :=
  sSup (insert 0 (holderOperatorValues Ω θ A))

/-- The concrete analytic properties of a Neumann heat family and its
positive-time operator derivative. -/
structure IsNeumannHeat (Ω : Set (E n)) (φ : E n → ℝ)
    (op dt : ℝ → KFun Ω →L[ℝ] KFun Ω) : Prop where
  /-- The initial operator is the identity. -/
  zero : op 0 = ContinuousLinearMap.id ℝ (KFun Ω)
  /-- The semigroup law for nonnegative times. -/
  add : ∀ s t, 0 ≤ s → 0 ≤ t → op (s + t) = (op s).comp (op t)
  /-- Strong continuity includes the initial time. -/
  continuous : ∀ f, ContinuousOn (fun t => op t f) (Ici 0)
  /-- Operator-norm continuity is required only at positive times. -/
  norm_continuous : ContinuousOn op (Ioi 0)
  /-- The positive-time derivative is operator-norm continuous. -/
  dt_continuous : ContinuousOn dt (Ioi 0)
  /-- Positive-time differentiability in operator norm. -/
  hasDeriv : ∀ t, 0 < t → HasDerivAt op (dt t) t
  /-- Spatial second derivatives are continuous in time away from zero. -/
  classical : ∀ f, C2TimeContinuous Ω (Ioi 0) (fun t => op t f)
  /-- The heat equation, including the continuous boundary trace. -/
  equation : ∀ t, 0 < t → ∀ f, ∀ x ∈ closure Ω,
    ambient Ω (dt t f) x = heatLaplacian Ω (ambient Ω (op t f)) x
  /-- The spatial derivative has zero normal component. -/
  neumann : ∀ t, 0 < t → ∀ f, NeumannBC Ω φ (ambient Ω (op t f))
  /-- Positivity for nonnegative initial data. -/
  positive : ∀ t, 0 ≤ t → ∀ f,
    (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ op t f x
  /-- Constants are preserved. -/
  constant : ∀ t, 0 ≤ t → op t (1 : KFun Ω) = 1
  /-- Sup-norm contraction. -/
  contractive : ∀ t, 0 ≤ t → ∀ f, ‖op t f‖ ≤ ‖f‖

/-- A Neumann heat operator, together with its concrete derivative and laws. -/
structure NeumannHeat (Ω : Set (E n)) (φ : E n → ℝ) where
  /-- The heat operators on the Banach space of continuous bounded functions. -/
  op : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- Their bounded operator derivative at positive times. -/
  dt : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- The heat, boundary, continuity and order properties. -/
  spec : IsNeumannHeat Ω φ op dt

end ShenWork.HigherDim.Existence
