import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.MildClass

/-!
# Weighted trajectories as a closed graph in a genuine Banach product

This file contains N04--N05. The ambient product uses the maximum norm.
Its first component is the continuous value path, and its second component
is the bounded continuous path of square-root-time weighted derivative traces.
-/

open Set Filter Topology
open scoped ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {τ : ℝ}

/-- Bounded continuous derivative traces on the closure. -/
abbrev KDerivative (Ω : Set (E n)) :=
  BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)

/-- The Banach product containing a value path and a weighted derivative path. -/
abbrev WeightedRaw (Ω : Set (E n)) (τ : ℝ) :=
  BoundedContinuousFunction (↥(Icc (0 : ℝ) τ)) (KFun Ω) ×
    BoundedContinuousFunction (↥(Ioc (0 : ℝ) τ)) (KDerivative Ω)

/-- The derivative graph relation between the two product components. -/
def WeightedCompatible (Ω : Set (E n)) (τ : ℝ) (p : WeightedRaw Ω τ) : Prop :=
  ∀ t : ↥(Ioc (0 : ℝ) τ), ∀ x : ↥(closure Ω),
    HasFDerivWithinAt
      (ambient Ω (p.1 ⟨(t : ℝ), le_of_lt t.property.1, t.property.2⟩))
      ((Real.sqrt (t : ℝ))⁻¹ • p.2 t x) (closure Ω) x

/-- The actual weighted trajectory space, with its inherited product metric. -/
abbrev WeightedSpace (Ω : Set (E n)) (τ : ℝ) :=
  {p : WeightedRaw Ω τ // WeightedCompatible Ω τ p}

/-- Evaluate a weighted trajectory inside its closed time interval; use zero outside. -/
noncomputable def weightedEval (w : WeightedSpace Ω τ) (t : ℝ) : KFun Ω := by
  classical
  exact if ht : t ∈ Icc (0 : ℝ) τ then w.val.1 ⟨t, ht⟩ else 0

/-- N04: the compatible derivative graph is closed in the Banach product. -/
theorem weighted_graph_closed (hΩ : IsSmoothBoundedDomain Ω φ) (τ : ℝ) :
    IsClosed {p : WeightedRaw Ω τ | WeightedCompatible Ω τ p} := by
  sorry

/-- N04: completeness is a theorem about the inherited metric, not a fabricated norm. -/
theorem weighted_complete (hΩ : IsSmoothBoundedDomain Ω φ) (τ : ℝ) :
    CompleteSpace (WeightedSpace Ω τ) := by
  sorry

/-- Weighted graph elements give continuous value paths and continuous first jets. -/
theorem weighted_regular (hΩ : IsSmoothBoundedDomain Ω φ)
    (w : WeightedSpace Ω τ) :
    ContinuousOn (weightedEval w) (Icc 0 τ) ∧
      C1TimeContinuous Ω (Ioc 0 τ) (weightedEval w) := by
  sorry

/-- The product distance controls both differences used in the weighted fixed point. -/
theorem weighted_distance_estimates (hΩ : IsSmoothBoundedDomain Ω φ)
    (w z : WeightedSpace Ω τ) :
    (∀ t ∈ Icc 0 τ, ‖weightedEval w t - weightedEval z t‖ ≤ dist w z) ∧
    (∀ t ∈ Ioc 0 τ,
      Real.sqrt t *
        supNorm Ω (dWithin Ω (ambient Ω (weightedEval w t - weightedEval z t))) ≤
          dist w z) := by
  sorry

/-- Each weighted graph element has the required bounded weighted first derivative. -/
theorem weighted_derivative_bound (hΩ : IsSmoothBoundedDomain Ω φ)
    (w : WeightedSpace Ω τ) :
    ∀ t ∈ Ioc 0 τ,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (weightedEval w t))) ≤
        ‖w.val.2‖ := by
  sorry

/-- A chosen heat gradient constant, with its exact quantifier order. -/
def HeatGradientBound (H : NeumannHeat Ω φ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : KFun Ω,
    supNorm Ω (dWithin Ω (ambient Ω (H.op t f))) ≤
      C * t ^ (-(1 / 2 : ℝ)) * ‖f‖

/-- A heat gradient constant exists independently of any initial datum. -/
theorem exists_heat_gradient_constant (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) :
    ∃ C : ℝ, HeatGradientBound H C := by
  sorry

/-- The equality that specifies a heat orbit as a weighted trajectory. -/
def IsHeatCenter (H : NeumannHeat Ω φ) (f : KFun Ω)
    (c : WeightedSpace Ω τ) : Prop :=
  ∀ t ∈ Icc 0 τ, weightedEval c t = H.op t f

/-- Heat orbits have actual representatives in the complete weighted space. -/
theorem exists_heat_center (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (f : KFun Ω) :
    ∃ c : WeightedSpace Ω τ, IsHeatCenter H f c := by
  sorry

/-- The closed affine ball with the prescribed initial value. -/
def positiveBall (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :
    Set (WeightedSpace Ω τ) :=
  {w | weightedEval w 0 = f ∧ dist w c ≤ δ / 2}

/-- The metric subtype on which the nonlinear contraction acts. -/
abbrev PositiveBall (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :=
  ↥(positiveBall c f δ)

/-- N05: the positive ball is closed in the weighted space. -/
theorem positive_ball_closed (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :
    IsClosed (positiveBall c f δ) := by
  sorry

/-- N05: the positive ball is complete in the inherited metric. -/
theorem positive_ball_complete (hΩ : IsSmoothBoundedDomain Ω φ)
    (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :
    CompleteSpace (PositiveBall c f δ) := by
  sorry

/-- N05: the heat center belongs to the ball, so it is nonempty. -/
theorem positive_ball_nonempty (H : NeumannHeat Ω φ)
    {f : KFun Ω} {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (PositiveBall c f δ) := by
  sorry

/-- N05: every ball element has the common positive band and weighted gradient budget. -/
theorem positive_ball_bounds
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {CH δ M : ℝ} (hCH : HeatGradientBound H CH)
    (hδ : 0 < δ) (hδM : δ ≤ M) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    (∀ t ∈ Icc 0 τ, InValueBand (δ / 2) (2 * M) (weightedEval w.val t)) ∧
    (∀ t ∈ Ioc 0 τ,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (weightedEval w.val t))) ≤
        CH * M + δ / 2) := by
  sorry

end

end ShenWork.HigherDim.Existence
