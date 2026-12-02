import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Picard

/-!
# Positive mild solutions, their classical bootstrap, and uniqueness

This file contains N08--N11. It supplies the public mild-class interface
used by maximal continuation. Classicality is proved in two stages:
first spatial first-derivative Hölder bounds, then continuous quarter-Hölder
forcing and the integrable second-derivative heat estimate.
-/

open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- N08: Banach's theorem gives a fixed point in the concrete complete ball. -/
theorem picard_fixed_point (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {τ δ M CH : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    (hCH : HeatGradientBound H CH) (C : CoefficientBounds H P δ M)
    (hsmall : selfMapSize CH C τ ≤ δ / 2)
    (hcontract : contractionSize CH C τ ≤ 1 / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) :
    ∃ w : PositiveBall c f δ,
      Function.IsFixedPt
        (picardMap hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hf hc) w := by
  sorry

/-- N08: a common positive lifespan exists for every profile in the same value band. -/
theorem exists_positive_mild (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ f : KFun Ω, InValueBand δ M f →
        ∃ U : ℝ → KFun Ω, IsMildSolution H P τ f U ∧
          ∀ t ∈ Ico 0 τ, InValueBand (δ / 2) (2 * M) (U t) := by
  sorry

/-- N09a: bounded forcing first gives uniform half-Hölder first derivative traces. -/
theorem mild_first_holder (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a < b) (hbT : b < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b,
      C1HolderRegular Ω (1 / 2) (ambient Ω (U t)) ∧
      C1HolderRegular Ω (1 / 2) (ambient Ω (signalValue H P (U t))) ∧
      c1HolderNorm Ω (1 / 2) (ambient Ω (U t)) +
        c1HolderNorm Ω (1 / 2) (ambient Ω (signalValue H P (U t))) ≤ B := by
  sorry

/-- N09b: exponent lowering gives continuity of the forcing in quarter-Hölder norm. -/
theorem mild_forcing_holder (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a < b) (hbT : b < T) :
    HolderTimeContinuous Ω (1 / 4) (Icc a b)
      (fun t => nonlinearForcing H P (U t)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b,
        HolderRegular Ω (1 / 2) (ambient Ω (nonlinearForcing H P (U t))) ∧
        holderNorm Ω (1 / 2) (ambient Ω (nonlinearForcing H P (U t))) ≤ B := by
  sorry

/-- The precise positive-time classical properties obtained from the mild identity. -/
structure MildClassicalRegularity (H : NeumannHeat Ω φ) (P : Parameters)
    (T : ℝ) (U : ℝ → KFun Ω) : Prop where
  /-- Spatial second derivatives are continuous in the concrete second-order norm. -/
  spatial : C2TimeContinuous Ω (Ioo 0 T) U
  /-- The value-space derivative exists at every positive interior time. -/
  differentiable : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ U t
  /-- The value-space time derivative is continuous at positive times. -/
  derivative_continuous : ContinuousOn (deriv U) (Ioo 0 T)
  /-- The density has its required homogeneous Neumann trace. -/
  neumann : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (ambient Ω (U t))
  /-- The signal is continuous in the concrete second-order norm. -/
  signal_spatial :
    C2TimeContinuous Ω (Ioo 0 T) (fun t => signalValue H P (U t))
  /-- The signal solves the elliptic equation with the prescribed source. -/
  signal : ∀ t ∈ Ioo 0 T,
    IsSignal Ω φ P (ambient Ω (U t)) (ambient Ω (signalValue H P (U t)))
  /-- The expanded parabolic equation holds with the continuous derivative traces. -/
  equation : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω,
    ambient Ω (deriv U t) x =
      lapWithin Ω (ambient Ω (U t)) x + rawNonlinearForcing H P (U t) x

/-- N09c: the second Duhamel pass gives classicality, including the boundary traces. -/
theorem mild_classical (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) :
    MildClassicalRegularity H P T U := by
  sorry

/-- N10: forget the mild structure and recover the supplied ambient classical predicate. -/
theorem mild_to_isSolution (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U) :
    IsSolution Ω φ P T (ambient Ω f)
      (fun t => ambient Ω (U t))
      (fun t => ambient Ω (signalValue H P (U t))) := by
  sorry

/-- N11: constructed positive mild solutions agree on every common time. -/
theorem mild_unique (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U W : ℝ → KFun Ω}
    (hT : 0 < T) (hS : 0 < S)
    (hU : IsMildSolution H P T f U) (hW : IsMildSolution H P S f W) :
    ∀ t ∈ Ico 0 (min T S), U t = W t := by
  sorry

end

end ShenWork.HigherDim.Existence
