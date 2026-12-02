import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.JetEstimates
import ShenWork.Paper2.SlowChemotaxis.HigherDim.UpperBound

/-!
# Classical Neumann heat comparison

This file contains G09. Time derivatives are required only at interior
times; continuity passes the resulting inequalities to the terminal
time. This avoids imposing an unnecessary two-sided derivative at the
terminal endpoint.
-/

open Set Filter Topology
open Laplacian
open scoped ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ}

/-- Regularity used in the classical comparison theorem on a closed time slab. -/
structure HeatPathRegular (Ω : Set (E n)) (T : ℝ)
    (u : ℝ → Scalar n) : Prop where
  /-- Joint continuity includes both temporal endpoints. -/
  joint_continuous :
    ContinuousOn (fun q : ℝ × E n => u q.1 q.2)
      (Icc 0 T ×ˢ closure Ω)
  /-- Every positive interior time slice has two spatial derivative traces. -/
  spatial :
    ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (u t) (closure Ω)
  /-- Time derivatives exist at positive interior times. -/
  time_differentiable :
    ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω,
      DifferentiableAt ℝ (fun s => u s x) t
  /-- The time derivative is jointly continuous away from the initial corner. -/
  time_continuous :
    ContinuousOn
      (fun q : ℝ × E n => deriv (fun s => u s q.2) q.1)
      (Ioo 0 T ×ˢ closure Ω)

/-- The non-strict homogeneous Neumann heat comparison principle. -/
theorem heat_comparison {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {T M : ℝ} (hT : 0 ≤ T) {u : ℝ → Scalar n}
    (hu : HeatPathRegular Ω T u)
    (hinit : ∀ x ∈ closure Ω, u 0 x ≤ M)
    (hbc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => u s x) t - Δ (u t) x ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x ≤ M := by
  sorry

/-- Ordered initial data remain ordered for classical Neumann heat solutions. -/
theorem heat_order {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → Scalar n}
    (hu : HeatPathRegular Ω T u) (hv : HeatPathRegular Ω T v)
    (hinit : ∀ x ∈ closure Ω, u 0 x ≤ v 0 x)
    (hubc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t))
    (hvbc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (v t))
    (hupde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => u s x) t = Δ (u t) x)
    (hvpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => v s x) t = Δ (v t) x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x ≤ v t x := by
  sorry

/-- Classical Neumann heat evolutions with equal initial data agree on the closure. -/
theorem heat_unique {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → Scalar n}
    (hu : HeatPathRegular Ω T u) (hv : HeatPathRegular Ω T v)
    (hinit : ∀ x ∈ closure Ω, u 0 x = v 0 x)
    (hubc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t))
    (hvbc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (v t))
    (hupde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => u s x) t = Δ (u t) x)
    (hvpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => v s x) t = Δ (v t) x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x = v t x := by
  sorry

end

end ShenWork.HigherDim.Existence
