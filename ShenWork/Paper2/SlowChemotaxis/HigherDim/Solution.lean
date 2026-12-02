/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.SmoothDomain

/-!
# Positive classical solutions of a parabolic–elliptic chemotaxis system

The system is
`u_t = Δu - χ div(u^m (1+v)^(-β) ∇v) + u (a - b u^α)`, `0 = Δv - μ v + ν u^γ`
on a smooth bounded domain, with Neumann conditions for `u` and `v` and `0 < m < 1`
(Chen, Ruau and Shen, J. Differential Equations 476 (2026), 114477).
This file defines its positive classical solutions on a time interval `[0, T)`.
-/

open MeasureTheory Set Filter Topology Laplacian

namespace ShenWork.HigherDim

/-- The parameters of the chemotaxis system and their sign conditions. -/
structure Parameters where
  /-- The chemotactic sensitivity. -/
  χ : ℝ
  /-- The exponent of the density in the chemotactic flux. -/
  m : ℝ
  /-- The exponent of the logistic damping. -/
  α : ℝ
  /-- The decay exponent of the sensitivity function. -/
  β : ℝ
  /-- The exponent of the density in the signal production. -/
  γ : ℝ
  /-- The decay rate of the signal. -/
  μ : ℝ
  /-- The production rate of the signal. -/
  ν : ℝ
  /-- The logistic growth rate. -/
  a : ℝ
  /-- The logistic damping rate. -/
  b : ℝ
  χ_pos : 0 < χ
  m_pos : 0 < m
  m_lt_one : m < 1
  α_pos : 0 < α
  β_nonneg : 0 ≤ β
  γ_pos : 0 < γ
  μ_pos : 0 < μ
  ν_pos : 0 < ν
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b

variable {n : ℕ}

/-- The divergence of a vector field on Euclidean space. -/
noncomputable def divergence (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))) i

/-- The field `(1+v)^(-β) ∇v`. -/
noncomputable def signalField (P : Parameters) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 + v x) ^ (-P.β) • gradient v x

/-- The divergence of `(1+v)^(-β) ∇v`, with `Δv` replaced by `μ v - ν u^γ`. -/
noncomputable def signalDivergence (P : Parameters) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + v x) ^ (-P.β) * (P.μ * v x - P.ν * u x ^ P.γ)
    - P.β * (1 + v x) ^ (-P.β - 1) * ‖gradient v x‖ ^ 2

/-- `v` is a classical Neumann solution of `0 = Δv - μ v + ν u^γ`. -/
structure IsSignal (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Parameters) (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 v (closure Ω)
  neumann : NeumannBC Ω φ v
  equation : ∀ x ∈ Ω, 0 = Δ v x - P.μ * v x + P.ν * u x ^ P.γ

/-- `(u, v)` is a positive classical solution on `[0, T)` with initial value `u₀`. -/
structure IsSolution (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Parameters) (T : ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
    (Ico 0 T ×ˢ closure Ω)
  initial : ∀ x ∈ closure Ω, u 0 x = u₀ x
  pos : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 < u t x
  contDiffOn : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (u t) (closure Ω)
  differentiableAt : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω, DifferentiableAt ℝ (fun s => u s x) t
  continuousOn_deriv : ContinuousOn
    (fun q : ℝ × EuclideanSpace ℝ (Fin n) => deriv (fun s => u s q.2) q.1)
    (Ioo 0 T ×ˢ closure Ω)
  neumann : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t)
  signal : ∀ t ∈ Ioo 0 T, IsSignal Ω φ P (u t) (v t)
  equation : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
    deriv (fun s => u s x) t = Δ (u t) x
      - P.χ * divergence (fun y => u t y ^ P.m • signalField P (v t) y) x
      + u t x * (P.a - P.b * u t x ^ P.α)

/-- A solution on `[0, T)` is a solution on every shorter interval `[0, S)`. -/
theorem IsSolution.mono {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : Parameters} {S T : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsSolution Ω φ P T u₀ u v) (hST : S ≤ T) : IsSolution Ω φ P S u₀ u v where
  continuousOn := h.continuousOn.mono (prod_mono_left (Ico_subset_Ico_right hST))
  initial := h.initial
  pos t ht := h.pos t (Ico_subset_Ico_right hST ht)
  contDiffOn t ht := h.contDiffOn t (Ioo_subset_Ioo_right hST ht)
  differentiableAt t ht := h.differentiableAt t (Ioo_subset_Ioo_right hST ht)
  continuousOn_deriv :=
    h.continuousOn_deriv.mono (prod_mono_left (Ioo_subset_Ioo_right hST))
  neumann t ht := h.neumann t (Ioo_subset_Ioo_right hST ht)
  signal t ht := h.signal t (Ioo_subset_Ioo_right hST ht)
  equation t ht := h.equation t (Ioo_subset_Ioo_right hST ht)

end ShenWork.HigherDim
