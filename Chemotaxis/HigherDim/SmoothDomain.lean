/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib

/-!
# Smooth bounded domains and the Neumann condition

A bounded connected domain `Ω = {φ < 0}` in `ℝⁿ` with a smooth defining function `φ` whose
gradient does not vanish where `φ = 0`, and the homogeneous Neumann condition, stated with the
derivative within the closure in the direction `∇φ`.
-/

open MeasureTheory Set Filter Topology Laplacian
open scoped ContDiff

namespace Chemotaxis.HigherDim

/-- A bounded connected domain `Ω ⊆ ℝⁿ` with `C^∞` boundary, presented by a global
`C^∞` defining function `φ`: `Ω = {φ < 0}` and `∇φ ≠ 0` on `{φ = 0}`. -/
structure IsSmoothBoundedDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  isConnected : IsConnected Ω
  smooth : ContDiff ℝ ∞ φ
  eq_sublevel : Ω = {x | φ x < 0}
  gradient_ne_zero : ∀ x, φ x = 0 → gradient φ x ≠ 0

/-- The homogeneous Neumann condition `∇u · ∇φ = 0` on `∂Ω`, with the derivative of `u` taken
within `Ω̄`. -/
def NeumannBC {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ frontier Ω, fderivWithin ℝ u (closure Ω) x (gradient φ x) = 0

end Chemotaxis.HigherDim
