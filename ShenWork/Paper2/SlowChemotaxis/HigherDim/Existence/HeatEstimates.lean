import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.HeatOperator

/-!
# Quantitative Neumann heat estimates

H03. The estimates are proved first for the explicit construction and then
transported to any NeumannHeat by uniqueness.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

/-- H03: first and second derivatives, and the actual time derivative. -/
theorem heat_basic_estimates
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 1, ∀ f,
      c1Norm Ω (ambient Ω (H.op t f)) ≤
        C * t ^ (-(1 / 2 : ℝ)) * ‖f‖ ∧
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ ≤
        C * t ^ (-1 : ℝ) * ‖f‖ := by
  sorry

/-- H03: interpolation gives the integrable C to C¹,θ smoothing rate. -/
theorem heat_first_holder_estimate
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 1, ∀ f,
      HolderFinite Ω θ (dWithin Ω (ambient Ω (H.op t f))) ∧
      c1HolderNorm Ω θ (ambient Ω (H.op t f)) ≤
        C * t ^ (-(1 + θ) / 2) * ‖f‖ := by
  sorry

/-- H03: Hölder cancellation makes the second-derivative singularity integrable. -/
theorem heat_holder_second_estimate
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 1, ∀ f,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ ≤
        C * t ^ (-1 + θ / 2) * holderNorm Ω θ (ambient Ω f) := by
  sorry

/-- H03: after one unit of time, the required smoothing norms are uniformly bounded. -/
theorem heat_large_time_estimates
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 1 ≤ t → ∀ f,
      HolderFinite Ω θ (dWithin Ω (ambient Ω (H.op t f))) ∧
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ +
        c1HolderNorm Ω θ (ambient Ω (H.op t f)) ≤ C * ‖f‖ := by
  sorry

end ShenWork.HigherDim.Existence
