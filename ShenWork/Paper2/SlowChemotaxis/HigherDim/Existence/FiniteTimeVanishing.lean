import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.MaximalSolution
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Vanishing

/-!
# Unconditional existence of data whose maximal branches vanish in finite time

The existing no_solution_past theorem supplies one datum with both the
lifespan cap and the uniform upper bound. Using that same datum excludes
global branches and the upper-blowup side of the continuation alternative.
-/

open Set Filter Topology
open scoped ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- A uniform upper bound removes the upper-blowup side of the alternative. -/
theorem smallNear_of_bounded_alternative
    {T M : ℝ} (hT : 0 < T) {u : ℝ → Scalar n}
    (halt : EndpointAlternative Ω T u)
    (hbound : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M) :
    ArbitrarilySmallNear Ω T u := by
  sorry

/-- A lifespan cap and upper bound force every exported branch to be finite and vanishing. -/
theorem maximal_branch_finite_of_bounded_lifespan
    (P : Parameters) (u₀ : Scalar n) {τ M : ℝ}
    (hlife : ∀ (T : ℝ) (u v : ℝ → Scalar n),
      IsSolution Ω φ P T u₀ u v →
        T ≤ τ ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M)
    (branch : MaximalSolution Ω φ P u₀) :
    ∃ (Tmax : ℝ) (u v : ℝ → Scalar n) (hT : 0 < Tmax)
      (hsol : IsSolution Ω φ P Tmax u₀ u v)
      (halt : EndpointAlternative Ω Tmax u),
      branch = .finite Tmax u v hT hsol halt ∧
        Tmax ≤ τ ∧
        (∀ t ∈ Ico 0 Tmax, ∀ x ∈ closure Ω, u t x ≤ M) ∧
        ArbitrarilySmallNear Ω Tmax u := by
  sorry

/-- There is a C² positive compatible datum with an existing maximal branch;
every branch is finite and takes arbitrarily small values near its terminal time. -/
theorem exists_datum_finite_time_vanishing
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (P : Parameters) :
    ∃ (u₀ : Scalar n) (ε τ M : ℝ),
      ContDiff ℝ 2 u₀ ∧ 0 < ε ∧ (∀ x, ε ≤ u₀ x) ∧
      NeumannBC Ω φ u₀ ∧ 0 < τ ∧
      Nonempty (MaximalSolution Ω φ P u₀) ∧
      ∀ branch : MaximalSolution Ω φ P u₀,
        ∃ (Tmax : ℝ) (u v : ℝ → Scalar n) (hT : 0 < Tmax)
          (hsol : IsSolution Ω φ P Tmax u₀ u v)
          (halt : EndpointAlternative Ω Tmax u),
          branch = .finite Tmax u v hT hsol halt ∧
            Tmax ≤ τ ∧
            (∀ t ∈ Ico 0 Tmax, ∀ x ∈ closure Ω, u t x ≤ M) ∧
            ∀ δ > 0, ∀ s ∈ Ico 0 Tmax,
              ∃ t ∈ Ioo s Tmax, ∃ x ∈ closure Ω, u t x < δ := by
  sorry

end

end ShenWork.HigherDim.Existence
