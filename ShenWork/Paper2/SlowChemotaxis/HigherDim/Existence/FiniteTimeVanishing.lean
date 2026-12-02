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
  change UnboundedNear Ω T u ∨ ArbitrarilySmallNear Ω T u at halt
  rcases halt with hunb | hsmall
  · exfalso
    obtain ⟨t, ht, x, hx, hlt⟩ := hunb M 0 ⟨le_rfl, hT⟩
    exact (not_le_of_gt hlt) (hbound t ⟨ht.1.le, ht.2⟩ x hx)
  · exact hsmall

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
  cases branch with
  | finite Tmax u v hT hsol halt =>
    obtain ⟨hcap, hbound⟩ := hlife Tmax u v hsol
    exact ⟨Tmax, u, v, hT, hsol, halt, rfl, hcap, hbound,
      smallNear_of_bounded_alternative hT halt hbound⟩
  | global u v hsol =>
    exfalso
    have hS : 0 < |τ| + 1 := by linarith only [abs_nonneg τ]
    have hcap := (hlife (|τ| + 1) u v (hsol (|τ| + 1) hS)).1
    linarith only [hcap, le_abs_self τ]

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
  obtain ⟨u₀, ε, τ, M, hu₀, hε, hlow, hbc, hτ, hlife⟩ :=
    ShenWork.HigherDim.no_solution_past hn hΩ P
  have hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω, δ ≤ u₀ x :=
    ⟨ε, hε, fun x _ => hlow x⟩
  have hne : Nonempty (MaximalSolution Ω φ P u₀) :=
    exists_maximal_solution hn hΩ P u₀ hu₀.continuous.continuousOn hpos
  refine ⟨u₀, ε, τ, M, hu₀, hε, hlow, hbc, hτ, hne, ?_⟩
  intro branch
  exact maximal_branch_finite_of_bounded_lifespan P u₀ hlife branch

end

end ShenWork.HigherDim.Existence
