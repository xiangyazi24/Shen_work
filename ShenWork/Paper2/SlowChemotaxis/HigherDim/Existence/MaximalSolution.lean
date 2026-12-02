import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.MildContinuation

/-!
# Endpoint escape and the exported maximal-continuation type

M04--M05. The internal construction is maximal in the positive mild class.
The exported carrier retains exactly the existing classical solution
predicate and the requested finite-horizon alternative.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- Arbitrarily large values occur arbitrarily close to the finite terminal time. -/
def UnboundedNear (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  ∀ K : ℝ, ∀ s ∈ Ico 0 T,
    ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, K < u t x

/-- Values fall below every positive threshold arbitrarily close to the terminal time.
The predicate does not assert positivity; `IsSolution.pos` supplies it. -/
def ArbitrarilySmallNear (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ s ∈ Ico 0 T,
    ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, u t x < δ

/-- The exact upper-blowup or lower-floor-loss alternative requested for IsSolution. -/
def EndpointAlternative (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  UnboundedNear Ω T u ∨ ArbitrarilySmallNear Ω T u

/-- Every compact positive range band is eventually left by every terminal-time slice. -/
def EscapesPositiveBands (Ω : Set (E n)) (T : ℝ) (u : ℝ → Scalar n) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ s ∈ Ico 0 T,
    ∀ t ∈ Ioo s T, ¬ ∀ x ∈ closure Ω, δ ≤ u t x ∧ u t x ≤ M

/-- The infimum of a continuous slice on the closure. -/
def valueMin (Ω : Set (E n)) (f : KFun Ω) : ℝ :=
  sInf (Set.range (fun x : ↥(closure Ω) => f x))

/-- For a positive slice, this is maximum value plus reciprocal minimum value. -/
def escapeSize (Ω : Set (E n)) (f : KFun Ω) : ℝ :=
  ‖f‖ + (valueMin Ω f)⁻¹

/-- Positive continuous slices on the compact nonempty closure have positive minima. -/
theorem valueMin_pos (hΩ : IsSmoothBoundedDomain Ω φ)
    (f : KFun Ω) (hf : ∀ x, 0 < f x) :
    0 < valueMin Ω f ∧
      ∃ x : ↥(closure Ω), f x = valueMin Ω f := by
  sorry

/-- M04: a finite maximal mild horizon forces eventual escape from every positive band. -/
theorem finite_mild_escapes_bands
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hmax : ∀ S, T < S →
      ¬ ∃ V : ℝ → KFun Ω, IsMildSolution H P S f V) :
    EscapesPositiveBands Ω T (fun t => ambient Ω (U t)) := by
  sorry

/-- The band formulation implies the precise combined escape limit in the route. -/
theorem escapeSize_tendsto_atTop
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {T : ℝ} (hT : 0 < T) (U : ℝ → KFun Ω)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < U t x)
    (hescape : EscapesPositiveBands Ω T (fun t => ambient Ω (U t))) :
    Tendsto (fun t => escapeSize Ω (U t)) (𝓝[<] T) atTop := by
  sorry

/-- M04 in the literal maximum-plus-reciprocal-minimum formulation. -/
theorem finite_mild_escape_limit
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hmax : ∀ S, T < S →
      ¬ ∃ V : ℝ → KFun Ω, IsMildSolution H P S f V) :
    Tendsto (fun t => escapeSize Ω (U t)) (𝓝[<] T) atTop := by
  sorry

/-- Eventual escape from every positive band implies the requested endpoint disjunction. -/
theorem endpointAlternative_of_band_escape
    {T : ℝ} (hT : 0 < T) {u : ℝ → Scalar n}
    (hescape : EscapesPositiveBands Ω T u) :
    EndpointAlternative Ω T u := by
  sorry

/-- A maximal-continuation branch using the domain's actual defining normal. -/
inductive MaximalSolution (Ω : Set (E n)) (φ : Scalar n)
    (P : Parameters) (u₀ : Scalar n) : Type where
  /-- A finite positive lifetime together with its terminal-time alternative. -/
  | finite (Tmax : ℝ) (u v : ℝ → Scalar n)
      (Tmax_pos : 0 < Tmax)
      (solution : IsSolution Ω φ P Tmax u₀ u v)
      (alternative : EndpointAlternative Ω Tmax u)
  /-- One coherent pair that is a classical solution on every finite positive horizon. -/
  | global (u v : ℝ → Scalar n)
      (solution : ∀ T : ℝ, 0 < T → IsSolution Ω φ P T u₀ u v)

/-- M05: export the coherent mild construction using an already constructed heat operator. -/
theorem exists_maximal_solution_of_heat
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x) :
    Nonempty (MaximalSolution Ω φ P (ambient Ω f)) := by
  sorry

/-- Changing only the exterior values of the initial datum preserves IsSolution. -/
theorem solution_initial_congr {P : Parameters} {T : ℝ}
    {f g : Scalar n} {u v : ℝ → Scalar n}
    (hfg : EqOn f g (closure Ω)) (h : IsSolution Ω φ P T f u v) :
    IsSolution Ω φ P T g u v := by
  sorry

/-- The exported existence assertion depends only on the initial values on the closure. -/
theorem maximalSolution_initial_congr {P : Parameters} {f g : Scalar n}
    (hfg : EqOn f g (closure Ω)) :
    Nonempty (MaximalSolution Ω φ P f) ↔
      Nonempty (MaximalSolution Ω φ P g) := by
  sorry

/-- Every continuous initial datum bounded away from zero has a maximal positive branch. -/
theorem exists_maximal_solution
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) (u₀ : Scalar n)
    (hcont : ContinuousOn u₀ (closure Ω))
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω, δ ≤ u₀ x) :
    Nonempty (MaximalSolution Ω φ P u₀) := by
  sorry

end ShenWork.HigherDim.Existence
