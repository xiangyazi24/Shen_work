import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.MildSolution

/-!
# Restart, coherent union, and the maximal mild horizon

M01--M03. Maximality is constructed in the positive mild class.
The coherent union has an explicit choice definition; uniqueness makes
all choices agree on their common nonnegative time intervals.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- Translation of a Banach-valued trajectory in time. -/
def timeShift (s : ℝ) (U : ℝ → KFun Ω) : ℝ → KFun Ω :=
  fun t => U (s + t)

/-- Splice a restarted trajectory after a cut lying strictly inside the overlap. -/
def spliceAt (s r : ℝ) (U V : ℝ → KFun Ω) : ℝ → KFun Ω :=
  fun t => if t ≤ r then U t else V (t - s)

/-- Restriction to a shorter positive horizon preserves the strong mild class. -/
theorem mild_mono (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hS : 0 < S) (hST : S ≤ T) (hU : IsMildSolution H P T f U) :
    IsMildSolution H P S f U := by
  sorry

/-- M01: the exact Duhamel identity after a restart, before any use of classicality. -/
theorem mild_restart_identity
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T s : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T) :
    ∀ t ∈ Ico 0 (T - s),
      U (s + t) = H.op t (U s) +
        ∫ r in Ioc 0 t,
          H.op (t - r) (nonlinearForcing H P (U (s + r))) := by
  sorry

/-- M01: positive-time slices can be used as new initial data in the same mild class. -/
theorem mild_restart
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T s : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T) :
    IsMildSolution H P (T - s) (U s) (timeShift s U) := by
  sorry

/-- Splicing inside an overlap avoids a new differentiability corner. -/
theorem mild_splice
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r : ℝ} {f : KFun Ω} {U V : ℝ → KFun Ω}
    (hT : 0 < T) (hS : 0 < S)
    (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T)
    (hV : IsMildSolution H P S (U s) V)
    (hsr : s < r) (hrT : r < T) (hrS : r < s + S) :
    IsMildSolution H P (s + S) f (spliceAt s r U V) ∧
      ∀ t ∈ Ico 0 (min T (s + S)), spliceAt s r U V t = U t := by
  sorry

/-- Positive horizons attained by solutions in the constructed mild class. -/
def reachableHorizons (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) : Set ℝ :=
  {T | 0 < T ∧ ∃ U : ℝ → KFun Ω, IsMildSolution H P T f U}

/-- The candidate finite endpoint, used only when the reachable set is bounded above. -/
def finiteReachableHorizon (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) : ℝ :=
  sSup (reachableHorizons H P f)

/-- Choose a trajectory through each time if one reaches that time, and otherwise use f. -/
def coherentTrajectory (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) :
    ℝ → KFun Ω := by
  classical
  exact fun t =>
    if h : ∃ U : ℝ → KFun Ω, ∃ T : ℝ,
        0 < T ∧ t < T ∧ IsMildSolution H P T f U
    then (Classical.choose h) t
    else f

/-- A positive continuous datum has at least one reachable horizon. -/
theorem reachableHorizons_nonempty
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x) :
    (reachableHorizons H P f).Nonempty := by
  sorry

/-- Reachable positive horizons are closed under shortening. -/
theorem reachableHorizons_downward
    (H : NeumannHeat Ω φ) (P : Parameters) {f : KFun Ω} {S T : ℝ}
    (hT : T ∈ reachableHorizons H P f) (hS : 0 < S) (hST : S ≤ T) :
    S ∈ reachableHorizons H P f := by
  sorry

/-- Uniqueness identifies the coherent choice with every existing trajectory. -/
theorem coherentTrajectory_agrees
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U) :
    ∀ t ∈ Ico 0 T, coherentTrajectory H P f t = U t := by
  sorry

/-- The coherent union is mild on every reachable interval. -/
theorem coherentTrajectory_mild_at_reachable
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} (hT : T ∈ reachableHorizons H P f) :
    IsMildSolution H P T f (coherentTrajectory H P f) := by
  sorry

/-- A bounded reachable set has a strictly positive supremum. -/
theorem finiteReachableHorizon_pos
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (hb : BddAbove (reachableHorizons H P f)) :
    0 < finiteReachableHorizon H P f := by
  sorry

/-- Every time strictly below the finite supremum is crossed by a reachable horizon. -/
theorem finiteReachableHorizon_approx
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (hb : BddAbove (reachableHorizons H P f)) :
    ∀ s < finiteReachableHorizon H P f,
      ∃ T ∈ reachableHorizons H P f, s < T := by
  sorry

/-- M02: the coherent union is mild on the entire finite maximal interval. -/
theorem coherentTrajectory_mild_finite
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (hb : BddAbove (reachableHorizons H P f)) :
    IsMildSolution H P (finiteReachableHorizon H P f) f
      (coherentTrajectory H P f) := by
  sorry

/-- The finite supremum cannot be exceeded by another positive mild solution. -/
theorem finiteReachableHorizon_maximal
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hb : BddAbove (reachableHorizons H P f)) :
    ∀ T, 0 < T → finiteReachableHorizon H P f < T →
      ¬ ∃ U : ℝ → KFun Ω, IsMildSolution H P T f U := by
  sorry

/-- M02: an unbounded reachable set gives one coherent global mild trajectory. -/
theorem coherentTrajectory_mild_global
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hb : ¬ BddAbove (reachableHorizons H P f)) :
    ∀ T, 0 < T → IsMildSolution H P T f (coherentTrajectory H P f) := by
  sorry

/-- M03: a common range band gives a common restart lifetime, before the datum is chosen. -/
theorem uniform_restart
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ f : KFun Ω, (∀ x, δ ≤ f x ∧ f x ≤ M) →
        ∃ U : ℝ → KFun Ω, IsMildSolution H P τ f U := by
  sorry

/-- Uniform restart and overlap uniqueness extend any trajectory from a band-valued slice. -/
theorem extend_from_band
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (T : ℝ) (f : KFun Ω) (U : ℝ → KFun Ω),
        0 < T → IsMildSolution H P T f U →
        ∀ s ∈ Ico 0 T, (∀ x, δ ≤ U s x ∧ U s x ≤ M) →
          ∃ W : ℝ → KFun Ω,
            IsMildSolution H P (s + τ) f W ∧
              ∀ t ∈ Ico 0 (min T (s + τ)), W t = U t := by
  sorry

end ShenWork.HigherDim.Existence
