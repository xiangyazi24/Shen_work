import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Nonlinearity

/-!
# The constructed positive mild class

The class records the exact Duhamel identity, first-order continuity for
positive times, and the weighted gradient bound on each initial prefix.
It does not assume the second-order bootstrap or endpoint alternative.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- A positive mild solution on the half-open interval used by the final predicate. -/
structure IsMildSolution (H : NeumannHeat Ω φ) (P : Parameters)
    (T : ℝ) (f : KFun Ω) (U : ℝ → KFun Ω) : Prop where
  /-- The exact initial value. -/
  initial : U 0 = f
  /-- Value-space continuity includes the initial time. -/
  continuous : ContinuousOn U (Ico 0 T)
  /-- Strict positivity on the entire half-open interval. -/
  positive : ∀ t ∈ Ico 0 T, ∀ x : ↥(closure Ω), 0 < U t x
  /-- First-order regularity at positive times. -/
  c1 : ∀ t ∈ Ioo 0 T, C1Regular Ω (ambient Ω (U t))
  /-- Positive-time continuity in the concrete first-order norm. -/
  c1_continuous : ∀ t ∈ Ioo 0 T,
    Tendsto (fun s => c1Norm Ω (ambient Ω (U s - U t)))
      (𝓝[Ioo 0 T] t) (𝓝 0)
  /-- The initial gradient singularity is at most the heat scale on every prefix. -/
  weighted : ∀ S : ℝ, 0 < S → S < T →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 S,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (U t))) ≤ A
  /-- The exact value-space Duhamel equation. -/
  mild : ∀ t ∈ Ico 0 T,
    U t = H.op t f +
      ∫ s in Ioo (0 : ℝ) t, H.op (t - s) (nonlinearForcing H P (U s))

/-- Compact initial prefixes lie in a common positive value band. -/
theorem mild_prefix_band
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hS : 0 ≤ S) (hST : S < T) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ M ∧
      ∀ t ∈ Icc 0 S, InValueBand δ M (U t) := by
  sorry

/-- The nonlinear forcing is continuous on every compact positive-time slab. -/
theorem mild_forcing_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    ContinuousOn (fun t => nonlinearForcing H P (U t)) (Icc a b) := by
  sorry

/-- The forcing has the integrable weighted growth required by Duhamel slicing. -/
theorem mild_prefix_forcing_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hS : 0 < S) (hST : S < T) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ t ∈ Ioc 0 S, ‖nonlinearForcing H P (U t)‖ ≤ A * t ^ (-(1 / 2 : ℝ)) + B := by
  sorry

end

end ShenWork.HigherDim.Existence
