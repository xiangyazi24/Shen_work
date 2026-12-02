import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Resolvent

/-!
# Concrete signal, drift, reaction, and their positive-band bounds

This file contains N01--N03. The positive part makes the signal input a total
continuous map. It agrees with the prescribed power on every positive slice.
The final forcing is a genuine bounded continuous map whenever its explicit
continuity and boundedness guard holds, and is zero otherwise.
-/

open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- Membership in a closed value band. -/
def InValueBand (l r : ℝ) (f : KFun Ω) : Prop :=
  ∀ x : ↥(closure Ω), l ≤ f x ∧ f x ≤ r

/-- The continuous positive-part power has relatively continuous values. -/
theorem positivePartPower_continuous {γ : ℝ} (hγ : 0 < γ) (f : KFun Ω) :
    ContinuousOn (fun x => (max (ambient Ω f x) 0) ^ γ) (closure Ω) := by
  sorry

/-- The continuous positive-part power is bounded. -/
theorem positivePartPower_bounded {γ : ℝ} (hγ : 0 < γ) (f : KFun Ω) :
    ∃ C : ℝ, ∀ x ∈ closure Ω, |(max (ambient Ω f x) 0) ^ γ| ≤ C := by
  sorry

/-- A total continuous power input, agreeing with the ordinary power for positive data. -/
noncomputable def positivePartPower (γ : ℝ) (hγ : 0 < γ) (f : KFun Ω) : KFun Ω :=
  ofAmbient Ω (fun x => (max (ambient Ω f x) 0) ^ γ)
    (positivePartPower_continuous hγ f) (positivePartPower_bounded hγ f)

/-- The signal computed from the heat resolvent. -/
noncomputable def signalValue (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) : KFun Ω :=
  P.ν • resolventValue H P.μ (positivePartPower P.γ P.γ_pos f)

/-- The expanded drift coefficient, represented using within gradients. -/
noncomputable def driftValue (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (x : E n) : E n :=
  (-P.χ * P.m * ambient Ω f x ^ (P.m - 1) *
    (1 + ambient Ω (signalValue H P f) x) ^ (-P.β)) •
      gradWithin Ω (ambient Ω (signalValue H P f)) x

/-- The expanded zeroth-order reaction coefficient. -/
noncomputable def reactionValue (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (x : E n) : ℝ :=
  -P.χ * ambient Ω f x ^ P.m *
    ((1 + ambient Ω (signalValue H P f) x) ^ (-P.β) *
      (P.μ * ambient Ω (signalValue H P f) x - P.ν * ambient Ω f x ^ P.γ) -
     P.β * (1 + ambient Ω (signalValue H P f) x) ^ (-P.β - 1) *
       ‖gradWithin Ω (ambient Ω (signalValue H P f)) x‖ ^ 2) +
    ambient Ω f x * (P.a - P.b * ambient Ω f x ^ P.α)

/-- The expanded forcing as an ambient scalar formula. -/
noncomputable def rawNonlinearForcing (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (x : E n) : ℝ :=
  inner ℝ (driftValue H P f x) (gradWithin Ω (ambient Ω f) x) +
    reactionValue H P f x

/-- The positive first-order slices on which the nonlinear equation is used. -/
def PositiveC1Slice (f : KFun Ω) : Prop :=
  C1Regular Ω (ambient Ω f) ∧ ∀ x : ↥(closure Ω), 0 < f x

/-- The concrete guard needed to represent the raw forcing in the value Banach space. -/
def ForcingRepresentable (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) : Prop :=
  ContinuousOn (rawNonlinearForcing H P f) (closure Ω) ∧
    ∃ C : ℝ, ∀ x ∈ closure Ω, |rawNonlinearForcing H P f x| ≤ C

/-- The total forcing map; the guard always holds on positive first-order slices. -/
noncomputable def nonlinearForcing (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) : KFun Ω := by
  classical
  exact if hf : ForcingRepresentable H P f then
    ofAmbient Ω (rawNonlinearForcing H P f) hf.1 hf.2 else 0

/-- Positive first-order slices satisfy the forcing representation guard. -/
theorem forcing_representable (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {f : KFun Ω} (hf : PositiveC1Slice f) :
    ForcingRepresentable H P f := by
  sorry

/-- The forcing map equals the displayed formula throughout the actual positive class. -/
theorem nonlinearForcing_apply (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {f : KFun Ω} (hf : PositiveC1Slice f) (x : ↥(closure Ω)) :
    nonlinearForcing H P f x = rawNonlinearForcing H P f x := by
  sorry

/-- N01: every required real power has bounded derivatives on a compact positive band. -/
theorem power_bounds_on_positive_band {δ M : ℝ}
    (hδ : 0 < δ) (hδM : δ ≤ M) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (δ / 2) (2 * M),
      ContDiffAt ℝ ∞ (fun r : ℝ => r ^ q) s ∧
      |s ^ q| + |deriv (fun r : ℝ => r ^ q) s| +
        |deriv (deriv (fun r : ℝ => r ^ q)) s| ≤ C := by
  sorry

/-- N01: the signal is nonnegative and uniformly bounded on a positive value band. -/
theorem signal_band_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f g : KFun Ω,
      InValueBand (δ / 2) (2 * M) f →
      InValueBand (δ / 2) (2 * M) g →
      (∀ x : ↥(closure Ω), 0 ≤ signalValue H P f x ∧
        signalValue H P f x ≤ P.ν / P.μ * (2 * M) ^ P.γ) ∧
      C1Regular Ω (ambient Ω (signalValue H P f)) ∧
      c1Norm Ω (ambient Ω (signalValue H P f - signalValue H P g)) ≤
        L * ‖f - g‖ := by
  sorry

/-- N02: the four constants controlling coefficients on one positive band. -/
structure CoefficientBounds (H : NeumannHeat Ω φ) (P : Parameters) (δ M : ℝ) where
  /-- Drift size bound. -/
  B0 : ℝ
  /-- Reaction size bound. -/
  C0 : ℝ
  /-- Drift Lipschitz constant. -/
  LB : ℝ
  /-- Reaction Lipschitz constant. -/
  LC : ℝ
  /-- All four constants are nonnegative. -/
  nonneg : 0 ≤ B0 ∧ 0 ≤ C0 ∧ 0 ≤ LB ∧ 0 ≤ LC
  /-- The coefficient value bounds use no derivatives of the input. -/
  bounds : ∀ f : KFun Ω, InValueBand (δ / 2) (2 * M) f →
    ValuesBounded Ω (driftValue H P f) ∧
    ValuesBounded Ω (reactionValue H P f) ∧
    supNorm Ω (driftValue H P f) ≤ B0 ∧
    supNorm Ω (reactionValue H P f) ≤ C0
  /-- The coefficient difference bounds use only the input value norm. -/
  differences : ∀ f g : KFun Ω,
    InValueBand (δ / 2) (2 * M) f → InValueBand (δ / 2) (2 * M) g →
    supNorm Ω (fun x => driftValue H P f x - driftValue H P g x) ≤
      LB * ‖f - g‖ ∧
    supNorm Ω (fun x => reactionValue H P f x - reactionValue H P g x) ≤
      LC * ‖f - g‖

/-- N02: finite coefficient constants exist before the initial profile is chosen. -/
theorem exists_coefficient_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    Nonempty (CoefficientBounds H P δ M) := by
  sorry

/-- N03: the flux expansion is the exact nonlinear forcing in the interior. -/
theorem nonlinear_flux_expansion (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {f : KFun Ω} (hf : PositiveC1Slice f)
    (hv : IsSignal Ω φ P (ambient Ω f) (ambient Ω (signalValue H P f)))
    {x : E n} (hx : x ∈ Ω) :
    -P.χ * divergence
      (fun y => ambient Ω f y ^ P.m •
        signalField P (ambient Ω (signalValue H P f)) y) x +
      ambient Ω f x * (P.a - P.b * ambient Ω f x ^ P.α) =
        rawNonlinearForcing H P f x := by
  sorry

end

end ShenWork.HigherDim.Existence
