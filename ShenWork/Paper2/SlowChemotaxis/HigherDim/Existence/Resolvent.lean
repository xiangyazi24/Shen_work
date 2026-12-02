import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Duhamel
import ShenWork.Paper2.SlowChemotaxis.HigherDim.NeumannLipschitz
import ShenWork.Paper2.SlowChemotaxis.HigherDim.NeumannSupBound

/-!
# Resolvent by heat integration: E01--E03

Integrals are in KFun; convergence of derivative traces supplies stronger regularity.
-/

open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- The exponentially weighted heat integral. -/
noncomputable def resolventValue (H : NeumannHeat Ω φ) (μ : ℝ)
    (f : KFun Ω) : KFun Ω :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-μ * s) • H.op s f

/-- E01: integrability of the resolvent integrand. -/
theorem resolvent_integrable (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) (f : KFun Ω) :
    IntegrableOn (fun s => Real.exp (-μ * s) • H.op s f) (Ioi 0) := by
  sorry

/-- E01: the prescribed integral is a bounded linear operator. -/
theorem exists_resolvent_operator (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ R : KFun Ω →L[ℝ] KFun Ω, ∀ f, R f = resolventValue H μ f := by
  sorry

/-- The operator selected from its uniquely prescribed integral action. -/
noncomputable def resolventOperator (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) : KFun Ω →L[ℝ] KFun Ω :=
  Classical.choose (exists_resolvent_operator H hμ)

/-- The selected operator has the displayed integral action. -/
theorem resolventOperator_apply (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) (f : KFun Ω) :
    resolventOperator H hμ f = resolventValue H μ f := by
  sorry

/-- E01: positivity, the sharp value bound, and the action on constants. -/
theorem resolvent_order_bound (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) (f : KFun Ω) :
    ‖resolventValue H μ f‖ ≤ ‖f‖ / μ ∧
      ((∀ x, 0 ≤ f x) → ∀ x, 0 ≤ resolventValue H μ f x) ∧
      resolventValue H μ (1 : KFun Ω) = μ⁻¹ • (1 : KFun Ω) := by
  sorry

/-- E01: continuous inputs have first derivative Hölder traces and Neumann data. -/
theorem resolvent_first_holder (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : KFun Ω,
      C1HolderRegular Ω θ (ambient Ω (resolventValue H μ f)) ∧
      NeumannBC Ω φ (ambient Ω (resolventValue H μ f)) ∧
      c1HolderNorm Ω θ (ambient Ω (resolventValue H μ f)) ≤ C * ‖f‖ := by
  sorry

/-- E02: Hölder inputs give the classical elliptic inverse on the closure. -/
theorem resolvent_classical (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : KFun Ω,
      HolderRegular Ω η (ambient Ω f) →
      C2Regular Ω (ambient Ω (resolventValue H μ f)) ∧
      NeumannBC Ω φ (ambient Ω (resolventValue H μ f)) ∧
      c2Norm Ω (ambient Ω (resolventValue H μ f)) ≤
        C * holderNorm Ω η (ambient Ω f) ∧
      ∀ x ∈ closure Ω,
        μ * ambient Ω (resolventValue H μ f) x -
          lapWithin Ω (ambient Ω (resolventValue H μ f)) x = ambient Ω f x := by
  sorry

/-- E02: uniqueness follows from the existing Neumann sup estimate. -/
theorem resolvent_classical_unique (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hη1 : η < 1)
    {f : KFun Ω} (hf : HolderRegular Ω η (ambient Ω f))
    {w : Scalar n} (hw : C2Regular Ω w) (hbc : NeumannBC Ω φ w)
    (heq : ∀ x ∈ Ω, μ * w x - Δ w x = ambient Ω f x) :
    EqOn w (ambient Ω (resolventValue H μ f)) (closure Ω) := by
  sorry

/-- E03: first-derivative stability uses only an input value-norm difference. -/
theorem resolvent_c1_difference (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : KFun Ω,
      c1Norm Ω (ambient Ω (resolventValue H μ f - resolventValue H μ g)) ≤
        C * ‖f - g‖ := by
  sorry

/-- E03: sharp sup stability and a uniform value-Lipschitz bound. -/
theorem resolvent_value_lipschitz (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : KFun Ω,
      ‖resolventValue H μ f - resolventValue H μ g‖ ≤ ‖f - g‖ / μ ∧
      ∀ x y : ↥(closure Ω),
        |(resolventValue H μ f x - resolventValue H μ g x) -
          (resolventValue H μ f y - resolventValue H μ g y)| ≤
            C * ‖f - g‖ * ‖(x : E n) - (y : E n)‖ := by
  sorry

/-- Value-Lipschitz control bounds the first derivative trace at boundary points too. -/
theorem derivative_trace_of_lipschitz
    (hΩ : IsSmoothBoundedDomain Ω φ) {w : Scalar n}
    (hw : C1Regular Ω w) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |w x - w y| ≤ L * ‖x - y‖) :
    ∀ x ∈ closure Ω, ‖dWithin Ω w x‖ ≤ L := by
  sorry

end

end ShenWork.HigherDim.Existence
