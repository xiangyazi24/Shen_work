import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ParametrixCorrection
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.HeatComparison

/-!
# The corrected and global Neumann heat operators

P13, H01 and H02. The local operator is an explicit correction of the
approximate kernel. The global operator is an explicit finite composition.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

/-- The corrected local heat operator, with its initial value assigned explicitly. -/
def correctedHeat (D : ParametrixData Ω φ) (t : ℝ) :
    KFun Ω →L[ℝ] KFun Ω :=
  if t = 0 then ContinuousLinearMap.id ℝ (KFun Ω)
  else D.Z t + opConvolution D.Z (volterraQ D.R) t

/-- The explicit positive-time derivative of the corrected operator. -/
def correctedHeatDerivative (D : ParametrixData Ω φ) (t : ℝ) :
    KFun Ω →L[ℝ] KFun Ω :=
  D.Zd t + volterraQ D.R t + opConvolution D.Zd (volterraQ D.R) t

/-- P13: the second derivatives in the correction are controlled by an
integrable beta majorant. -/
theorem correction_second_derivative_integrable
    (D : ParametrixData Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      IntegrableOn
        (fun s : ℝ => (t - s) ^ (-1 + θ / 2) *
          s ^ (-(1 + θ) / 2)) (Ioo 0 t) ∧
      IntegrableOn
        (fun s => (D.Zd (t - s)).comp (volterraQ D.R s)) (Ioo 0 t) := by
  sorry

/-- P13: the moving-endpoint derivative, proved in operator norm using the
Hölder image of the correction at the moving endpoint. -/
theorem correction_hasDerivWithinAt
    (D : ParametrixData Ω φ) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      HasDerivWithinAt
        (opConvolution D.Z (volterraQ D.R))
        (volterraQ D.R t + opConvolution D.Zd (volterraQ D.R) t)
        (Icc 0 (correctionTime D.T D.CR)) t := by
  sorry

/-- P13: the corrected family is classical at positive times and has the
stated actual derivative, including a one-sided derivative at the local endpoint. -/
theorem correctedHeat_classical
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    (∀ f, C2TimeContinuous Ω (Ioc 0 (correctionTime D.T D.CR))
      (fun t => correctedHeat D t f)) ∧
    ContinuousOn (correctedHeatDerivative D) (Ioc 0 (correctionTime D.T D.CR)) ∧
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      HasDerivWithinAt (correctedHeat D) (correctedHeatDerivative D t)
        (Icc 0 (correctionTime D.T D.CR)) t := by
  sorry

/-- P13: cancellation of the actual residual gives the heat equation and
the homogeneous Neumann condition. -/
theorem correctedHeat_equation
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR), ∀ f,
      NeumannBC Ω φ (ambient Ω (correctedHeat D t f)) ∧
      ∀ x ∈ closure Ω,
        ambient Ω (correctedHeatDerivative D t f) x =
          heatLaplacian Ω (ambient Ω (correctedHeat D t f)) x := by
  sorry

/-- P13: the correction vanishes at zero, so the initial trace is strong. -/
theorem correctedHeat_initial
    (D : ParametrixData Ω φ) :
    ∀ f, Tendsto (fun t => correctedHeat D t f) (𝓝[>] 0) (𝓝 f) := by
  sorry

/-- H01: comparison gives order preservation, constants, and contraction. -/
theorem correctedHeat_order
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    ∀ t ∈ Icc 0 (correctionTime D.T D.CR),
      (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ correctedHeat D t f x) ∧
      correctedHeat D t (1 : KFun Ω) = 1 ∧
      ∀ f, ‖correctedHeat D t f‖ ≤ ‖f‖ := by
  sorry

/-- H01: classical heat uniqueness gives the local semigroup law. -/
theorem correctedHeat_add
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ correctionTime D.T D.CR →
      correctedHeat D (s + t) =
        (correctedHeat D s).comp (correctedHeat D t) := by
  sorry

/-- Finite composition powers, with no reliance on an operator-ring convention. -/
def opIterate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] X) : ℕ → X →L[ℝ] X
  | 0 => ContinuousLinearMap.id ℝ X
  | k + 1 => A.comp (opIterate A k)

/-- Extension of a local semigroup by complete steps and one residual step. -/
def extendedHeat (τ : ℝ)
    (S : ℝ → KFun Ω →L[ℝ] KFun Ω) (t : ℝ) :
    KFun Ω →L[ℝ] KFun Ω :=
  if 0 ≤ t then
    (S (t - (Nat.floor (t / τ) : ℝ) * τ)).comp
      (opIterate (S τ) (Nat.floor (t / τ)))
  else ContinuousLinearMap.id ℝ (KFun Ω)

/-- An explicit global derivative, obtained by splitting off a strictly
positive local time. -/
def extendedHeatDerivative (τ : ℝ)
    (S Sd : ℝ → KFun Ω →L[ℝ] KFun Ω) (t : ℝ) :
    KFun Ω →L[ℝ] KFun Ω :=
  if 0 < t then
    let r := min (t / 2) (τ / 2)
    (Sd r).comp (extendedHeat τ S (t - r))
  else 0

/-- H02: subdivision does not change the extended operator. -/
theorem extendedHeat_subdivision
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ)
    {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (hstep : t / (k : ℝ) ≤ correctionTime D.T D.CR) :
    extendedHeat (correctionTime D.T D.CR) (correctedHeat D) t =
      opIterate (correctedHeat D (t / (k : ℝ))) k := by
  sorry

/-- H02: the explicit global construction satisfies the complete heat interface. -/
theorem extendedHeat_spec
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) :
    IsNeumannHeat Ω φ
      (extendedHeat (correctionTime D.T D.CR) (correctedHeat D))
      (extendedHeatDerivative (correctionTime D.T D.CR)
        (correctedHeat D) (correctedHeatDerivative D)) := by
  sorry

/-- The Neumann heat family built from the concrete parametrix data. -/
def heatFromParametrix
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (D : ParametrixData Ω φ) : NeumannHeat Ω φ where
  op := extendedHeat (correctionTime D.T D.CR) (correctedHeat D)
  dt := extendedHeatDerivative (correctionTime D.T D.CR)
    (correctedHeat D) (correctedHeatDerivative D)
  spec := extendedHeat_spec hn hΩ D

/-- Existence follows from the approximate kernel and the explicit correction. -/
theorem exists_neumannHeat
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) :
    Nonempty (NeumannHeat Ω φ) := by
  sorry

/-- Heat comparison identifies any two families satisfying this interface. -/
theorem neumannHeat_unique
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H J : NeumannHeat Ω φ) :
    (∀ t, 0 ≤ t → H.op t = J.op t) ∧
      ∀ t, 0 < t → H.dt t = J.dt t := by
  sorry

end ShenWork.HigherDim.Existence
