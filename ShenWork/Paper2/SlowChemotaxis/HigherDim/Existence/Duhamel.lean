import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.HeatEstimates
import ShenWork.PDE.RestartedMildSmoothing
import ShenWork.Paper1.WholeLineWeightedRegularityVolterra

/-!
# Duhamel estimates and classical lifting

H04--H07. All time integrals take values in KFun Ω.
Spatial derivative limits are identified by the classical-jet completeness
lemmas. No temporal Hölder assumption is used.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

/-- Duhamel's integral with a specified initial time. -/
def duhamelFrom (H : NeumannHeat Ω φ) (a : ℝ)
    (F : ℝ → KFun Ω) (t : ℝ) : KFun Ω :=
  ∫ s in Ioo a t, H.op (t - s) (F s)

/-- The inhomogeneous evolution with initial value h at time a. -/
def evolutionFrom (H : NeumannHeat Ω φ) (a : ℝ)
    (h : KFun Ω) (F : ℝ → KFun Ω) (t : ℝ) : KFun Ω :=
  H.op (t - a) h + duhamelFrom H a F t

/-- The candidate derivative of the inhomogeneous evolution at positive
distance from its initial time. -/
def evolutionDerivative (H : NeumannHeat Ω φ) (a : ℝ)
    (h : KFun Ω) (F : ℝ → KFun Ω) (t : ℝ) : KFun Ω :=
  H.dt (t - a) h + F t + ∫ s in Ioo a t, H.dt (t - s) (F s)

/-- H04: weighted continuous forcing gives an actual integral, continuity
at zero, and spatial C¹ regularity at positive times. -/
theorem duhamel_weighted_regular
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B) :
    (∀ t ∈ Ioc 0 τ,
      IntegrableOn (fun s => H.op (t - s) (F s)) (Ioo 0 t)) ∧
    ContinuousOn (duhamelFrom H 0 F) (Icc 0 τ) ∧
    duhamelFrom H 0 F 0 = 0 ∧
    C1TimeContinuous Ω (Ioc 0 τ) (duhamelFrom H 0 F) ∧
    ∀ t ∈ Ioc 0 τ,
      NeumannBC Ω φ (ambient Ω (duhamelFrom H 0 F t)) := by
  sorry

/-- H04: the separate value and weighted-gradient estimates, whose sum
is the weighted norm estimate used in N06 and N07. -/
theorem duhamel_weighted_bounds
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B CH : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCH : 0 ≤ CH)
    (hheat : ∀ t ∈ Ioc 0 1, ∀ f,
      supNorm Ω (dWithin Ω (ambient Ω (H.op t f))) ≤
        CH * t ^ (-(1 / 2 : ℝ)) * ‖f‖)
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B) :
    ∀ t ∈ Ioc 0 τ,
      ‖duhamelFrom H 0 F t‖ ≤ 2 * A * Real.sqrt t + B * t ∧
      Real.sqrt t *
        supNorm Ω (dWithin Ω (ambient Ω (duhamelFrom H 0 F t))) ≤
          Real.pi * CH * A * Real.sqrt t + 2 * CH * B * t := by
  sorry

/-- H05: bounded continuous forcing gives uniform C¹,θ bounds after
a positive waiting time; the constant is chosen before the data. -/
theorem evolution_first_upgrade
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : KFun Ω) (F : ℝ → KFun Ω) (B : ℝ),
        0 ≤ B → ContinuousOn F (Icc a b) →
        (∀ s ∈ Icc a b, ‖F s‖ ≤ B) →
        C1TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
        ∀ t ∈ Icc a' b,
          HolderFinite Ω θ
            (dWithin Ω (ambient Ω (evolutionFrom H a h F t))) ∧
          c1HolderNorm Ω θ (ambient Ω (evolutionFrom H a h F t)) ≤
            C * (‖h‖ + B) := by
  sorry

/-- H06: spatial Hölder continuity makes the derivative integral genuinely
Bochner integrable and gives continuous second spatial derivatives. -/
theorem evolution_classical_upgrade
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    (∀ t ∈ Ioc a b,
      IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t)) ∧
    C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
    ContinuousOn (evolutionDerivative H a h F) (Ioc a b) ∧
    ∀ t ∈ Icc a' b,
      NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  sorry

/-- H06: the moving-endpoint differentiation formula, with a one-sided
interpretation at the terminal endpoint. -/
theorem evolution_hasDerivWithinAt
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a b θ : ℝ} (hab : a < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∀ t ∈ Ioc a b,
      HasDerivWithinAt (evolutionFrom H a h F)
        (evolutionDerivative H a h F t) (Icc a b) t := by
  sorry

/-- H06: at interior times the derivative is two-sided and satisfies the
inhomogeneous heat equation, including its continuous boundary trace. -/
theorem evolution_classical_equation
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a b θ : ℝ} (hab : a < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (evolutionFrom H a h F)
        (evolutionDerivative H a h F t) t ∧
      ∀ x ∈ closure Ω,
        ambient Ω (evolutionDerivative H a h F t) x =
          heatLaplacian Ω (ambient Ω (evolutionFrom H a h F t)) x +
            ambient Ω (F t) x := by
  sorry

/-- H07: time slicing of Duhamel under the weighted forcing hypothesis.
This identity precedes, and does not require, classical lifting. -/
theorem evolution_restart
    (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B a t : ℝ}
    (hτ : 0 < τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B)
    (ha : 0 ≤ a) (hat : a < t) (htτ : t ≤ τ) (h : KFun Ω) :
    evolutionFrom H 0 h F t =
      H.op (t - a) (evolutionFrom H 0 h F a) + duhamelFrom H a F t := by
  sorry

end ShenWork.HigherDim.Existence
