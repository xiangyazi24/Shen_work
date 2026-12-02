import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.JetEstimates
import ShenWork.Paper1.WholeLineWeightedRegularityVolterra
import ShenWork.PDE.RestartedMildSmoothing

/-!
# Singular operator convolutions

G08 and the Banach-valued estimates needed by the Volterra correction.
All convolutions are genuine Bochner integrals over open time intervals;
integrability is asserted separately.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- Composition convolution of two bounded-operator families. -/
def opConvolution (A B : ℝ → X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  ∫ s in Ioo 0 t, (A (t - s)).comp (B s)

/-- The positive beta integral with singular exponents p and q. -/
def singularBeta (p q : ℝ) : ℝ :=
  ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (-p) * s ^ (-q)

/-- The scalar majorant is integrable and has the expected scaling. -/
theorem singularBeta_scaling {p q t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (t - s) ^ (-p) * s ^ (-q)) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, (t - s) ^ (-p) * s ^ (-q)) =
        singularBeta p q * t ^ (1 - p - q) := by
  sorry

/-- The two convolution constants used by the weighted contraction. -/
theorem singularBeta_special_values :
    singularBeta 0 (1 / 2) = 2 ∧
      singularBeta (1 / 2) (1 / 2) = Real.pi := by
  sorry

/-- Singular norm bounds imply actual Bochner integrability and a norm bound. -/
theorem opConvolution_integrable_bound
    {A B : ℝ → X →L[ℝ] X} {T a b p q : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hAc : ContinuousOn A (Ioc 0 T)) (hBc : ContinuousOn B (Ioc 0 T))
    (hA : ∀ t ∈ Ioc 0 T, ‖A t‖ ≤ a * t ^ (-p))
    (hB : ∀ t ∈ Ioc 0 T, ‖B t‖ ≤ b * t ^ (-q)) :
    ∀ t ∈ Ioc 0 T,
      IntegrableOn (fun s => (A (t - s)).comp (B s)) (Ioo 0 t) ∧
        ‖opConvolution A B t‖ ≤
          a * b * singularBeta p q * t ^ (1 - p - q) := by
  sorry

/-- Singular convolutions are norm-continuous at positive times. -/
theorem opConvolution_continuousOn
    {A B : ℝ → X →L[ℝ] X} {T a b p q : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hAc : ContinuousOn A (Ioc 0 T)) (hBc : ContinuousOn B (Ioc 0 T))
    (hA : ∀ t ∈ Ioc 0 T, ‖A t‖ ≤ a * t ^ (-p))
    (hB : ∀ t ∈ Ioc 0 T, ‖B t‖ ≤ b * t ^ (-q)) :
    ContinuousOn (opConvolution A B) (Ioc 0 T) := by
  sorry

/-- Convolution is associative under the three integrable singular bounds. -/
theorem opConvolution_assoc
    {A B C : ℝ → X →L[ℝ] X} {T a b c p q r : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hAc : ContinuousOn A (Ioc 0 T))
    (hBc : ContinuousOn B (Ioc 0 T))
    (hCc : ContinuousOn C (Ioc 0 T))
    (hA : ∀ t ∈ Ioc 0 T, ‖A t‖ ≤ a * t ^ (-p))
    (hB : ∀ t ∈ Ioc 0 T, ‖B t‖ ≤ b * t ^ (-q))
    (hC : ∀ t ∈ Ioc 0 T, ‖C t‖ ≤ c * t ^ (-r)) :
    ∀ t ∈ Ioc 0 T,
      opConvolution (opConvolution A B) C t =
        opConvolution A (opConvolution B C) t := by
  sorry

/-- If the combined singularity is integrable with positive scaling,
the convolution tends to zero at the initial time. -/
theorem opConvolution_tendsto_zero
    {A B : ℝ → X →L[ℝ] X} {T a b p q : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpq : p + q < 1)
    (hAc : ContinuousOn A (Ioc 0 T)) (hBc : ContinuousOn B (Ioc 0 T))
    (hA : ∀ t ∈ Ioc 0 T, ‖A t‖ ≤ a * t ^ (-p))
    (hB : ∀ t ∈ Ioc 0 T, ‖B t‖ ≤ b * t ^ (-q)) :
    Tendsto (opConvolution A B) (𝓝[>] 0) (𝓝 0) := by
  sorry

end ShenWork.HigherDim.Existence
