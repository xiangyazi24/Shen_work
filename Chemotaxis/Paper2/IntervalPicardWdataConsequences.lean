/-
Consequences of the window estimates for the Picard iteration.
-/
import Chemotaxis.Paper2.IntervalPicardIterateUniform
import Chemotaxis.Paper2.IntervalPicardWeightedC2Bootstrap
import Chemotaxis.Paper2.IntervalPicardIterateRepresentation

open Chemotaxis.Paper2

open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (picardIter)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalPicardIterateUniform (CL G1profile G2profile CL_nonneg G1profile_nonneg)
open Chemotaxis.IntervalPicardWeightedC2Bootstrap (IterateWindowC2Data)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant
  heatGradientLinftyLinftyConstant_nonneg)

noncomputable section

namespace Chemotaxis.IntervalPicardWdataConsequences


/-- The window first-derivative constant: dominates `G1profile p M t` for all
`t ∈ [a',T]`.  `G1profile p M t = Cg/√t·M + Cg·2√t·CL` has a decreasing first piece
(`Cg/√t`) and an increasing second piece (`2√t`); the window sup is taken termwise:
`Cg/√a'·M` (first piece at the left endpoint) `+ Cg·2√T·CL` (second piece at the
right endpoint). -/
def G1win (p : CM2Params) (M a' T : ℝ) : ℝ :=
  heatGradientLinftyLinftyConstant / Real.sqrt a' * M
    + heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CL p M

/-- The window second-derivative constant: dominates `G2profile A₂ t = A₂/t²` for
all `t ∈ [a',T]` (decreasing, sup at the left endpoint `a'`). -/
def G2win (A₂ a' : ℝ) : ℝ := A₂ / a' ^ 2

theorem G1win_nonneg {p : CM2Params} {M a' T : ℝ}
    (hM : 0 ≤ M) (_ha' : 0 < a') (_hT : 0 ≤ T) :
    0 ≤ G1win p M a' T := by
  unfold G1win
  have hCg : 0 ≤ heatGradientLinftyLinftyConstant := heatGradientLinftyLinftyConstant_nonneg
  have hCL : 0 ≤ CL p M := CL_nonneg hM
  have hsa : 0 ≤ Real.sqrt a' := Real.sqrt_nonneg _
  have hsT : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have h1 : 0 ≤ heatGradientLinftyLinftyConstant / Real.sqrt a' * M :=
    mul_nonneg (div_nonneg hCg hsa) hM
  have h2 : 0 ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CL p M :=
    mul_nonneg (mul_nonneg hCg (by linarith)) hCL
  linarith

theorem G2win_nonneg {A₂ a' : ℝ} (hA₂ : 0 ≤ A₂) (ha' : 0 < a') :
    0 ≤ G2win A₂ a' := by
  unfold G2win; positivity

/-- **`G1profile p M t ≤ G1win p M a' T` on the window `[a',T]`.**  The first piece
`Cg/√t·M` is decreasing (bounded by its value at `a'`); the second `Cg·2√t·CL` is
increasing (bounded by its value at `T`). -/
theorem G1profile_le_G1win
    {p : CM2Params} {M a' T t : ℝ} (hM : 0 ≤ M) (ha' : 0 < a')
    (hat : a' ≤ t) (htT : t ≤ T) :
    G1profile p M t ≤ G1win p M a' T := by
  unfold G1profile G1win
  have hCg : 0 ≤ heatGradientLinftyLinftyConstant := heatGradientLinftyLinftyConstant_nonneg
  have hCL : 0 ≤ CL p M := CL_nonneg hM
  have ht : 0 < t := lt_of_lt_of_le ha' hat
  -- piece 1: Cg/√t·M ≤ Cg/√a'·M  (since √a' ≤ √t ⇒ 1/√t ≤ 1/√a').
  have hsa : 0 < Real.sqrt a' := Real.sqrt_pos.mpr ha'
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqrt_le : Real.sqrt a' ≤ Real.sqrt t := Real.sqrt_le_sqrt hat
  have hp1 : heatGradientLinftyLinftyConstant / Real.sqrt t * M
      ≤ heatGradientLinftyLinftyConstant / Real.sqrt a' * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    have hd : heatGradientLinftyLinftyConstant / Real.sqrt t
        ≤ heatGradientLinftyLinftyConstant / Real.sqrt a' :=
      div_le_div_of_nonneg_left hCg hsa hsqrt_le
    exact hd
  -- piece 2: Cg·2√t·CL ≤ Cg·2√T·CL  (since √t ≤ √T).
  have hsqrt_le2 : Real.sqrt t ≤ Real.sqrt T := Real.sqrt_le_sqrt htT
  have hp2 : heatGradientLinftyLinftyConstant * (2 * Real.sqrt t) * CL p M
      ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CL p M := by
    apply mul_le_mul_of_nonneg_right _ hCL
    apply mul_le_mul_of_nonneg_left _ hCg
    linarith
  linarith

/-- **`G2profile A₂ t ≤ G2win A₂ a'` on the window `[a',T]`.**  `A₂/t²` is
decreasing, so it is bounded by `A₂/a'²` (using `A₂ ≥ 0`). -/
theorem G2profile_le_G2win
    {A₂ a' t : ℝ} (hA₂ : 0 ≤ A₂) (ha' : 0 < a') (hat : a' ≤ t) :
    G2profile A₂ t ≤ G2win A₂ a' := by
  unfold G2profile G2win
  have ht : 0 < t := lt_of_lt_of_le ha' hat
  have ha2 : (0:ℝ) < a' ^ 2 := by positivity
  have ht2 : (0:ℝ) < t ^ 2 := by positivity
  have hsq_le : a' ^ 2 ≤ t ^ 2 := by
    have := mul_le_mul hat hat ha'.le ht.le
    simpa [pow_two] using this
  -- A₂/t² ≤ A₂/a'²
  exact div_le_div_of_nonneg_left hA₂ ha2 hsq_le


end Chemotaxis.IntervalPicardWdataConsequences
