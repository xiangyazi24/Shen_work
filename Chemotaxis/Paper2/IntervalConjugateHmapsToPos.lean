import Chemotaxis.Paper2.IntervalConjugatePicardInfThreshold
import Chemotaxis.Paper2.IntervalConjugateDuhamelMap

open Chemotaxis.Paper2

/-!
# `hmapsTo_pos` floor lemma generalized to an arbitrary ball trajectory

`intervalConjugateDuhamelMap_ge_half_floor` is stated for the Picard iterates;
the `ConjugateMildExistenceCore.hmapsTo_pos` field needs the same lower bound for
an ARBITRARY ball element `w`.  This file abstracts the per-`w` chemotaxis-flux
and logistic analytic inputs as explicit hypotheses (discharged by the ball-level
flux integrability/bound lemmas), mirroring the proven iterate-level argument.
-/

namespace Chemotaxis.Paper2

open scoped BigOperators
open MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalConjugatePicard

variable {p : CM2Params} {u₀ : intervalDomainPoint → ℝ} {T : ℝ}

/-- Algebraic half-floor bound when the homogeneous semigroup lower bound is
supplied explicitly.  This is the threshold-uniform form: unlike
`intervalConjugateDuhamelMap_ge_half_floor_of_ball`, it does not inspect a
chosen floor witness attached to the datum. -/
theorem intervalConjugateDuhamelMap_ge_half_floor_of_semigroup_lower
    {floor CQ CL : ℝ} (hCQ : 0 ≤ CQ) (hCL : 0 ≤ CL)
    (hsmall :
      |p.χ₀| * (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CQ)
        + T * CL ≤ floor / 2)
    {w : ℝ → intervalDomainPoint → ℝ}
    {t : ℝ} (ht : 0 < t) (x : intervalDomainPoint)
    (hS : floor ≤
      intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1)
    (hB_abs :
      |∫ s in (0 : ℝ)..t,
          intervalConjugateKernelOperator (t - s)
            (chemFluxLifted p (w s)) x.1|
        ≤ heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CQ)
    (hR_abs :
      |∫ s in (0 : ℝ)..t,
          intervalFullSemigroupOperator (t - s)
            (logisticLifted p (w s)) x.1| ≤ T * CL) :
    floor / 2 ≤ intervalConjugateDuhamelMap p u₀ w t x := by
  have _ := hCQ
  have _ := hCL
  have _ := ht
  set S : ℝ := intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
  set B : ℝ := ∫ s in (0 : ℝ)..t,
    intervalConjugateKernelOperator (t - s) (chemFluxLifted p (w s)) x.1
  set R : ℝ := ∫ s in (0 : ℝ)..t,
    intervalFullSemigroupOperator (t - s) (logisticLifted p (w s)) x.1
  have hchem_lower :
      -(|p.χ₀| *
          (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CQ))
        ≤ (-p.χ₀) * B := by
    have hchem_abs : |(-p.χ₀) * B| ≤
        |p.χ₀| *
          (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) * CQ) := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left hB_abs (abs_nonneg p.χ₀)
    exact (abs_le.mp hchem_abs).1
  have hR_lower : -(T * CL) ≤ R := (abs_le.mp hR_abs).1
  change floor / 2 ≤ S + (-p.χ₀) * B + R
  linarith



end Chemotaxis.Paper2
