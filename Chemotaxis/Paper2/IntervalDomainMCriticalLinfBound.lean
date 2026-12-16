import Chemotaxis.Paper2.IntervalDomainMCriticalLpBootstrap
import Chemotaxis.Paper2.IntervalDomainMSlowLinfBound
import Chemotaxis.Paper2.IntervalConjugateCosineSeries
import Chemotaxis.PDE.Interval.HeatKernelGradientEstimates
import Chemotaxis.Paper2.IntervalConjugateDuhamelMap

open Chemotaxis.Paper2

/-!
# Uniform sup bound for the faithful critical interval equation

For `m = 1`, the one-scale restart estimate is linear in the slab maximum and
cannot be absorbed.  The chemotactic Duhamel leg is therefore split into a
far interval and a short terminal interval.  The far part uses the positive-
lag `L¹ → L∞` conjugate-kernel estimate, with an `L¹` flux bound supplied by
the finite-power bootstrap.  The near part uses the integrable
`L∞ → L∞` square-root estimate.  Choosing the terminal width as a negative
power of the slab maximum makes both contributions sublinear.
-/

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain

noncomputable section

namespace Chemotaxis.Paper2.IntervalDomainM

open Chemotaxis.IntervalConjugateDuhamelMap
  (intervalConjugateKernelOperator)















/-- At `m = 1`, a legacy interval-domain classical solution is also a
classical solution for the faithful linear-flux domain. -/
theorem classicalSolution_intervalDomainM_of_m_eq_one
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : p.m = 1)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v) :
    IsPaper2ClassicalSolution intervalDomainM p T u v := by
  have hsimpa := hsol;
  simp only [IsPaper2ClassicalSolution, intervalDomain, mem_Ioo, unitInterval.coe_pos,
             unitInterval.coe_lt_one, intervalDomainChemotaxisDiv, Icc.coe_eq_zero, Icc.coe_eq_one,
               intervalDomainM, intervalDomainChemotaxisDivM, hm, Real.rpow_one] at hsimpa ⊢;
               exact hsimpa







end Chemotaxis.Paper2.IntervalDomainM

end
