import Chemotaxis.Paper2.IntervalDomainL2UEnergyCombine
import Chemotaxis.Paper2.IntervalDomainResolverSupQuantitative

open MeasureTheory intervalIntegral Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open scoped Topology BigOperators

namespace Chemotaxis.Paper2

noncomputable section




/-- Convert an interval-domain power integral to the raw lift integral. -/
theorem intervalDomain_integral_power_lift
    {f : intervalDomainPoint → ℝ} {a : ℝ} :
    intervalDomain.integral (fun x => f x ^ a) =
      ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ a := by
  change intervalDomainIntegral (fun x => f x ^ a) =
    ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ a
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, hy]

/-- Convert the abstract weighted-gradient integral to the raw lift expression. -/
theorem intervalDomain_weightedGradient_integral_lift
    {f : intervalDomainPoint → ℝ} {pExp : ℝ} :
    intervalDomain.integral
        (fun x => f x ^ (pExp - 2) * (intervalDomain.gradNorm f x) ^ 2) =
      ∫ y in (0 : ℝ)..1,
        intervalDomainLift f y ^ (pExp - 2) *
          |deriv (intervalDomainLift f) y| ^ 2 := by
  change intervalDomainIntegral
      (fun x => f x ^ (pExp - 2) * (intervalDomainGradNorm f x) ^ 2) =
    ∫ y in (0 : ℝ)..1,
      intervalDomainLift f y ^ (pExp - 2) *
        |deriv (intervalDomainLift f) y| ^ 2
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, intervalDomainGradNorm, hy]






end

end Chemotaxis.Paper2
