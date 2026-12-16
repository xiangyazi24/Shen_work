import Chemotaxis.PDE.Interval.IntervalCoupledRegularityBootstrap
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann
import Chemotaxis.Paper2.IntervalMildPicardRegularity
import Chemotaxis.Paper2.IntervalPicardLimitK1
import Chemotaxis.PDE.Interval.IntervalMildTimeDerivContinuity
import Chemotaxis.PDE.Interval.IntervalMildCriterionFromSpectral
import Chemotaxis.PDE.Interval.IntervalFullKernelBoundaryRegularity
import Chemotaxis.PDE.Interval.IntervalFullSemigroupNeumann
import Chemotaxis.Paper2.IntervalDomainL2UEnergyCombine
import Chemotaxis.Paper2.IntervalGradientDuhamelMap

open Chemotaxis.Paper2

open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel

noncomputable section

namespace Chemotaxis.IntervalCoupledRegularityBootstrap

/-- The Picard gradient-form chemotaxis flux vanishes at the left endpoint.
This is the endpoint cancellation requested for the `Q` factor: the endpoint
resolver gradient is zero. -/
theorem chemFluxLifted_endpoint_zero
    (p : CM2Params) (w : intervalDomainPoint → ℝ) :
    chemFluxLifted p w 0 = 0 := by
  unfold chemFluxLifted
  rw [Chemotaxis.Paper2.resolverGradReal_zero]
  simp

/-- The Picard gradient-form chemotaxis flux vanishes at the right endpoint. -/
theorem chemFluxLifted_endpoint_one
    (p : CM2Params) (w : intervalDomainPoint → ℝ) :
    chemFluxLifted p w 1 = 0 := by
  unfold chemFluxLifted
  rw [Chemotaxis.Paper2.resolverGradReal_one]
  simp






end Chemotaxis.IntervalCoupledRegularityBootstrap

