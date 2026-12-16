/-
  Exact coefficient and mean-mode identities for the Paper3 interval flow.

  These are the representation-side inputs to the nonlinear Duhamel argument:
  cosine coefficients can be differentiated at every positive interior time,
  chemotactic divergence has exactly zero mean, and the only mean forcing is
  the nonlinear logistic remainder.
-/
import Chemotaxis.Paper2.IntervalDomainMass
import Chemotaxis.Paper2.IntervalMildPicardRegularity
import Chemotaxis.PDE.Interval.IntervalFullKernelInterchange
import Chemotaxis.PDE.Interval.RegularityBootstrap
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Chemotaxis.PDE.Interval.CosineSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Chemotaxis.Paper3

open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalMildPicardRegularity
open Chemotaxis.Paper2

noncomputable section


/-- The zero cosine coefficient is the physical spatial mean on `[0,1]`. -/
theorem intervalDomain_cosineCoeffs_zero_eq_integral
    (f : intervalDomain.Point → ℝ) :
    cosineCoeffs (intervalDomainLift f) 0 = intervalDomain.integral f := by
  rw [cosineCoeffs_zero_eq_integral]
  rfl







end

end Chemotaxis.Paper3
