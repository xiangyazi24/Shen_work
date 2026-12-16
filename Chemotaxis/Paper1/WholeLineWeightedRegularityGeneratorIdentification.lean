import Chemotaxis.Paper1.WholeLineWeightedRegularityGeneratorDomainNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityGeneratorPairing
import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingL2Trajectory

open Filter MeasureTheory Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Identifying the exact weighted generator

The right Hilbert derivative of the full mild trajectory is the sum of its
semigroup generator and the nonlinear forcing.  The independently available
classical pointwise PDE therefore identifies the semigroup-generator summand
almost everywhere with the conjugated spatial generator.
-/

/-- Subtract an `L²` forcing representative from the total material
derivative and use the pointwise PDE to identify the remaining summand. -/
theorem wholeLineRealL2_spatialGenerator_coe_ae_of_total_and_forcing
    {A F : WholeLineRealL2} {Wt G Q : ℝ → ℝ}
    (htotal : ((((A + F : WholeLineRealL2) : ℝ → ℝ)) =ᵐ[volume] Wt))
    (hforcing : (((F : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] Q))
    (hpde : ∀ x, Wt x = G x + Q x) :
    (((A : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] G) := by
  filter_upwards [Lp.coeFn_add A F, htotal, hforcing] with x hadd htot hF
  rw [hadd] at htot
  simp only [Pi.add_apply] at htot
  rw [hF, hpde x] at htot
  linarith


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
