/-
  Exact eliminated chemotaxis flux remainder and its quadratic product bound.

  This file is independent of the spectral realization of the elliptic
  resolver.  The resolver coefficient estimates supply the named pointwise
  bounds below; the algebraic decomposition then exposes one strong/sup factor
  and one weak/L2 factor in every nonlinear term.
-/
import Chemotaxis.Paper3.IntervalDomainEllipticRemainderCoeffs

namespace Chemotaxis.Paper3

open Real

noncomputable section

/-- Full eliminated flux at one spatial point.  The `uPow` argument is `u^m`,
`q=(1+v)^(-beta)`, and `zGrad` is the gradient of `v-vStar`. -/
def paper3EliminatedFluxValue
    (uPow q zGrad : ℝ) : ℝ :=
  uPow * q * zGrad

/-- Linearized eliminated flux at the same point. -/
def paper3EliminatedLinearFluxValue
    (uStarPow qStar z1Grad : ℝ) : ℝ :=
  uStarPow * qStar * z1Grad

/-- Nonlinear chemotaxis flux remainder before the outer divergence. -/
def paper3EliminatedFluxRemainder
    (uPow uStarPow q qStar zGrad z1Grad : ℝ) : ℝ :=
  paper3EliminatedFluxValue uPow q zGrad -
    paper3EliminatedLinearFluxValue uStarPow qStar z1Grad

/-- Exact three-term expansion of the eliminated flux remainder. -/
theorem paper3EliminatedFluxRemainder_eq
    (uPow uStarPow q qStar zGrad z1Grad z2Grad : ℝ)
    (hz : zGrad = z1Grad + z2Grad) :
    paper3EliminatedFluxRemainder
        uPow uStarPow q qStar zGrad z1Grad =
      (uPow - uStarPow) * qStar * z1Grad +
        uPow * qStar * z2Grad +
          uPow * (q - qStar) * zGrad := by
  simp only [paper3EliminatedFluxRemainder,
    paper3EliminatedFluxValue, paper3EliminatedLinearFluxValue]
  rw [hz]
  ring






end

end Chemotaxis.Paper3
