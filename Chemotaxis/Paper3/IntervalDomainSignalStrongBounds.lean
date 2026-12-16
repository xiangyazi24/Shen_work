/- Strong-ball value, gradient, and elliptic-laplacian signal bounds. -/
import Chemotaxis.Paper3.IntervalDomainSignalComponentBounds

open Chemotaxis.Paper2

namespace Chemotaxis.Paper3

open MeasureTheory Set Real
open Chemotaxis.IntervalDomain

noncomputable section

def paper3LinearSignalLaplacian
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  p.μ * paper3LinearSignalValue p uStar u x -
    paper3IntervalEllipticLinearProfile p uStar u x

def paper3QuadraticSignalLaplacian
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  p.μ * paper3QuadraticSignalValue p uStar u x -
    paper3IntervalEllipticRemainderProfile p uStar u x



end

end Chemotaxis.Paper3
