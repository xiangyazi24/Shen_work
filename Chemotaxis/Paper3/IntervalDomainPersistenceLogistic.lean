import Chemotaxis.Paper3.IntervalDomainPersistenceElliptic
import Chemotaxis.Paper3.IntervalDomainSectorial
import Chemotaxis.Paper3.IntervalDomainTheorem21Part1
import Chemotaxis.PDE.Interval.IntervalDomainExistence
import Chemotaxis.PDE.Interval.IntervalDomainAPrioriGlobal

open Chemotaxis.Paper2

open Filter Topology
open Chemotaxis.IntervalDomain

namespace Chemotaxis.Paper3

noncomputable section

def theorem21Part2LowerU (p : CM2Params) : ℝ :=
  ((p.a - p.χ₀ * p.μ * Theta_beta (p.β - 1)) / p.b) ^ (1 / p.α)

def theorem21Part3LowerU (p : CM2Params) : ℝ :=
  min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) ^
    max (1 / (p.m - 1)) (1 / p.α)











end

end Chemotaxis.Paper3
