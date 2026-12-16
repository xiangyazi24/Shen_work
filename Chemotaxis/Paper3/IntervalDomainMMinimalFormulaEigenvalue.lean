import Chemotaxis.Paper3.IntervalDomainMMinimalSignalEnergyGlobal

/-!
# General-`m` minimal thresholds with an explicit Neumann eigenvalue

`chiMinimal1EntropyThresholdM` is the general-`m` entropy threshold of the first
minimal branch with Poincaré constant `1`.  The definitions below keep the
Poincaré constant `lambdaStar` (the first nonzero Neumann eigenvalue) as a
parameter in the entropy threshold, the full first threshold, the formula
conditions, and the entropy coefficient.  On the unit interval the relevant
value is `lambdaStar = π²`.
-/

namespace Chemotaxis.Paper3

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

noncomputable section

/-- The general-`m` entropy threshold of the first minimal branch with
Poincaré constant `lambdaStar`. -/
def chiMinimal1EntropyThresholdMAt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : ℝ :=
  2 * Real.sqrt (p.μ * lambdaStar) * (1 + vLower) ^ p.β * uBar ^ (-p.m : ℝ) /
    (p.ν * minimalPowerSlope p uStar uBar)

/-- The full general-`m` first minimal threshold with Poincaré constant
`lambdaStar`: the minimum of the linear-stability threshold and the entropy
threshold. -/
def chiMinimal1FormulaMAt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : ℝ :=
  min (minimalEquilibriumLinStabThresholdM p uStar)
    (chiMinimal1EntropyThresholdMAt p lambdaStar uStar uBar vLower)

/-- First minimal disjunct of the general-`m` formula condition with Poincaré
constant `lambdaStar`. -/
def MinimalGlobalStabilityFormulaConditionMAt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : Prop :=
  0 < p.χ₀ ∧ p.χ₀ < chiMinimal1FormulaMAt p lambdaStar uStar uBar vLower

/-- Full general-`m` minimal formula condition with Poincaré constant
`lambdaStar` in the first disjunct; the second disjunct is unchanged. -/
def MinimalGlobalStabilityFormulaConditionFullMAt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : Prop :=
  MinimalGlobalStabilityFormulaConditionMAt p lambdaStar uStar uBar vLower ∨
    MinimalGlobalStabilityFormulaCondition2M p uStar uBar vLower

/-- The general-`m` entropy coefficient of the first minimal branch with
Poincaré constant `lambdaStar`. -/
def minimal1MEntropyCoefficientAt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : ℝ :=
  (2 * p.m - 1) * uStar ^ (2 * p.m - 1) / 2 *
    (lambdaStar * uBar ^ (-(2 * p.m) : ℝ) -
      p.χ₀ ^ 2 * p.ν ^ 2 * minimalPowerSlope p uStar uBar ^ 2 /
        (4 * p.μ * ((1 + vLower) ^ p.β) ^ 2))

end

end Chemotaxis.Paper3
