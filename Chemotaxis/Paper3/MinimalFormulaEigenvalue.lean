import Chemotaxis.Paper3.EventualGlobalStability
import Chemotaxis.Paper3.IntervalDomainMinimalPowerDifference

/-!
# Theorem 2.5 of Part III with an explicit Neumann eigenvalue

The third entry of the threshold `χ_β^{**,1}(u*)` in Part III, Theorem 2.5(i), is
`2 √(μ λ*) (1 + v̲₀(u*))^β / (ν Γ_γ(u*))`, where `λ*` is the first nonzero
Neumann eigenvalue of the domain.  `MinimalGlobalStabilityFormulaCondition`
fixes `λ* = 1`.  This module keeps `λ*` as a parameter: the condition and the
eventual Theorem 2.5 statement below agree with the existing ones at `λ* = 1`
(`minimalGlobalStabilityFormulaConditionAt_one`) and give the printed threshold
on the unit interval at `λ* = π²`.

It also records the entropy coefficient of Section 8.1 with the Poincaré
constant `λ*`.
-/

namespace Chemotaxis.Paper3

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

noncomputable section

/-- The two minimal formula conditions of Part III, Theorem 2.5, with the first
nonzero Neumann eigenvalue `lambdaStar` in the third entry of the first
threshold. -/
def MinimalGlobalStabilityFormulaConditionAt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : Prop :=
  (0 < p.χ₀ ∧
      p.χ₀ < chiMinimal1Formula p lambdaStar uStar uBar vLower) ∨
    (p.γ = 1 ∧ 0 < p.χ₀ ∧
      p.χ₀ < chiMinimal2Formula p uBar vLower)

/-- Formula-level, package-free eventual version of Part III, Theorem 2.5, with
the first nonzero Neumann eigenvalue `lambdaStar` of the domain as a parameter. -/
def Theorem_2_5_EventualGlobalStabilityFormulaAt
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (lambdaStar : ℝ) (uBar vLower : ℝ → ℝ) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    ∀ uStar > 0,
      let eq := minimalEquilibrium p uStar
      MinimalGlobalStabilityFormulaConditionAt p lambdaStar uStar
          (uBar uStar) (vLower uStar) →
        EventuallyGloballyExponentiallyStableMinimal
          D p N eq.1 eq.2

/-- The coefficient left in the Section 8.1 entropy estimate after the
Poincaré inequality with constant `lambdaStar`, the elliptic multiplier, and the
power-difference bound. -/
def minimal1EntropyCoefficientAt
    (p : CM2Params) (lambdaStar uStar uBar vLower : ℝ) : ℝ :=
  uStar / 2 *
    (lambdaStar * uBar ^ (-2 : ℝ) -
      p.χ₀ ^ 2 * p.ν ^ 2 * minimalPowerSlope p uStar uBar ^ 2 /
        (4 * p.μ * ((1 + vLower) ^ p.β) ^ 2))

/-- At `lambdaStar = 1` the parametrized condition is the existing one. -/
theorem minimalGlobalStabilityFormulaConditionAt_one
    (p : CM2Params) (uStar uBar vLower : ℝ) :
    MinimalGlobalStabilityFormulaConditionAt p 1 uStar uBar vLower ↔
      MinimalGlobalStabilityFormulaCondition p uStar uBar vLower :=
  Iff.rfl

end

end Chemotaxis.Paper3
