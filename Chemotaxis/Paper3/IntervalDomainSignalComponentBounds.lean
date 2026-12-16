/-
  Linear and quadratic elliptic signal components in physical value/gradient
  norms.  Bessel controls the source coefficients; the diagonal resolver
  weights then give pointwise bounds.
-/
import Chemotaxis.Paper3.IntervalDomainResolvedSourceBounds

open Chemotaxis.Paper2

namespace Chemotaxis.Paper3

open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel

noncomputable section

/-- Real linear elliptic source coefficient. -/
def paper3LinearEllipticSourceCoeffReal
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ) : ℝ :=
  cosineCoeffs (paper3IntervalEllipticLinearProfile p uStar u) k

/-- Real quadratic elliptic source coefficient. -/
def paper3QuadraticEllipticSourceCoeffReal
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ) : ℝ :=
  cosineCoeffs (paper3IntervalEllipticRemainderProfile p uStar u) k

def paper3LinearSignalValue
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3ResolvedSourceValue p
    (paper3LinearEllipticSourceCoeffReal p uStar u) x

def paper3LinearSignalGradient
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3ResolvedSourceGradient p
    (paper3LinearEllipticSourceCoeffReal p uStar u) x

def paper3QuadraticSignalValue
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3ResolvedSourceValue p
    (paper3QuadraticEllipticSourceCoeffReal p uStar u) x

def paper3QuadraticSignalGradient
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3ResolvedSourceGradient p
    (paper3QuadraticEllipticSourceCoeffReal p uStar u) x

/-- Linear source coefficients are `O(L2(phi))`. -/
theorem paper3LinearEllipticSourceCoeffReal_l2
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ)
    (hphi : MemLp (paper3IntervalPerturbationProfile uStar u) 2
      (intervalMeasure 1))
    (hlin_meas : AEStronglyMeasurable
      (paper3IntervalEllipticLinearProfile p uStar u)
      (intervalMeasure 1)) :
    Summable (fun k =>
      (paper3LinearEllipticSourceCoeffReal p uStar u k) ^ 2) ∧
    Real.sqrt (∑' k,
      (paper3LinearEllipticSourceCoeffReal p uStar u k) ^ 2) ≤
      2 * |p.ν * paper3PowerDeriv p.γ uStar| *
        Real.sqrt (∫ x in (0 : ℝ)..1,
          (paper3IntervalPerturbationProfile uStar u x) ^ 2) := by
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalEllipticLinearProfile p uStar u x| ≤
        |p.ν * paper3PowerDeriv p.γ uStar| *
          |paper3IntervalPerturbationProfile uStar u x| := by
    intro x _
    simp [paper3IntervalEllipticLinearProfile, abs_mul, mul_assoc]
  simpa [paper3LinearEllipticSourceCoeffReal] using
    (cosineCoeffs_l2_norm_le_of_pointwise_mul
      (B := |p.ν * paper3PowerDeriv p.γ uStar|)
      (abs_nonneg _) hphi hlin_meas hpoint)



end

end Chemotaxis.Paper3
