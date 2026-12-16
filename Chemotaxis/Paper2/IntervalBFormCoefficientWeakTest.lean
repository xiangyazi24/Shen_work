import Chemotaxis.Paper2.IntervalBFormMildToWeakSpectral
import Chemotaxis.Paper2.IntervalBFormNegativePartEnergy
import Chemotaxis.Paper2.IntervalBFormRegularNegativePartEnergy
import Chemotaxis.Paper2.IntervalBFormTruncatedPicard
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1

open Chemotaxis.PDE
open Chemotaxis.Paper2

open MeasureTheory Set
open scoped BigOperators Topology

open Chemotaxis.IntervalDomain
  (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalSourceCoefficientTimeC1 (localRestartCoeff)
open Chemotaxis.CosineSpectrum (cosineMode)

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart




/-- Summed tested ODE:
from `a'_k = -λ_k a_k + src_k`, after testing by `φ̂_k` and summing, the
Laplacian sum moves to the left. -/
theorem coefficient_tested_ode_tsum
    {a adot src φhat : ℕ → ℝ}
    (hode : ∀ k, adot k = -unitIntervalCosineEigenvalue k * a k + src k)
    (hlap : Summable (fun k => unitIntervalCosineEigenvalue k * a k * φhat k))
    (hsrc : Summable (fun k => src k * φhat k)) :
    (∑' k : ℕ, adot k * φhat k)
      + (∑' k : ℕ, unitIntervalCosineEigenvalue k * a k * φhat k)
        =
      ∑' k : ℕ, src k * φhat k := by
  classical
  have hsum :
      (∑' k : ℕ, adot k * φhat k)
        =
      -(∑' k : ℕ, unitIntervalCosineEigenvalue k * a k * φhat k)
        + (∑' k : ℕ, src k * φhat k) := by
    calc
      (∑' k : ℕ, adot k * φhat k)
          =
        ∑' k : ℕ,
          (-(unitIntervalCosineEigenvalue k * a k * φhat k)
            + src k * φhat k) := by
            exact tsum_congr (fun k => by
              rw [hode k]
              ring)
      _ =
          (∑' k : ℕ,
            -(unitIntervalCosineEigenvalue k * a k * φhat k))
            + (∑' k : ℕ, src k * φhat k) := by
            exact Summable.tsum_add hlap.neg hsrc
      _ =
          -(∑' k : ℕ, unitIntervalCosineEigenvalue k * a k * φhat k)
            + (∑' k : ℕ, src k * φhat k) := by
            rw [tsum_neg]
  rw [hsum]
  ring

/-- Coefficient-route data for the single test `φ = -u_-(t)`.  The analytic
work is isolated in the three tested-pairing fields: time Leibniz/tsum
interchange, full-series gradient IBP, and source-pairing identification. -/
structure NegativePartCoefficientWeakTestData
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) where
  coeff : ℕ → ℝ
  coeffTimeDeriv : ℕ → ℝ
  sourceCoeff : ℕ → ℝ
  coeff_ode :
    ∀ k, coeffTimeDeriv k =
      -unitIntervalCosineEigenvalue k * coeff k + sourceCoeff k
  lap_summable :
    Summable (fun k : ℕ =>
      unitIntervalCosineEigenvalue k * coeff k *
        cosineTestCoeff (negativePartTest u t) k)
  source_summable :
    Summable (fun k : ℕ =>
      sourceCoeff k * cosineTestCoeff (negativePartTest u t) k)
  time_leibniz_tsum :
    (∫ x,
        intervalDomainLift
            (fun z : intervalDomainPoint =>
              intervalDomain.timeDeriv u t z) x * negativePartTest u t x
        ∂ intervalMeasure 1)
      =
    ∑' k : ℕ, coeffTimeDeriv k *
      cosineTestCoeff (negativePartTest u t) k
  gradient_ibp_tsum :
    (∫ x,
        deriv (intervalDomainLift (u t)) x * deriv (negativePartTest u t) x
        ∂ intervalMeasure 1)
      =
    ∑' k : ℕ, unitIntervalCosineEigenvalue k * coeff k *
      cosineTestCoeff (negativePartTest u t) k
  source_pairing :
    (∑' k : ℕ, sourceCoeff k * cosineTestCoeff (negativePartTest u t) k)
      =
    p.χ₀ *
      (∫ x,
        truncatedChemFluxLifted p (u t) x
          * deriv (negativePartTest u t) x
        ∂ intervalMeasure 1)
      + (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
        ∂ intervalMeasure 1)

/-- The coefficient route gives the negative-part weak identity, without using
the mild-to-classical bridge. -/
theorem negativePartWeakTestIdentityAt_of_coefficientData
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ} {t : ℝ}
    (H : NegativePartCoefficientWeakTestData p u t) :
    NegativePartWeakTestIdentityAt p u t := by
  classical
  let φhat : ℕ → ℝ := fun k => cosineTestCoeff (negativePartTest u t) k
  have htested :=
    coefficient_tested_ode_tsum
      (a := H.coeff) (adot := H.coeffTimeDeriv)
      (src := H.sourceCoeff) (φhat := φhat)
      H.coeff_ode H.lap_summable H.source_summable
  unfold NegativePartWeakTestIdentityAt
  calc
    (∫ x,
        intervalDomainLift
            (fun z : intervalDomainPoint =>
              intervalDomain.timeDeriv u t z) x * negativePartTest u t x
        ∂ intervalMeasure 1)
      + (∫ x,
          deriv (intervalDomainLift (u t)) x * deriv (negativePartTest u t) x
          ∂ intervalMeasure 1)
        =
      (∑' k : ℕ, H.coeffTimeDeriv k * φhat k)
        + (∑' k : ℕ,
            unitIntervalCosineEigenvalue k * H.coeff k * φhat k) := by
          rw [H.time_leibniz_tsum, H.gradient_ibp_tsum]
    _ = ∑' k : ℕ, H.sourceCoeff k * φhat k := htested
    _ =
      p.χ₀ *
        (∫ x,
          truncatedChemFluxLifted p (u t) x
            * deriv (negativePartTest u t) x
          ∂ intervalMeasure 1)
        + (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
          ∂ intervalMeasure 1) := H.source_pairing



/-- Coefficient-route data specialized to the faithful truncated Picard limit. -/
abbrev TruncatedNegativePartCoefficientWeakTestData
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀) (t : ℝ) : Type :=
  NegativePartCoefficientWeakTestData p
    (truncatedConjugatePicardLimit p u₀ DT.T) t

/-- ATOM A1: coefficient-route weak identity for the negative-part test at the
truncated Picard limit. -/
theorem truncatedNegativePartWeakTestIdentityAt_of_coefficientData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {DT : TruncatedConjugateMildExistenceData p u₀} {t : ℝ}
    (H : TruncatedNegativePartCoefficientWeakTestData p DT t) :
    NegativePartWeakTestIdentityAt p
      (truncatedConjugatePicardLimit p u₀ DT.T) t :=
  negativePartWeakTestIdentityAt_of_coefficientData H

end Chemotaxis.Paper2.BFormPositiveDatumNegPart
