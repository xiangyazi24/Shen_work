import Chemotaxis.Paper2.IntervalBFormNegativePartEnergy
import Chemotaxis.Paper2.IntervalBFormRegularFluxDuality

open Chemotaxis.Paper2

open Filter Topology Set MeasureTheory
open scoped Topology

open Chemotaxis.IntervalDomain
  (intervalDomain intervalDomainLift intervalMeasure intervalDomainPoint)
open Chemotaxis.IntervalConjugatePicard (conjugatePicardLimit)

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart

/-- Remaining semigroup weak identity after the concrete regular B_N identity
has been supplied for the single negative-part test at time `t`. -/
def NegativePartMildSemigroupWeakAfterFluxTestDuality
    (p : CM2Params) (T : ℝ) (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  TruncatedConjugateMildSolution p T u₀ u →
    ∀ t, 0 < t → t ≤ T →
      (∀ s, 0 < s → s < t →
        TruncatedBNDualityForTestAt p u t s (negativePartTest u t)) →
        NegativePartWeakTestIdentityAt p u t



/-- Standard chain-rule and bound data after inserting the single test
`φ = -u_-`.  The weak identity itself is supplied separately by the regular
mild-to-weak bridge above. -/
structure NegativePartEnergyEstimateRegularData
    (p : CM2Params) (T : ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (ell : ℝ) (E' : ℝ → ℝ) : Prop where
  neg_deriv_zero_on_pos :
    ∀ t, 0 < t → t ≤ T →
      ∀ᵐ x ∂ intervalMeasure 1,
        0 < intervalDomainLift (u t) x →
          deriv (negativePartLift (u t)) x = 0
  time_chain :
    ∀ t, 0 < t → t ≤ T →
      (∫ x,
          intervalDomainLift
              (fun z : intervalDomainPoint =>
                intervalDomain.timeDeriv u t z) x * negativePartTest u t x
          ∂ intervalMeasure 1)
        = (1 / 2 : ℝ) * E' t
  diffusion_chain :
    ∀ t, 0 < t → t ≤ T →
      (∫ x,
          deriv (intervalDomainLift (u t)) x * deriv (negativePartTest u t) x
          ∂ intervalMeasure 1)
        = negativePartDissipation u t
  diffusion_nonneg :
    ∀ t, 0 < t → t ≤ T → 0 ≤ negativePartDissipation u t
  reaction_bound :
    ∀ t, 0 < t → t ≤ T →
      (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
          ∂ intervalMeasure 1)
        ≤ ell * negativePartEnergy u t

theorem negativePart_half_energy_deriv_le_regular
    {p : CM2Params} {T ell : ℝ}
    {u : ℝ → intervalDomainPoint → ℝ} {E' : ℝ → ℝ}
    (H : NegativePartEnergyEstimateRegularData p T u ell E')
    {t : ℝ} (hweakTest : NegativePartWeakTestIdentityAt p u t)
    (ht : 0 < t) (htT : t ≤ T) :
    (1 / 2 : ℝ) * E' t ≤ ell * negativePartEnergy u t := by
  have htest := hweakTest
  have hchem_neg :
      (∫ x,
        truncatedChemFluxLifted p (u t) x
          * deriv (negativePartTest u t) x
        ∂ intervalMeasure 1) = 0 := by
    refine truncatedChemFluxLifted_mul_negDeriv_integral_eq_zero
      (p := p) (w := u t)
      (duNeg := fun x => deriv (negativePartTest u t) x) ?_
    filter_upwards [H.neg_deriv_zero_on_pos t ht htT] with x hx hpos
    change deriv (-negativePartLift (u t)) x = 0
    rw [deriv.neg]
    simp [hx hpos]
  have hmain :
      (1 / 2 : ℝ) * E' t + negativePartDissipation u t
        =
      (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
          ∂ intervalMeasure 1) := by
    calc
      (1 / 2 : ℝ) * E' t + negativePartDissipation u t
          =
        (∫ x,
            intervalDomainLift
                (fun z : intervalDomainPoint =>
                  intervalDomain.timeDeriv u t z) x * negativePartTest u t x
            ∂ intervalMeasure 1)
          + (∫ x,
              deriv (intervalDomainLift (u t)) x * deriv (negativePartTest u t) x
              ∂ intervalMeasure 1) := by
            rw [H.time_chain t ht htT, H.diffusion_chain t ht htT]
      _ =
          p.χ₀ *
            (∫ x,
              truncatedChemFluxLifted p (u t) x
                * deriv (negativePartTest u t) x
              ∂ intervalMeasure 1)
          + (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
              ∂ intervalMeasure 1) := htest
      _ = (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
              ∂ intervalMeasure 1) := by
            simp [hchem_neg]
  calc
    (1 / 2 : ℝ) * E' t
        ≤ (1 / 2 : ℝ) * E' t + negativePartDissipation u t := by
          linarith [H.diffusion_nonneg t ht htT]
    _ = (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
          ∂ intervalMeasure 1) := hmain
    _ ≤ ell * negativePartEnergy u t := H.reaction_bound t ht htT




end Chemotaxis.Paper2.BFormPositiveDatumNegPart
