import Chemotaxis.Paper2.IntervalChiNegDirectClassical
import Chemotaxis.Paper2.IntervalTruncatedNegativePartEnergy
import Chemotaxis.Paper2.IntervalTruncatedStrictPositivityConstruction
import Chemotaxis.Paper2.IntervalUniformTruncatedMapCertificateDatum
import Chemotaxis.Paper2.IntervalDomainTheorem11ZeroChiPositiveLogistic

open Chemotaxis.Paper2

/-!
# Unconditional chi-negative and chi-nonpositive headlines

This is the final producer wiring: the faithful truncated map certificate,
negative-part energy, and matched-divergence Jensen producer feed the direct
classical closure.  The nonpositive headline then splits between this
strict-negative result and the existing holds zero-sensitivity branch.
-/

open Chemotaxis.IntervalDomain (intervalDomain)
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
  (UniformTruncatedConjugateMapCertificateData
   uniformTruncatedConjugateMapCertificateData_construction)
open Chemotaxis.Paper2.IntervalTruncatedEnergyConstruction
  (uniformTruncatedEnergyData_construction)

noncomputable section

namespace Chemotaxis.Paper2.IntervalChiNegTruncatedExistence

/-- The three independently verified faithful producers in their common
assembly record. -/
def uniformTruncatedHypotheses_construction
    (p : CM2Params) (hα : 1 ≤ p.α) (hγ : 1 ≤ p.γ) :
    UniformTruncatedHypotheses p := by
  let Hmap : UniformTruncatedConjugateMapCertificateData p :=
    uniformTruncatedConjugateMapCertificateData_construction hα hγ
  refine
    { mapCertificate := Hmap
      energy := ?_
      jensenStrictPos := ?_ }
  · exact uniformTruncatedEnergyData_construction p
  · exact uniformTruncatedJensenStrictPosData_construction p Hmap

/-- Fully produced strict-negative interval-domain Theorem 1.1.
Implied by
`Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic` .
-/
theorem paper2_chiNeg_of_positive_logistic
    (p : CM2Params) (hχ : p.χ₀ < 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (hα : 1 ≤ p.α) (hγ : 1 ≤ p.γ) :
    Theorem_1_1 intervalDomain p :=
  paper2_chiNeg p hχ ha hb hα hγ
    (uniformTruncatedHypotheses_construction p hα hγ)

/-- Fully produced nonpositive-sensitivity interval-domain Theorem 1.1. -/
theorem paper2_chiNonpos_of_positive_logistic
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (hα : 1 ≤ p.α) (hγ : 1 ≤ p.γ) :
    Theorem_1_1 intervalDomain p := by
  rcases lt_or_eq_of_le hχ with hneg | hzero
  · exact paper2_chiNeg_of_positive_logistic p hneg ha hb hα hγ
  · exact Chemotaxis.Paper2.intervalDomain_theorem_1_1_chiZero_of_positive_logistic
      p hzero ha hb hα hγ


end Chemotaxis.Paper2.IntervalChiNegTruncatedExistence
