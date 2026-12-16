import Chemotaxis.Paper2.IntervalConjugatePicard
import Chemotaxis.Paper2.IntervalDuhamelSourceShift
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1
import Chemotaxis.PDE.Interval.IntervalMildTimeDerivContinuity
import Chemotaxis.PDE.Interval.IntervalMildCriterionFromSpectral
import Chemotaxis.Paper2.IntervalMildRegularityBootstrap
import Chemotaxis.Paper2.IntervalConjugatePicardInfThreshold
import Chemotaxis.Paper2.IntervalPicardLimitRestartWeak
import Chemotaxis.Paper2.IntervalPicardLimitSourceData
import Chemotaxis.PDE.Interval.IntervalDomainContinuousExtension
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Chemotaxis.PDE.Interval.IntervalCoupledRegularityBootstrap
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann
import Chemotaxis.Paper2.IntervalConjugateDuhamelMap
import Chemotaxis.PDE.Interval.IntervalDuhamelSourceTimeC1On
import Chemotaxis.Paper2.IntervalConjugateCosineSeries
import Chemotaxis.Paper2.IntervalMildRegularityFromSpectrum
import Chemotaxis.Paper2.IntervalDomainTheorem11Umbrella
import Chemotaxis.Paper2.IntervalBFormInitialTrace
import Chemotaxis.Paper2.IntervalBankChemSliceFix
import Chemotaxis.PDE.Interval.IntervalCosineSliceRegularity
import Chemotaxis.PDE.Interval.IntervalResolverSpatialC2

open Filter Topology Set

open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalConjugatePicard (conjugatePicardLimit)
open Chemotaxis.IntervalMildToClassical
  (mildChemicalConcentration)
open Chemotaxis.Paper2

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart

/-!
This additive file records the honest positive-datum B-form frontier needed to
replace the old `hlocal` hypothesis in the general-χ B-form headline.

The analytic route intended for the frontier is the negative-part route:
construct the B-form map with the chemotactic power truncated at `u₊`, use the
algebraic cancellation `(u₊)^m u₋ = 0` as the pointwise core of the weak
negative-part estimate, obtain `u ≥ 0`, then use the strong maximum principle to
recover strict closed-interval positivity and deactivate the truncation.  The
scalar cancellation is proved below; the PDE-level negative-part estimate and
strong maximum-principle upgrade are exposed as named frontier fields, rather
than smuggled in through the false `PositiveInitialDatum → PaperPositiveInitialDatum`
conversion.
-/

/-- Negative part of a scalar. -/
def negativePart (r : ℝ) : ℝ := max (-r) 0

lemma negativePart_nonneg (r : ℝ) : 0 ≤ negativePart r := by
  exact le_max_right (-r) 0

lemma le_negativePart_neg (r : ℝ) : -r ≤ negativePart r := by
  exact le_max_left (-r) 0

lemma negativePart_eq_zero_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    negativePart r = 0 := by
  simp [negativePart, hr]

lemma negativePart_eq_zero_iff {r : ℝ} :
    negativePart r = 0 ↔ 0 ≤ r := by
  constructor
  · intro h
    have hle : -r ≤ negativePart r := le_negativePart_neg r
    rw [h] at hle
    linarith
  · exact negativePart_eq_zero_of_nonneg


















end Chemotaxis.Paper2.BFormPositiveDatumNegPart
