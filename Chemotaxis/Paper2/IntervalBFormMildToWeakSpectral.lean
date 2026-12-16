import Chemotaxis.Paper2.IntervalBFormMildToWeak
import Chemotaxis.PDE.Interval.IntervalFullKernelInterchange
import Chemotaxis.PDE.Interval.RegularityBootstrap
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Chemotaxis.PDE.Interval.CosineSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann

open MeasureTheory
open scoped Topology

noncomputable section

namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart

open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs)
open Chemotaxis.IntervalSemigroupNeumann

/-- Raw test coefficient against the Neumann cosine mode. -/
def cosineTestCoeff (φ : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, cosineMode n x * φ x










/-!
Precise remaining stall for the cron2 interface:
`intervalFullSemigroupOperator_spectralTestedWeak_hasDerivAt` proves the
homogeneous semigroup tested identity from the cosine spectral form.  To turn it
into `TruncatedMildSemigroupWeakAfterBNDualityOn`, the repo still needs the
Duhamel assembly lemma that applies this identity to the initial, logistic, and
chemotaxis legs, including the time-integral endpoint term and the two
spatial integral/tsum interchanges recorded as `hvalue_series` and
`hlap_series` above.  This file does not assume that final interface as a
hypothesis.
-/

end Chemotaxis.Paper2.BFormPositiveDatumNegPart
