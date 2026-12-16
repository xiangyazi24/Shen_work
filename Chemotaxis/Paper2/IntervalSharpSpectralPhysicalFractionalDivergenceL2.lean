import Chemotaxis.Paper2.IntervalSharpSpectralCalculus
import Chemotaxis.Paper2.IntervalNeumannHeatGradientL2

/-!
# Physical sine-Parseval realization of sharp fractional divergence decay

This is the physical `L^2([0,1])` realization of the `q = 2` branch of
Paper 2, Lemma 2.4.  The output is the explicit sine series obtained by
applying `(1 - Delta) ^ sigma` to the derivative of the shifted Neumann heat
series.
-/

open MeasureTheory

noncomputable section

namespace Chemotaxis.Paper2.IntervalSharpSpectralPhysicalFractionalDivergenceL2

open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.Paper2.IntervalSharpSpectralCalculus
open Chemotaxis.IntervalNeumannHeatGradientL2
open Chemotaxis.IntervalNeumannFullKernel

/-- Real sine amplitude of
`(1 - Delta)^sigma div exp(-t(omega - Delta_N))`. -/
def intervalShiftOneFractionalDivergenceAmp
    (omega sigma t : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  shiftedNeumannEigenvalue 1 n ^ sigma *
    Chemotaxis.Paper3.unitIntervalNeumannSpectrum.eigenvalue n ^
      (1 / 2 : ℝ) *
    Real.exp (-(shiftedNeumannEigenvalue omega n * t)) * a n
















end Chemotaxis.Paper2.IntervalSharpSpectralPhysicalFractionalDivergenceL2
