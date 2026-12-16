/-
  Constant-extension adapter: bridge from paper-faithful subtype hypotheses
  to the spectral chain's Continuous (lift ...) requirements.

  The spectral chain (IntervalPicardLimitRestart, IntervalPicardLimitTimeNhd,
  IntervalPicardLimitSourceData) takes `Continuous (intervalDomainLift u₀)` and
  `Continuous (logisticLifted p (D.u s))`. Both are FALSE for positive data
  (the zero-extension lift is discontinuous at boundary endpoints).

  The paper (Section 2.2) works on C(Ω̄) = [0,1]. The semigroup S(t) acts on
  C(Ω̄), and S(t)f only depends on f|_{[0,1]}.

  This file provides the adapter: from `Continuous u₀` (subtype, = C(Ω̄)),
  construct the constant extension `constExtend u₀` (globally continuous),
  call the spectral chain with `constExtend` in place of `lift`, and transfer
  results back to `lift` via the agreement on [0,1].

  The key property: `intervalFullSemigroupOperator t (constExtend f) x =
  intervalFullSemigroupOperator t (lift f) x` because the kernel integral
  is over [0,1] where both agree.
-/
import Chemotaxis.Paper2.IntervalPicardLimitSourceData
import Chemotaxis.Paper2.IntervalDomainLimitSourceRepresentation
import Chemotaxis.PDE.Interval.IntervalDomainContinuousExtension
import Chemotaxis.Paper2.IntervalDomainRestartPackaging

open Chemotaxis.Paper2

open Set Filter Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted intervalGradientDuhamelMap)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalMildPicard (GradientMildSolutionData)
open Chemotaxis.IntervalMildPicardRegularity (logisticSourceFun)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalPicardLimitRestartWeak (DuhamelSourceL1ContOn)
open Chemotaxis.IntervalMildRegularityBootstrap
  (GradientMildHalfStepRestartData HasRestartCosineRepresentations
   hasRestartCosineRepresentations_of_gradientMildHalfStepRestartData)

noncomputable section

namespace Chemotaxis.Paper2.ConstExtendConversion


/-- **Constant extension of the logistic source is globally continuous.**
`intervalLogisticSource p (D.u s)` is continuous on the compact subtype
(composition of continuous functions). Its constant extension is globally
continuous (constant outside [0,1], continuous on [0,1], values match at
endpoints). -/
theorem logisticSource_constExtend_continuous
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    {s : ℝ} (hs : 0 < s) (hsT : s ≤ D.T) :
    Continuous (intervalDomainConstExtend (intervalLogisticSource p (D.u s))) := by
  apply constExtend_continuous
  -- intervalLogisticSource p (D.u s) = fun x => (D.u s x) * (p.a - p.b * (D.u s x) ^ p.α)
  have hcu : Continuous (D.u s) := D.hcont s hs hsT
  unfold intervalLogisticSource
  exact hcu.mul
    (continuous_const.sub (continuous_const.mul (hcu.rpow_const (fun _ => Or.inr p.hα.le))))


end Chemotaxis.Paper2.ConstExtendConversion
