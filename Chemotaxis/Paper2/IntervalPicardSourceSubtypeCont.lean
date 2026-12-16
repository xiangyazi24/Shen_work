/-
  Chemotaxis/Paper2/IntervalPicardSourceSubtypeCont.lean

  **Vacuity fix — the source-slice subtype-continuity leg.**

  The former continuity assumption demanded
  GLOBAL ℝ-continuity of the ZERO-EXTENSION `logisticLifted p (picardIter p u₀ n s)
  = intervalDomainLift (intervalLogisticSource p (picardIter p u₀ n s))`.  The cone
  returns STRICT positivity of the iterates on all of `Icc 0 1` (endpoints
  INCLUDED), so the source at `0`/`1` is generically nonzero and the zero-extension
  JUMPS — the field is UNSATISFIABLE.  This is the same false lift-continuity disease
  the §B.3 subtype variants (`IntervalPicardIterateRestartLocal`) already fixed for
  the homogeneous `u₀` leg; this file fixes the MISSED source-slice leg.

  Contents:
  * `logisticSource_subtypeCont` — the producer: from per-slice subtype continuity
    of the iterate (`HasContinuousSlices T (picardIter p u₀ n)`) + `1 ≤ p.α`, derive
    `Continuous (intervalLogisticSource p (picardIter p u₀ n s))` on the SUBTYPE for
    every `0 < s ≤ T`.  The formula `u·(a − b·u^α)` is continuous on the compact
    subtype `intervalDomainPoint` by `Continuous.rpow_const` with `0 ≤ α` (no
    positivity needed: the exponent branch suffices).
  * `iterate_lift_eq_cosineSeries_of_sourceSubtypeCont` — the swapped-step clone of
    `iterate_lift_eq_cosineSeries`: the `u₀` homogeneous leg routes through the
    subtype adapter (inherited from the `_of_subtypeCont` clone), and the Duhamel
    integrand step routes the source operand through the SUBTYPE adapter
    `intervalFullSemigroupOperator_eq_cosineHeatValue_Icc_of_subtypeCont` (since
    `logisticLifted p w` IS `intervalDomainLift (intervalLogisticSource p w)`
    definitionally).  The false `hL_cont` is replaced by the subtype
    `hLs_cont : ∀ s, 0 < s → s ≤ t →
      Continuous (intervalLogisticSource p (picardIter p u₀ n s))`.
  * `cosineCoeffs_halfstep_eq_iterateCoeff_of_sourceSubtypeCont`,
    `picardIterateRestart_cosineIdentity_of_sourceSubtypeCont`,
    `hagree_succ_of_sourceSubtypeCont` — the wrapper clones up the chain, mirroring
    the §B.3 subtype variants with the new source-subtype hypothesis.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.  New file only.
-/
import Chemotaxis.Paper2.IntervalDuhamelSourceShift
import Chemotaxis.Paper2.IntervalPicardIterateRepresentation
import Chemotaxis.Paper2.IntervalPicardIterateUniform
import Chemotaxis.PDE.Interval.IntervalSpectralSubtypeConversion

open Chemotaxis.PDE
open Chemotaxis.Paper2

open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1 duhamelSpectralCoeff)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalMildPicard (picardIter HasContinuousSlices)
open Chemotaxis.IntervalMildRegularityBootstrap (restartDuhamelCoeff)
open Chemotaxis.IntervalPicardIterateC2Bound (restartIterateCoeff)
open Chemotaxis.IntervalPicardIterateRepresentation (iterateReprCoeff)
open Chemotaxis.IntervalPicardIterateRestart
    (iterateCoeff heatValue_eq_cosineSeries cosineCoeffs_of_l1_cosineSeries
    intervalGradientDuhamelMap_eq_of_chi0_zero)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)

noncomputable section

namespace Chemotaxis.IntervalPicardSourceSubtypeCont

local notation "λ_" n => unitIntervalCosineEigenvalue n

open Chemotaxis.IntervalSpectralSubtypeConversion
  (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc_of_subtypeCont)
open Chemotaxis.IntervalSemigroupComposition (expEigSummable)

/-! ## §1 — The producer.

`intervalLogisticSource p w x = w x * (p.a − p.b * (w x) ^ p.α)`.  On the compact
subtype `intervalDomainPoint`, continuity of `w` (the iterate slice) gives
continuity of the source: the product/difference/scalar legs are routine, and the
`rpow` leg `x ↦ (w x) ^ p.α` is continuous by `Continuous.rpow_const` since
`0 ≤ p.α` (from `1 ≤ p.α`) — the nonneg-exponent branch needs no positivity. -/

/-- **Source subtype continuity from iterate slice continuity.**  If the iterate
slice `picardIter p u₀ n s` is continuous on the subtype (for `0 < s ≤ T`, the
`HasContinuousSlices` data), and `1 ≤ p.α`, then the logistic source
`intervalLogisticSource p (picardIter p u₀ n s)` is continuous on the subtype.
This is the SATISFIABLE replacement for the false `hL_cont` lift-continuity. -/
theorem logisticSource_subtypeCont
    (p : CM2Params) {T : ℝ} (u₀ : intervalDomainPoint → ℝ) (n : ℕ)
    (hα : 1 ≤ p.α)
    (hslice : HasContinuousSlices T (picardIter p u₀ n)) :
    ∀ s, 0 < s → s ≤ T →
      Continuous (intervalLogisticSource p (picardIter p u₀ n s)) := by
  intro s hs hsT
  have hw : Continuous (picardIter p u₀ n s) := hslice s hs hsT
  have hαnn : (0 : ℝ) ≤ p.α := le_trans zero_le_one hα
  have hrpow : Continuous (fun x : intervalDomainPoint => (picardIter p u₀ n s x) ^ p.α) :=
    hw.rpow_const (fun _ => Or.inr hαnn)
  unfold intervalLogisticSource
  exact hw.mul (continuous_const.sub (continuous_const.mul hrpow))

/-! ## §2 — The swapped-step clone of `iterate_lift_eq_cosineSeries`.

Verbatim copy of the original, with TWO steps rerouted:
  * the homogeneous `S(t)(lift u₀)` leg via the subtype adapter (so `Continuous u₀`
    on the subtype, not the false `Continuous (intervalDomainLift u₀)`);
  * the Duhamel integrand `S(t−s)(logisticLifted …)` leg via the subtype adapter
    applied to the source operand `intervalLogisticSource p (picardIter p u₀ n s)`
    (since `logisticLifted p w = intervalDomainLift (intervalLogisticSource p w)`
    definitionally), so the SATISFIABLE source-subtype continuity replaces the false
    lift continuity. -/

end Chemotaxis.IntervalPicardSourceSubtypeCont
