/-
Reduced limit regularity hypotheses. The population equation follows from the
restart identity and the regularity of the supplied families.
-/
import Chemotaxis.Paper2.IntervalDomainMildLocalChi0
import Chemotaxis.Paper2.IntervalPicardLimitRestartWeak
import Chemotaxis.Paper2.IntervalPicardLimitSourceData
import Chemotaxis.Paper2.IntervalDomainLimitSourceRepresentation
import Chemotaxis.PDE.Interval.IntervalMildTimeDerivContinuity
import Chemotaxis.Paper2.IntervalDomainClampedSourceRepresentation
import Chemotaxis.Paper2.IntervalPicardLimitTimeNhdSubtype
import Chemotaxis.Paper2.IntervalDomainLimitSourceRepresentation

open Chemotaxis.PDE

open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.IntervalMildPicard (GradientMildSolutionData)
open Chemotaxis.IntervalMildToClassical (mildChemicalConcentration)
open Chemotaxis.IntervalMildPicardRegularity (logisticSourceFun)
open Chemotaxis.IntervalMildTimeDerivContinuity (HasTimeNeighborhoodSpectralAgreement)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff)
open Chemotaxis.IntervalPicardLimitRestartWeak (DuhamelSourceL1Cont DuhamelSourceL1ContOn)
open Chemotaxis.IntervalDomainLimitSourceRepresentation
  (limitSource_duhamelSourceTimeC1_of_representation)
open Chemotaxis.Paper2.TimeNhdSubtype (Hu_of_restart_localized_of_subtypeCont)
open Chemotaxis.IntervalDomain (intervalDomainConstExtend constExtend_continuous)
open Chemotaxis.Paper2
open Chemotaxis.Paper2.MildLocalChi0 (LimitRegularityHypotheses)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.CosineSpectrum (cosineMode)

noncomputable section

namespace Chemotaxis.Paper2.LimitRegularity

/-! ## The reduced residual ledger (drops the now-derivable `Hu`) -/

/-- **`ReducedLimitRegularityHypotheses p u₀ D`** — `LimitRegularityHypotheses` with the
`Hu : HasTimeNeighborhoodSpectralAgreement D.T D.u` field deleted.

`Hu` is no longer a frontier residual: it is derivable from the remaining fields
via the time-localized restart identity (`TimeNhdLocalized.Hu_of_restart_localized`),
with the weak-source package `hsrc0 : DuhamelSourceL1ContOn … D.T` now carried
directly as a ledger field.  Every field below also appears verbatim in
`LimitRegularityHypotheses`; this structure is strictly smaller (one fewer named
hypothesis). -/
structure ReducedLimitRegularityHypotheses
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    (D : GradientMildSolutionData p u₀) where
  -- structural regime parameters
  hα : 1 ≤ p.α
  ha : 0 ≤ p.a
  hb : 0 ≤ p.b
  -- H1 datum data
  hu₀_cont : Continuous u₀
  M₀ : ℝ
  hu₀_bound : ∀ k, |cosineCoeffs (intervalDomainLift u₀) k| ≤ M₀
  -- mild fixed-point (= D.hmild)
  hfix : ∀ t, 0 < t → t < D.T → ∀ x : ℝ, (hx : x ∈ Set.Icc (0:ℝ) 1) →
    intervalDomainLift (D.u t) x = intervalGradientDuhamelMap p u₀ D.u t ⟨x, hx⟩
  -- weak limit-source package (horizon-bounded; feeds the localized restart route)
  hsrc0 : Chemotaxis.IntervalPicardLimitRestartBdd.DuhamelSourceBddOn
    (Chemotaxis.IntervalPicardLimitBddConstruction.patchedSource p u₀ D.u) D.T
  -- K2 spatial slice bounds (per time slice)
  Msup : ℝ
  -- per-slice cosine representation (replaces the unsatisfiable global-`C²` field
  -- `hC2t`; fed into the source-decay machinery via
  -- `IntervalDomainLimitSourceRepresentation`)
  bc : ℝ → ℕ → ℝ
  hbsum : ∀ σ, 0 < σ → σ < D.T → Summable (fun n => unitIntervalCosineEigenvalue n * |bc σ n|)
  hagree : ∀ σ, 0 < σ → σ < D.T → Set.EqOn (intervalDomainLift (D.u σ))
    (fun x => ∑' n, bc σ n * cosineMode n x) (Set.Icc (0 : ℝ) 1)
  hpost : ∀ σ, 0 < σ → σ < D.T → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (D.u σ) x
  hubt : ∀ σ, 0 < σ → σ < D.T → ∀ x ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (D.u σ) x ≤ Msup
  -- K2 gradient/Hessian bounds, PER-COMPACT (the satisfiable form)
  hG1t : ∀ a' b', 0 < a' → b' < D.T → ∃ G1, ∀ σ ∈ Set.Icc a' b',
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (intervalDomainLift (D.u σ)) x| ≤ G1
  hG2t : ∀ a' b', 0 < a' → b' < D.T → ∃ G2, ∀ σ ∈ Set.Icc a' b',
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv (intervalDomainLift (D.u σ))) x| ≤ G2
  hN0t : ∀ σ, 0 < σ → σ < D.T → deriv (intervalDomainLift (D.u σ)) 0 = 0
  hN1t : ∀ σ, 0 < σ → σ < D.T → deriv (intervalDomainLift (D.u σ)) 1 = 0
  -- K1 source-coefficient time-C¹ data (UNSHIFTED, localized to (0,T))
  adott : ℝ → ℕ → ℝ
  hderivt : ∀ σ, 0 < σ → σ < D.T → ∀ k, HasDerivAt
    (fun r => cosineCoeffs
      (logisticSourceFun p.a p.b p.α (intervalDomainLift (D.u r))) k)
    (adott σ k) σ
  hadotcontt : ∀ k, ContinuousOn (fun σ => adott σ k) (Set.Ioo 0 D.T)
  hMdott : ∀ a' b', 0 < a' → b' < D.T → ∃ Mdot, ∀ σ ∈ Set.Icc a' b',
    ∀ k, |adott σ k| ≤ Mdot
  -- H3 slice continuity
  hLc : ∀ t, 0 < t → t < D.T →
    ∀ s, 0 < s → s ≤ t → Continuous (intervalLogisticSource p (D.u s))
  -- ===== frontier residuals (Hu NO LONGER carried) =====
  hpde_u :
    ∀ t x, 0 < t → t < D.T → x ∈ intervalDomain.inside →
      intervalDomain.timeDeriv D.u t x =
        intervalDomain.laplacian (D.u t) x
          - p.χ₀ * intervalDomain.chemotaxisDiv p (D.u t)
              (mildChemicalConcentration p D.u t) x
          + D.u t x * (p.a - p.b * (D.u t x) ^ p.α)
  -- per-`t₀` clamped resolver-source witness (retyped from the unsatisfiable global
  -- `DuhamelSourceTimeC1`; see `IntervalDomainMildLocalChi0.Hvsrc` field doc)
  Hvsrc : ∀ t₀, 0 < t₀ → t₀ < D.T →
    ∃ (aC : ℝ → ℕ → ℝ) (_ : DuhamelSourceTimeC1 aC) (W : Set ℝ),
      W ∈ 𝓝 t₀ ∧
      (∀ s ∈ W, ∀ k, aC s k = (intervalNeumannResolverSourceCoeff p (D.u s) k).re)
  Hvpos : ∀ t, 0 < t → t < D.T → ∀ x : intervalDomainPoint,
    0 < mildChemicalConcentration p D.u t x

/-! ## Discharging `Hu` from the reduced ledger families -/

/-- **`Hu` from the reduced ledger.**  Discharges
`HasTimeNeighborhoodSpectralAgreement D.T D.u` from the TIME-LOCALIZED ledger data
via the SUBTYPE-CONTINUITY variant
`TimeNhdSubtype.Hu_of_restart_localized_of_subtypeCont`.

`TimeNhdLocalized.Hu_of_restart_localized` requires
`hu₀_cont : Continuous (intervalDomainLift u₀)` — continuity of the ZERO-extension
lift — which is FALSE for positive initial data (the lift jumps from `u₀ > 0` at
the Neumann endpoints to `0` outside `[0,1]`).  The ledger carries only SUBTYPE
continuity `Continuous u₀` (`I.hu₀_cont`), so that localized theorem is not
directly applicable.

The subtype variant `Hu_of_restart_localized_of_subtypeCont` routes the whole
restart chain through the adapter `limit_lift_eq_cosineSeries_of_subtypeCont`
(`IntervalPicardLimitRestartWeak`), which replaces the false
`Continuous (intervalDomainLift u₀)` by the paper-faithful `Continuous u₀` plus
the globally-continuous `intervalDomainConstExtend` slice continuity.  The
ledger's `I.hLc` (subtype continuity of `intervalLogisticSource p (D.u s)`) is
bridged to that constExtend form via `constExtend_continuous`.  No residual
`sorry`. -/
theorem Hu_of_reduced
    {p : CM2Params} (hχ0 : p.χ₀ = 0) {u₀ : intervalDomainPoint → ℝ}
    {D : GradientMildSolutionData p u₀}
    (I : ReducedLimitRegularityHypotheses p u₀ D) :
    HasTimeNeighborhoodSpectralAgreement D.T D.u :=
  -- subtype-continuity variant: ledger carries `Continuous u₀` (subtype) and
  -- subtype continuity of `intervalLogisticSource p (D.u s)`; the latter is
  -- bridged to the globally-continuous constExtend form via `constExtend_continuous`.
  Hu_of_restart_localized_of_subtypeCont hχ0 D.u I.hα I.ha I.hb I.hu₀_cont
    I.hu₀_bound I.hfix I.hsrc0 I.bc I.hbsum I.hagree I.hpost I.hubt
    I.hG1t I.hG2t I.adott I.hderivt I.hadotcontt I.hMdott
    (fun t ht htT s hs hst =>
      constExtend_continuous (I.hLc t ht htT s hs hst))

/-! ## Reduced ledger ⟹ full ledger -/

/-- **The reduced ledger reconstitutes the full `LimitRegularityHypotheses`.**
Every field is copied over verbatim except `Hu`, which is reconstructed by
`Hu_of_reduced`.  This is the net ledger reduction: the `χ₀ = 0` mild-local
wiring now needs one fewer named frontier residual. -/
def limitRegularityHypotheses_of_reduced
    {p : CM2Params} (hχ0 : p.χ₀ = 0) {u₀ : intervalDomainPoint → ℝ}
    {D : GradientMildSolutionData p u₀}
    (I : ReducedLimitRegularityHypotheses p u₀ D) :
    LimitRegularityHypotheses p u₀ D where
  hα := I.hα
  ha := I.ha
  hb := I.hb
  hu₀_cont := I.hu₀_cont
  M₀ := I.M₀
  hu₀_bound := I.hu₀_bound
  hfix := I.hfix
  hsrc0 := I.hsrc0
  Msup := I.Msup
  bc := I.bc
  hbsum := I.hbsum
  hagree := I.hagree
  hpost := I.hpost
  hubt := I.hubt
  hG1t := I.hG1t
  hG2t := I.hG2t
  hN0t := I.hN0t
  hN1t := I.hN1t
  adott := I.adott
  hderivt := I.hderivt
  hadotcontt := I.hadotcontt
  hMdott := I.hMdott
  hLc := I.hLc
  hpde_u := I.hpde_u
  Hu := Hu_of_reduced hχ0 I
  Hvsrc := I.Hvsrc
  Hvpos := I.Hvpos

/-! ## Tighter top-level statements on the reduced ledger -/


/-! ## Tighter ledger: delete both `hpde_u` and `Hu` -/


end Chemotaxis.Paper2.LimitRegularity
