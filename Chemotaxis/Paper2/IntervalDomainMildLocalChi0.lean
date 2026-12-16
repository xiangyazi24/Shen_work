/-
Local regularity at zero sensitivity. Localized spectral data identify the
population equation for the mild limit.
-/
import Chemotaxis.Paper2.IntervalPicardLimitSourceData
import Chemotaxis.Paper2.IntervalPicardLimitRestartWeak
import Chemotaxis.Paper2.IntervalRegularityCriteria
import Chemotaxis.Paper2.IntervalDomainConeQuantTransfer
import Chemotaxis.Paper2.IntervalDomainConstExtendConversion
import Chemotaxis.Paper2.IntervalDomainRestartPackaging
import Chemotaxis.Paper2.IntervalDomainPopulationEquationImplication

open Chemotaxis.PDE

open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint
    intervalDomainConstExtend constExtend_continuous)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.IntervalMildPicard (GradientMildSolutionData)
open Chemotaxis.IntervalMildPicardThreshold (gradientMildSolutionData_initialApproach)
open Chemotaxis.IntervalMildRegularityBootstrap
  (GradientMildHalfStepRestartData HasRestartCosineRepresentations
   hasRestartCosineRepresentations_of_gradientMildHalfStepRestartData)
open Chemotaxis.IntervalMildToClassical (mildChemicalConcentration)
open Chemotaxis.IntervalMildToLocalExistence
  (GradientMildClassicalCriterionCoreData)
open Chemotaxis.IntervalMildPicardRegularity (logisticSourceFun)
open Chemotaxis.IntervalMildTimeDerivContinuity (HasTimeNeighborhoodSpectralAgreement)
open Chemotaxis.IntervalResolverDirectTimeRegularity (HasResolverDirectSpectralData)
open Chemotaxis.IntervalPicardLimitRestartWeak (DuhamelSourceL1ContOn)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff)
open Chemotaxis.Paper2
open Chemotaxis.Paper2.ConeQuantTransfer
  (positiveInitialDatum_nonneg positiveInitialDatum_pos_somewhere)

noncomputable section

namespace Chemotaxis.Paper2.MildLocalChi0

/-! ## The honest residual ledger -/

/-- **`LimitRegularityHypotheses p u₀ D`** — the single grouped residual ledger for
the `χ₀ = 0` mild-local wiring.  It bundles (i) the named K1/K2 "limit
regularity" families that build the half-step restart package `R` via step 1
(`gradientMildHalfStepRestartData_for_limit`), together with (ii) the frontier
residuals not derivable from `R`/`rep(u)` at this layer (`hpde_u`, `Hu`, `Hvsrc`,
`Hvpos`).  Everything in this structure is a named, satisfiable
hypothesis (see the file header §"Satisfiability audit"); the structure IS the
project's honest residual frontier for the χ₀ = 0 sub-regime. -/
structure LimitRegularityHypotheses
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
  -- ===== frontier residuals (not derivable from R/rep(u) here) =====
  hpde_u :
    ∀ t x, 0 < t → t < D.T → x ∈ intervalDomain.inside →
      intervalDomain.timeDeriv D.u t x =
        intervalDomain.laplacian (D.u t) x
          - p.χ₀ * intervalDomain.chemotaxisDiv p (D.u t)
              (mildChemicalConcentration p D.u t) x
          + D.u t x * (p.a - p.b * (D.u t x) ^ p.α)
  Hu : HasTimeNeighborhoodSpectralAgreement D.T D.u
  -- **`Hvsrc` (per-`t₀` clamped form).**  Retyped from the unsatisfiable GLOBAL
  -- `DuhamelSourceTimeC1` (the canonical resolver source `ν·(D.u s)^γ` jumps at
  -- `s = D.T` because `picardLimit = 0` off `(0,T]`, so the global `hderiv` there is
  -- FALSE — see `IntervalResolverSourceTimeC1.lean` header).  The downstream
  -- consumer (`HasResolverDirectSpectralData`, now per-`t₀`) reads the package only
  -- at interior times, so the faithful field is a PER-`t₀` clamped witness: for each
  -- interior `t₀` a family `aC` with a `DuhamelSourceTimeC1 aC` package agreeing with
  -- the canonical resolver source coefficients on a window `W ∈ 𝓝 t₀`.  This IS
  -- satisfiable (soft-clamp the trajectory into a compact window `⊂ (0,T)`; see the
  -- Provider's witness producer), unlike the global field.  Fed to `Hv` via
  -- `RegularityFrontierAssembly.hasResolverDirectSpectralData_of_clamped_perT0`.
  Hvsrc : ∀ t₀, 0 < t₀ → t₀ < D.T →
    ∃ (aC : ℝ → ℕ → ℝ) (_ : DuhamelSourceTimeC1 aC) (W : Set ℝ),
      W ∈ 𝓝 t₀ ∧
      (∀ s ∈ W, ∀ k, aC s k = (intervalNeumannResolverSourceCoeff p (D.u s) k).re)
  Hvpos : ∀ t, 0 < t → t < D.T → ∀ x : intervalDomainPoint,
    0 < mildChemicalConcentration p D.u t x

/-! ## Reducing the `hpde_u` ledger field -/

/-- The `hpde_u` frontier field is produced from the same localized
spectral/restart/K1 data already carried by the χ₀ = 0 ledger.  This theorem
does not assume the `hpde_u` field itself. -/
theorem hpde_u_of_localized_limit_spectral_data
    {p : CM2Params} (hχ0 : p.χ₀ = 0)
    {u₀ : intervalDomainPoint → ℝ} {D : GradientMildSolutionData p u₀}
    (hα : 1 ≤ p.α) (ha : 0 ≤ p.a) (hb : 0 ≤ p.b)
    (hu₀_cont : Continuous u₀)
    {M₀ : ℝ} (hu₀_bound : ∀ k, |cosineCoeffs (intervalDomainLift u₀) k| ≤ M₀)
    (hfix : ∀ t, 0 < t → t < D.T → ∀ x : ℝ, (hx : x ∈ Set.Icc (0 : ℝ) 1) →
      intervalDomainLift (D.u t) x = intervalGradientDuhamelMap p u₀ D.u t ⟨x, hx⟩)
    (hsrc0 : Chemotaxis.IntervalPicardLimitRestartBdd.DuhamelSourceBddOn
      (Chemotaxis.IntervalPicardLimitBddConstruction.patchedSource p u₀ D.u) D.T)
    {Msup : ℝ}
    (bc : ℝ → ℕ → ℝ)
    (hbsum : ∀ σ, 0 < σ → σ < D.T →
      Summable (fun n => unitIntervalCosineEigenvalue n * |bc σ n|))
    (hagree : ∀ σ, 0 < σ → σ < D.T → Set.EqOn (intervalDomainLift (D.u σ))
      (fun x => ∑' n, bc σ n * cosineMode n x) (Set.Icc (0 : ℝ) 1))
    (hpost : ∀ σ, 0 < σ → σ < D.T →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (D.u σ) x)
    (hubt : ∀ σ, 0 < σ → σ < D.T →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (D.u σ) x ≤ Msup)
    (hG1t : ∀ a' b', 0 < a' → b' < D.T → ∃ G1, ∀ σ ∈ Set.Icc a' b',
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (intervalDomainLift (D.u σ)) x| ≤ G1)
    (hG2t : ∀ a' b', 0 < a' → b' < D.T → ∃ G2, ∀ σ ∈ Set.Icc a' b',
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv (intervalDomainLift (D.u σ))) x| ≤ G2)
    (adott : ℝ → ℕ → ℝ)
    (hderivt : ∀ σ, 0 < σ → σ < D.T → ∀ k, HasDerivAt
      (fun r => cosineCoeffs
        (logisticSourceFun p.a p.b p.α (intervalDomainLift (D.u r))) k)
      (adott σ k) σ)
    (hadotcontt : ∀ k, ContinuousOn (fun σ => adott σ k) (Set.Ioo 0 D.T))
    (hMdott : ∀ a' b', 0 < a' → b' < D.T → ∃ Mdot, ∀ σ ∈ Set.Icc a' b',
      ∀ k, |adott σ k| ≤ Mdot)
    (hLc : ∀ t, 0 < t → t < D.T →
      ∀ s, 0 < s → s ≤ t → Continuous (intervalLogisticSource p (D.u s))) :
    ∀ t x, 0 < t → t < D.T → x ∈ intervalDomain.inside →
      intervalDomain.timeDeriv D.u t x =
        intervalDomain.laplacian (D.u t) x
          - p.χ₀ * intervalDomain.chemotaxisDiv p (D.u t)
              (mildChemicalConcentration p D.u t) x
          + D.u t x * (p.a - p.b * (D.u t x) ^ p.α) :=
  Chemotaxis.IntervalDomainPopulationEquation.mildSolution_pde_u_of_spectral p hχ0 D
    (Chemotaxis.Paper2.PopulationEquationImplication.hasSpectralPdeAgreement_of_localized_data
      hχ0 D.u hα ha hb hu₀_cont hu₀_bound hfix hsrc0
      bc hbsum hagree hpost hubt hG1t hG2t
      adott hderivt hadotcontt hMdott
      (fun t ht htT s hs hst =>
        constExtend_continuous (hLc t ht htT s hs hst)))

/-- Ledger-shaped version of `hpde_u_of_localized_limit_spectral_data`.
The proof deliberately projects only the localized source/spectral fields, not
`I.hpde_u`. -/
theorem hpde_u_of_hypotheses_localized_data
    {p : CM2Params} (hχ0 : p.χ₀ = 0) {u₀ : intervalDomainPoint → ℝ}
    {D : GradientMildSolutionData p u₀}
    (I : LimitRegularityHypotheses p u₀ D) :
    ∀ t x, 0 < t → t < D.T → x ∈ intervalDomain.inside →
      intervalDomain.timeDeriv D.u t x =
        intervalDomain.laplacian (D.u t) x
          - p.χ₀ * intervalDomain.chemotaxisDiv p (D.u t)
              (mildChemicalConcentration p D.u t) x
          + D.u t x * (p.a - p.b * (D.u t x) ^ p.α) :=
  hpde_u_of_localized_limit_spectral_data hχ0
    I.hα I.ha I.hb I.hu₀_cont I.hu₀_bound I.hfix I.hsrc0
    (Msup := I.Msup)
    I.bc I.hbsum I.hagree I.hpost I.hubt I.hG1t I.hG2t
    I.adott I.hderivt I.hadotcontt I.hMdott I.hLc

/-- The `Hu` time-neighborhood spectral-agreement field is produced from the
same localized restart/K1/K2 data already carried by the χ₀ = 0 ledger.  This
theorem does not assume the `I.Hu` field itself. -/
theorem Hu_of_hypotheses_localized_data
    {p : CM2Params} (hχ0 : p.χ₀ = 0) {u₀ : intervalDomainPoint → ℝ}
    {D : GradientMildSolutionData p u₀}
    (I : LimitRegularityHypotheses p u₀ D) :
    HasTimeNeighborhoodSpectralAgreement D.T D.u :=
  Chemotaxis.Paper2.TimeNhdSubtype.Hu_of_restart_localized_of_subtypeCont
    hχ0 D.u I.hα I.ha I.hb I.hu₀_cont I.hu₀_bound I.hfix I.hsrc0
    I.bc I.hbsum I.hagree I.hpost I.hubt I.hG1t I.hG2t
    I.adott I.hderivt I.hadotcontt I.hMdott
    (fun t ht htT s hs hst =>
      constExtend_continuous (I.hLc t ht htT s hs hst))

/-! ## Assembling the per-datum package from the ledger -/

/-- **Build `R` from the ledger via step 1.** -/
noncomputable def restartData_of_hypotheses
    {p : CM2Params} (hχ0 : p.χ₀ = 0) {u₀ : intervalDomainPoint → ℝ}
    {D : GradientMildSolutionData p u₀}
    (I : LimitRegularityHypotheses p u₀ D) :
    GradientMildHalfStepRestartData D :=
  -- The per-`t` half-step restart package is built by the time-localized subtype
  -- producer (`RestartPackaging.gradientMildHalfStepRestartData_localized_of_subtypeCont`),
  -- the same clamped-witness machinery tonight's `Hu` route uses
  -- (`TimeNhdSubtype.Hu_of_restart_localized_of_subtypeCont`).  Every hypothesis is
  -- a ledger field, except `I.hLc` (subtype continuity of
  -- `intervalLogisticSource p (D.u s)`), which is bridged to the globally-continuous
  -- `intervalDomainConstExtend` slice-continuity form via `constExtend_continuous`.
  RestartPackaging.gradientMildHalfStepRestartData_localized_of_subtypeCont
    hχ0 D I.hα I.ha I.hb I.hu₀_cont I.hu₀_bound I.hfix I.hsrc0
    I.bc I.hbsum I.hagree I.hpost I.hubt I.hG1t I.hG2t
    I.adott I.hderivt I.hadotcontt I.hMdott
    (fun t ht htT s hs hst =>
      constExtend_continuous (I.hLc t ht htT s hs hst))

/-- **Build the reduced classical frontier core from the ledger via steps 2–3.**
`Hrestart` from step 2 (the restart package `R`); `Hv` from `Hvsrc` via the
proved packaging theorem; the remaining frontier fields from the named residuals;
`hpde_u` carried directly. -/
theorem criterionCore_of_hypotheses
    {p : CM2Params} (hχ0 : p.χ₀ = 0) {u₀ : intervalDomainPoint → ℝ}
    {D : GradientMildSolutionData p u₀}
    (I : LimitRegularityHypotheses p u₀ D) :
    GradientMildClassicalCriterionCoreData p D where
  hpde_u := hpde_u_of_hypotheses_localized_data hχ0 I
  hregularityCriterion := by
    have Hrestart : HasRestartCosineRepresentations D.T D.u :=
      hasRestartCosineRepresentations_of_gradientMildHalfStepRestartData D
        (restartData_of_hypotheses hχ0 I)
    have Hv : HasResolverDirectSpectralData D.T
        (mildChemicalConcentration p D.u) p :=
      RegularityFromSpectrum.hasResolverDirectSpectralData_of_clamped_perT0
        D.u I.Hvsrc
    exact RegularityCriteria.gradientMildClassicalRegularityCriterionData_of_spectral
      p D (Hu_of_hypotheses_localized_data hχ0 I) Hv Hrestart I.Hvpos

/-! ## The top-level `hMildLocal`-abstract statement (χ₀ = 0) -/

/-! ## Corollary: Paper 2 Theorem 1.1 for χ₀ = 0 -/

end Chemotaxis.Paper2.MildLocalChi0
