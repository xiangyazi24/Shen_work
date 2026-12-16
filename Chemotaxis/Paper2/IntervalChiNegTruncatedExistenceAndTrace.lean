import Chemotaxis.Paper2.IntervalChiNegPositivePartTrajectory
import Chemotaxis.Paper2.IntervalBFormJensenBarrierBypass
import Chemotaxis.Paper2.IntervalBFormTruncatedMapData
import Chemotaxis.PDE.Interval.IntervalDomainContinuousExtension
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Chemotaxis.PDE.Interval.IntervalCoupledRegularityBootstrap
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann
import Chemotaxis.Paper2.IntervalConjugateDuhamelMap
import Chemotaxis.PDE.Interval.IntervalDuhamelSourceTimeC1On
import Chemotaxis.Paper2.IntervalConjugatePicard
import Chemotaxis.Paper2.IntervalResolverDirectTimeRegularity
import Chemotaxis.PDE.Interval.IntervalCosineSliceRegularity
import Chemotaxis.PDE.Interval.IntervalMildCriterionFromSpectral
import Chemotaxis.Paper2.IntervalDomainRestartLocalImplication
import Chemotaxis.Paper2.IntervalLemma31Closure
import Chemotaxis.PDE.Interval.IntervalLogisticLipschitz
import Chemotaxis.PDE.Interval.IntervalNeumannEllipticResolverR

open Chemotaxis.Paper2

/-!
Option B assembly for the chi-negative interval branch.

The solution carried through the final assembly is the faithful truncated
Picard limit itself.  Energy gives nonnegativity, the truncated Duhamel map is
then the interval Duhamel map on that trajectory, Jensen gives strict
positivity, and the spectral bootstrap upgrades the packaged mild solution.
-/

open Set Filter Topology
open scoped Topology

open Chemotaxis.IntervalDomain
  (intervalDomain intervalDomainPoint)
open Chemotaxis.IntervalConjugateDuhamelMap
  (IntervalConjugateMildSolution intervalConjugateDuhamelMap)
open Chemotaxis.IntervalConjugatePicard
  (ConjugateMildSolutionData UniformConjugateMildExistenceCore
   uniformConjugateMildExistenceCore_exists)
open Chemotaxis.IntervalMildPicardThreshold
  (unitClip unitClip_of_mem)
open Chemotaxis.IntervalMildToClassical
  (mildChemicalConcentration)
open Chemotaxis.IntervalNeumannFullKernel
  (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
    (FullKernelJensenInequality TruncatedNegativePartEnergyCoreRegularData
    UniformTruncatedConjugateMapCertificate UniformTruncatedConjugateMapCertificateData
    UniformTruncatedConjugateMildExistenceCore truncatedConjugateDuhamelMap
    truncatedConjugateDuhamelMap_eq_intervalConjugateDuhamelMap_of_nonneg
    truncatedConjugatePicardLimit truncatedConjugatePicardLimit_initialTrace_of_truncated_data
    truncatedConjugatePicardLimit_nonneg_global
    truncatedConjugatePicardLimit_nonneg_of_truncated_regular_energyCore
    uniformTruncatedConjugateMildExistenceCore_of_uniformCore)

noncomputable section

namespace Chemotaxis.Paper2.IntervalChiNegTruncatedExistence

/-- Positive-time Jensen data for the faithful truncated limit. -/
structure TruncatedJensenStrictPosDataFor
    (T : ℝ) (u : ℝ → intervalDomainPoint → ℝ) : Prop where
  witness :
    ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      ∃ D s σ : ℝ, ∃ f : ℝ → ℝ,
        0 < σ ∧
        s + σ = t ∧
        FullKernelJensenInequality f ∧
        intervalFullSemigroupOperator σ (fun y => (f y) ^ 2) x.1 ≤
          intervalFullSemigroupOperator σ
            (fun y => u s (unitClip y)) x.1 ∧
        Real.exp (-D * σ) *
            intervalFullSemigroupOperator σ
              (fun y => u s (unitClip y)) x.1 ≤
          u t x ∧
        0 < intervalFullSemigroupOperator σ f x.1

theorem strictPos_of_truncatedJensenStrictPosDataFor
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (H : TruncatedJensenStrictPosDataFor T u) :
    ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
      0 < u t x := by
  intro t ht htT x
  rcases H.witness t ht htT x with
    ⟨D, s, σ, f, hσ, htime, hjensen, hseed, hmild, hSpos⟩
  have hJ := hjensen hσ (x := x.1)
  have hheat :
      (intervalFullSemigroupOperator σ f x.1) ^ 2 ≤
        intervalFullSemigroupOperator σ
          (fun y => u s (unitClip y)) x.1 :=
    hJ.trans hseed
  have hdiscount :
      Real.exp (-D * σ) *
          (intervalFullSemigroupOperator σ f x.1) ^ 2 ≤
        u t x :=
    (mul_le_mul_of_nonneg_left hheat (Real.exp_pos _).le).trans hmild
  exact lt_of_lt_of_le
    (mul_pos (Real.exp_pos _) (sq_pos_of_pos hSpos)) hdiscount

abbrev UniformTruncatedEnergyData (p : CM2Params) : Type :=
  ∀ {M : ℝ}, 0 < M → ∀ {u₀ : intervalDomainPoint → ℝ},
    PositiveInitialDatum intervalDomain u₀ → (∀ x, |u₀ x| ≤ M) →
    ∀ C : UniformConjugateMildExistenceCore p u₀,
      ∀ A : UniformTruncatedConjugateMapCertificate p C,
      TruncatedNegativePartEnergyCoreRegularData p
        (uniformTruncatedConjugateMildExistenceCore_of_uniformCore C A).toData

/-- The only non-spectral inputs: energy and Jensen strict positivity. -/
structure UniformTruncatedHypotheses (p : CM2Params) where
  mapCertificate : UniformTruncatedConjugateMapCertificateData p
  energy : UniformTruncatedEnergyData p
  jensenStrictPos :
    ∀ {M : ℝ}, 0 < M → ∀ {u₀ : intervalDomainPoint → ℝ},
      PositiveInitialDatum intervalDomain u₀ → (∀ x, |u₀ x| ≤ M) →
      ∀ C : UniformConjugateMildExistenceCore p u₀,
        TruncatedJensenStrictPosDataFor C.T
          (truncatedConjugatePicardLimit p u₀ C.T)

/-- Once energy proves nonnegativity, the truncated mild equation is the
interval conjugate mild equation for the same truncated limit. -/
theorem intervalConjugateMildSolution_of_truncatedEnergy
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {C : UniformConjugateMildExistenceCore p u₀}
    (HT : UniformTruncatedConjugateMildExistenceCore p C)
    (Henergy :
      TruncatedNegativePartEnergyCoreRegularData p HT.toData) :
    IntervalConjugateMildSolution p C.T u₀
      (truncatedConjugatePicardLimit p u₀ C.T) := by
  let uT : ℝ → intervalDomainPoint → ℝ :=
    truncatedConjugatePicardLimit p u₀ C.T
  have hnonneg_window :
      ∀ t, 0 < t → t ≤ C.T → ∀ x : intervalDomainPoint, 0 ≤ uT t x := by
    intro t ht htT x
    simpa [uT, UniformTruncatedConjugateMildExistenceCore.toData]
      using truncatedConjugatePicardLimit_nonneg_of_truncated_regular_energyCore
        Henergy t ht
          (by
            simpa [UniformTruncatedConjugateMildExistenceCore.toData]
              using htT)
          x
  have hnonneg_global : ∀ t : ℝ, ∀ x : intervalDomainPoint, 0 ≤ uT t x := by
    intro t x
    exact truncatedConjugatePicardLimit_nonneg_global
      (DT := HT.toData)
      (by
        intro s hs hsT y
        exact hnonneg_window s hs
          (by
            simpa [UniformTruncatedConjugateMildExistenceCore.toData]
              using hsT)
          y)
      t x
  intro t ht htT x
  calc
    uT t x = truncatedConjugateDuhamelMap p u₀ uT t x := by
      exact (HT.solutionData).hmild t ht htT x
    _ = intervalConjugateDuhamelMap p u₀ uT t x :=
      truncatedConjugateDuhamelMap_eq_intervalConjugateDuhamelMap_of_nonneg
        p u₀ hnonneg_global t x

def conjugateMildSolutionData_of_truncatedEnergyJensen
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    {C : UniformConjugateMildExistenceCore p u₀}
    (HT : UniformTruncatedConjugateMildExistenceCore p C)
    (Henergy :
      TruncatedNegativePartEnergyCoreRegularData p HT.toData)
    (HJensen :
      TruncatedJensenStrictPosDataFor C.T
        (truncatedConjugatePicardLimit p u₀ C.T)) :
    ConjugateMildSolutionData p u₀ where
  T := C.T
  hT := C.hT
  M := C.R
  hM := C.hR
  u := truncatedConjugatePicardLimit p u₀ C.T
  hmild := intervalConjugateMildSolution_of_truncatedEnergy HT Henergy
  hbound := by
    intro t ht htT x
    exact (HT.solutionData).hbound t ht htT x
  hnonneg := by
    intro t ht htT x
    simpa [UniformTruncatedConjugateMildExistenceCore.toData]
      using truncatedConjugatePicardLimit_nonneg_of_truncated_regular_energyCore
        Henergy t ht
          (by
            simpa [UniformTruncatedConjugateMildExistenceCore.toData]
              using htT)
          x
  hpos := strictPos_of_truncatedJensenStrictPosDataFor HJensen
  hcont := by
    exact (HT.solutionData).hcont
  hmeas := by
    exact (HT.solutionData).hmeas

theorem initialTrace_of_truncatedEnergyJensen
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomain u₀)
    {C : UniformConjugateMildExistenceCore p u₀}
    (HT : UniformTruncatedConjugateMildExistenceCore p C)
    (Henergy :
      TruncatedNegativePartEnergyCoreRegularData p HT.toData)
    (HJensen :
      TruncatedJensenStrictPosDataFor C.T
        (truncatedConjugatePicardLimit p u₀ C.T)) :
    InitialTrace intervalDomain u₀
      (conjugateMildSolutionData_of_truncatedEnergyJensen
        HT Henergy HJensen).u := by
  dsimp [conjugateMildSolutionData_of_truncatedEnergyJensen]
  exact truncatedConjugatePicardLimit_initialTrace_of_truncated_data
    p hu₀.admissible.2 HT.toData

end Chemotaxis.Paper2.IntervalChiNegTruncatedExistence
