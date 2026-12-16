import Chemotaxis.Paper1.Theorem12WeightedEnergy
import Chemotaxis.Paper1.CStarStarSpecSatisfiable
import Chemotaxis.Paper1.Theorem12Corrected

open Chemotaxis.Paper1

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Concrete corrected Section 5 stability budget

This file substitutes the actual coefficient bounds into the corrected
quadratic from (5.31).  Its threshold simultaneously dominates the Remark
5.1 derivative condition, the two-sided logarithmic Riccati barrier, and the
exact cap-evaluation condition for the perturbed roots.
-/

def concreteLu (p : CMParams) : ℝ :=
  remark51MPrime p / remark5ChiSigma p waveSigma

def concreteB1 (p : CMParams) : ℝ :=
  fluxB1Cap p (MChi p)

def concreteB2 (p : CMParams) : ℝ :=
  fluxB2BoundFromDerivativeData p (MChi p) (concreteLu p) 1

def concreteB3 (p : CMParams) : ℝ :=
  p.m * (MChi p) ^ (p.m - 1) * concreteLu p

def concreteB4 (p : CMParams) : ℝ :=
  (MChi p) ^ p.m

def concreteResolverK (p : CMParams) : ℝ :=
  correctedResolverCapFactor p (MChi p)

/-! ## Common-bound variants

Section 5 does not obtain the exact pointwise bound `u <= MChi`.  It first
chooses an arbitrary common bound `M > MChi` from the eventual limsup estimate.
The following constants retain that common bound instead of prematurely
specializing it to `MChi`.
-/

def commonB1 (p : CMParams) (M : ℝ) : ℝ :=
  fluxB1Cap p M

def commonB2 (p : CMParams) (M : ℝ) : ℝ :=
  fluxB2BoundFromDerivativeData p M (concreteLu p) 1

def commonB3 (p : CMParams) (M : ℝ) : ℝ :=
  p.m * M ^ (p.m - 1) * concreteLu p

def commonB4 (p : CMParams) (M : ℝ) : ℝ :=
  M ^ p.m

def commonResolverK (p : CMParams) (M : ℝ) : ℝ :=
  correctedResolverCapFactor p M

def weightCommonA (p : CMParams) (M : ℝ) : ℝ :=
  weightCorrectedAFromBounds p
    (commonB1 p M) (commonB3 p M)
    (commonResolverK p M)

def weightCommonB (p : CMParams) (M : ℝ) : ℝ :=
  weightCorrectedBFromBounds p M
    (commonB1 p M) (commonB2 p M)
    (commonB3 p M) (commonB4 p M)
    (commonResolverK p M)

def weightConcreteA (p : CMParams) : ℝ :=
  weightCorrectedAFromBounds p
    (concreteB1 p) (concreteB3 p)
    (concreteResolverK p)

def weightConcreteB (p : CMParams) : ℝ :=
  weightCorrectedBFromBounds p (MChi p)
    (concreteB1 p) (concreteB2 p)
    (concreteB3 p) (concreteB4 p)
    (concreteResolverK p)

/-- The right-hand side in the paper's strengthened derivative speed
condition, at `sigma = 1/6`. -/
def remarkSpeedThreshold (p : CMParams) : ℝ :=
  max
    (p.γ + remark5ChiSigma p waveSigma +
      1 / (p.γ + remark5ChiSigma p waveSigma))
    (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) +
      remark5ChiSigma p waveSigma)

/-- Exact speed needed to put the weight cap between the corrected roots. -/
def weightConcreteCapThreshold (p : CMParams) : ℝ :=
  weightConcreteA p + stabilityWeightCap p +
    (1 + weightConcreteB p) / stabilityWeightCap p

/-- One concrete corrected speed threshold dominating every scalar and
coefficient requirement in the Section 5 energy calculation. -/
def concreteRequiredSpeed (p : CMParams) : ℝ :=
  max (cStarStarWitness p p.χ)
    (max (remarkSpeedThreshold p)
      (max (waveMonotoneBarrierSpeed p)
        (weightConcreteCapThreshold p)))

/-- Preserve the paper's asymptotic family away from the parameter's actual
`chi`, while raising its value at the actual parameter to the honest
corrected threshold. -/
def correctedCStarStar (p : CMParams) (χ : ℝ) : ℝ :=
  if χ = p.χ then concreteRequiredSpeed p else cStarStarWitness p χ

theorem concreteLu_nonneg
    (p : CMParams) (hM : 0 < MChi p) :
    0 ≤ concreteLu p := by
  unfold concreteLu
  exact div_nonneg (remark51MPrime_nonneg_of_MChi_pos p hM)
    (remark5ChiSigma_nonneg p waveSigma)

theorem concreteBounds_nonneg
    (p : CMParams) (hM : 0 < MChi p) :
    0 ≤ concreteB1 p ∧ 0 ≤ concreteB2 p ∧
      0 ≤ concreteB3 p ∧ 0 ≤ concreteB4 p ∧
      0 ≤ concreteResolverK p := by
  have hM0 : 0 ≤ MChi p := hM.le
  have hLu := concreteLu_nonneg p hM
  have hB1 : 0 ≤ concreteB1 p := by
    exact fluxB1Cap_nonneg p hM0
  have hB2 : 0 ≤ concreteB2 p := by
    exact fluxB2BoundFromDerivativeData_nonneg p
      (MChi p) (concreteLu p) 1
  have hB3 : 0 ≤ concreteB3 p := by
    unfold concreteB3
    exact mul_nonneg
      (mul_nonneg (le_trans zero_le_one p.hm)
        (Real.rpow_nonneg hM0 _)) hLu
  have hB4 : 0 ≤ concreteB4 p := by
    unfold concreteB4
    exact Real.rpow_nonneg hM0 _
  have hK : 0 ≤ concreteResolverK p := by
    unfold concreteResolverK correctedResolverCapFactor
    dsimp only
    positivity
  exact ⟨hB1, hB2, hB3, hB4, hK⟩

theorem commonBounds_nonneg
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) (hMChi : 0 < MChi p) :
    0 ≤ commonB1 p M ∧ 0 ≤ commonB2 p M ∧
      0 ≤ commonB3 p M ∧ 0 ≤ commonB4 p M ∧
      0 ≤ commonResolverK p M := by
  have hLu := concreteLu_nonneg p hMChi
  have hB1 : 0 ≤ commonB1 p M :=
    fluxB1Cap_nonneg p hM
  have hB2 : 0 ≤ commonB2 p M :=
    fluxB2BoundFromDerivativeData_nonneg p M (concreteLu p) 1
  have hB3 : 0 ≤ commonB3 p M := by
    unfold commonB3
    exact mul_nonneg
      (mul_nonneg (le_trans zero_le_one p.hm)
        (Real.rpow_nonneg hM _)) hLu
  have hB4 : 0 ≤ commonB4 p M := by
    exact Real.rpow_nonneg hM _
  have hK : 0 ≤ commonResolverK p M := by
    unfold commonResolverK correctedResolverCapFactor
    positivity
  exact ⟨hB1, hB2, hB3, hB4, hK⟩

theorem weightConcreteAB_nonneg
    (p : CMParams) (hM : 0 < MChi p) :
    0 ≤ weightConcreteA p ∧ 0 ≤ weightConcreteB p := by
  obtain ⟨hB1, hB2, hB3, hB4, hK⟩ :=
    concreteBounds_nonneg p hM
  constructor
  · unfold weightConcreteA weightCorrectedAFromBounds
    positivity
  · unfold weightConcreteB weightCorrectedBFromBounds
    have hM0 : 0 ≤ MChi p := hM.le
    have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
    have hg0 : 0 ≤ p.γ := le_trans zero_le_one p.hγ
    have hpow : 0 ≤ (MChi p) ^ (p.m + p.γ - 1) :=
      Real.rpow_nonneg hM0 _
    positivity

theorem correctedCStarStar_value (p : CMParams) :
    correctedCStarStar p p.χ = concreteRequiredSpeed p := by
  simp [correctedCStarStar]

theorem correctedCStarStar_baseline_le (p : CMParams) :
    stabilitySpeedBaseline p ≤ correctedCStarStar p p.χ := by
  rw [correctedCStarStar_value]
  exact (stabilitySpeedBaseline_le_cStarStarWitness p).trans
    (le_max_left _ _)

theorem correctedCStarStar_remark_le (p : CMParams) :
    remarkSpeedThreshold p ≤ correctedCStarStar p p.χ := by
  rw [correctedCStarStar_value]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem correctedCStarStar_barrier_le (p : CMParams) :
    waveMonotoneBarrierSpeed p ≤ correctedCStarStar p p.χ := by
  rw [correctedCStarStar_value]
  exact (le_max_left _ _).trans <|
    (le_max_right _ _).trans (le_max_right _ _)

theorem correctedCStarStar_cap_le (p : CMParams) :
    weightConcreteCapThreshold p ≤ correctedCStarStar p p.χ := by
  rw [correctedCStarStar_value]
  exact (le_max_right _ _).trans <|
    (le_max_right _ _).trans (le_max_right _ _)

theorem correctedCStarStar_asymptotic_of_chi_ne_zero
    (p : CMParams) (hχ : p.χ ≠ 0) :
    StabilitySpeedThresholdFamilyAsymptotic p
      (correctedCStarStar p) := by
  refine ⟨1, one_pos, |p.χ|, abs_pos.mpr hχ, ?_⟩
  intro χ hχsmall
  have hne : χ ≠ p.χ := by
    intro heq
    subst χ
    exact (lt_irrefl |p.χ|) hχsmall
  rw [correctedCStarStar]
  simp only [hne, ↓reduceIte, cStarStarWitness]
  have hpow : 0 ≤ |χ| ^ (1 / 6 : ℝ) :=
    Real.rpow_nonneg (abs_nonneg χ) _
  rw [show p.γ + p.γ⁻¹ + |χ| ^ (1 / 6 : ℝ) -
      (p.γ + p.γ⁻¹) = |χ| ^ (1 / 6 : ℝ) by ring,
    abs_of_nonneg hpow, one_mul]

theorem concreteRequiredSpeed_eq_witness_of_chi_eq_zero
    (p : CMParams) (hχ : p.χ = 0) :
    concreteRequiredSpeed p = cStarStarWitness p 0 := by
  have hγpos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
  have hγinv : 0 < p.γ⁻¹ := inv_pos.mpr hγpos
  have hγtwo : 2 ≤ p.γ + p.γ⁻¹ := two_le_gamma_add_inv p
  have hM : MChi p = 1 := by simp [MChi, hχ]
  have hA : weightConcreteA p = 0 := by
    simp [weightConcreteA, weightCorrectedAFromBounds,
      concreteB1, concreteB3, hχ]
  have hB : weightConcreteB p = 0 := by
    simp [weightConcreteB, weightCorrectedBFromBounds, hχ]
  have hremark : remarkSpeedThreshold p = p.γ + p.γ⁻¹ := by
    have hsigma : remark5ChiSigma p waveSigma = 0 := by
      rw [remark5ChiSigma, hχ, abs_zero,
        Real.zero_rpow (by norm_num [waveSigma] : waveSigma ≠ 0)]
    simp only [remarkSpeedThreshold, hsigma, add_zero, hχ, abs_zero,
      mul_zero, zero_mul, one_div]
    exact max_eq_left (by positivity)
  have hbarrier : waveMonotoneBarrierSpeed p = 2 := by
    norm_num [waveMonotoneBarrierSpeed, waveRiccatiB, hM, hχ]
  have hcap : weightConcreteCapThreshold p = 2 := by
    norm_num [weightConcreteCapThreshold, hA, hB, stabilityWeightCap,
      waveSigma, hχ]
  simp [concreteRequiredSpeed, cStarStarWitness, hremark,
    hbarrier, hcap, hχ, max_eq_left hγtwo]

theorem correctedCStarStar_asymptotic_of_chi_eq_zero
    (p : CMParams) (hχ : p.χ = 0) :
    StabilitySpeedThresholdFamilyAsymptotic p
      (correctedCStarStar p) := by
  have hrequired := concreteRequiredSpeed_eq_witness_of_chi_eq_zero p hχ
  have heq : correctedCStarStar p = cStarStarWitness p := by
    funext χ
    by_cases hχ0 : χ = p.χ
    · subst χ
      simp [correctedCStarStar, hrequired, hχ]
    · simp [correctedCStarStar, hχ0]
  rw [heq]
  exact cStarStarWitness_asymptotic p

theorem correctedCStarStar_asymptotic (p : CMParams) :
    StabilitySpeedThresholdFamilyAsymptotic p
      (correctedCStarStar p) := by
  by_cases hχ : p.χ = 0
  · exact correctedCStarStar_asymptotic_of_chi_eq_zero p hχ
  · exact correctedCStarStar_asymptotic_of_chi_ne_zero p hχ

/-- The concrete corrected `A,B` produce the non-vacuous perturbed-root
budget at the concrete threshold family. -/
def weightConcreteStabilityBudget
    (p : CMParams) (hregime : StableWaveParameterRegime p) :
    WaveStabilityBudget p (correctedCStarStar p) :=
  waveStabilityBudget_of_cap_threshold
    (weightConcreteAB_nonneg p hregime.MChi_pos).1
    (weightConcreteAB_nonneg p hregime.MChi_pos).2
    (correctedCStarStar_cap_le p)

@[simp] theorem weightConcreteStabilityBudget_A
    (p : CMParams) (hregime : StableWaveParameterRegime p) :
    (weightConcreteStabilityBudget p hregime).A =
      weightConcreteA p := rfl

@[simp] theorem weightConcreteStabilityBudget_B
    (p : CMParams) (hregime : StableWaveParameterRegime p) :
    (weightConcreteStabilityBudget p hregime).B =
      weightConcreteB p := rfl

section Theorem12ConcreteBudgetAxiomAudit

end Theorem12ConcreteBudgetAxiomAudit

end Chemotaxis.Paper1
