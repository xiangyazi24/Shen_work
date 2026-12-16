import Chemotaxis.Paper1.WholeLineChiLargeContinuationBootstrap
import Chemotaxis.Paper1.WholeLineChiPosStabilityForPaperData
import Chemotaxis.Paper1.Theorem13ChiPosNatural
import Chemotaxis.Paper1.TravelingWaveEstimatesBase
import Chemotaxis.Paper1.TravelingWaveEstimates
import Chemotaxis.Paper1.WaveBarrierEstimates
import Chemotaxis.Paper1.Lemma25Estimates
import Chemotaxis.Paper1.Lemma51ArbitraryWaveFull
import Chemotaxis.Paper1.Lemma53Full
import Chemotaxis.Paper1.Lemma53ArbitraryProfiles
import Chemotaxis.Paper1.WaveLowerBarrierData
import Chemotaxis.Paper1.WholeLineConvectiveEscapePDE
import Chemotaxis.Paper2.GlobalExistenceCriteria
import Chemotaxis.Paper2.IntervalNonpositiveChiGlobalExistence
import Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBoundsAndExistence
import Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence
import Chemotaxis.Paper2.IntervalSharpSemigroupLogisticConditionsForCaseIV
import Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure
import Chemotaxis.Paper2.IntervalFullKernelFullQGradient
import Chemotaxis.Paper2.IntervalDomainTheorem12Refutation
import Chemotaxis.SlowChemotaxis.FiniteTimeVanishing
import Chemotaxis.HigherDim.Vanishing
import Chemotaxis.Paper3.IntervalDomainTheorem21CorrectedPersistence
import Chemotaxis.Paper3.IntervalDomainMTheorem22MassConstraint
import Chemotaxis.Paper3.IntervalDomainMMinimalEntropyGlobal
import Chemotaxis.Paper3.IntervalDomainMMinimalSignalEnergyGlobal
import Chemotaxis.Paper3.MinimalSteadyWADirection
import Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas
import Chemotaxis.Paper3.IntervalDomainLinearizationAtUnitExponent
import Chemotaxis.Paper3.IntervalDomainMTheorem23Eventual
import Chemotaxis.Paper3.IntervalDomainTheorem23Eventual
import Chemotaxis.Paper3.IntervalDomainMTheorem24Eventual
import Chemotaxis.Paper3.IntervalDomainTheorem24Eventual

/-!
# Dominance checks for the refactor roots

One `example` per `dominated-by` claim in `docs/refactor/dominance/AUDIT.md`, plus a few
instance/alias checks for auxiliary or cross-item rows, and (Paper 3, last section) two
optional encoding-transport examples that are not dominance claims.
Not yet compiled: written offline, to be checked in the controller's batched slurm run.
Each slice is wrapped in its own section so that its `open`s do not leak.
-/

/-! # Slice p1: Paper 1 (TW), TW errata, far-left chi = 4 -/

section Slice_p1

/-! Dominance checks, slice p1 (Paper 1 TW rows, TW errata rows, far-left χ = 4 rows). -/

open MeasureTheory

/-! ## Proposition 1.1 -/

open Chemotaxis.Paper1 in
/-- `Proposition_1_1_negative_branch` is dominated by
`paper1_Proposition_1_1_quotient_threshold`: it is the first conjunct of `Proposition_1_1`. -/
example (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : ℝ → ℝ) (hu₀ : PaperNonnegativeInitialDatum u₀) :
    ∃ u v : ℝ → ℝ → ℝ,
      IsGlobalNonnegativeCauchySolutionFrom p u₀ u v ∧
      (∀ M, (∀ x, u₀ x ≤ M) →
        ∀ t x, 0 ≤ t → u t x ≤ max 1 M) ∧
      UniformLimsupLe u 1 := by
  have h := paper1_Proposition_1_1_quotient_threshold
  unfold Proposition_1_1 at h
  exact h.1 p hχ u₀ hu₀

/-! ## Theorem 1.2 -/

open Chemotaxis.Paper1 in
/-- `paper1_Theorem_1_2_chi_nonpos_paperDatum` is dominated by
`paper1_Theorem_1_2_paperDatum_of_chi_lt_half`: left disjunct of the union hypothesis,
identical conclusion. -/
example (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ ≤ 0) :
    ∃ cStarStar : ℝ → ℝ,
      ∃ budget : WaveStabilityBudget p cStarStar,
        StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
        stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
        ∀ c : ℝ, cStarStar p.χ < c →
        ∀ U V : ℝ → ℝ,
          IsTravelingWave p c U V →
          TravelingWaveRegularity p c U V →
          HasStrictWaveUpperTailBound p c U →
          (∃ kappaOne, kappa c < kappaOne ∧ kappaOne < 1 ∧
            HasWaveRightTailAsymptotic c kappaOne U) →
          ∀ eta : ℝ, weightRootMinus c budget.A budget.B < eta →
            eta < stabilityWeightCap p →
            ∀ u₀ : ℝ → ℝ,
              PaperNonnegativeInitialDatum u₀ →
              StrictlyPositiveAtLeft u₀ →
              WeightedL2InitialCloseness eta u₀ U →
              ∃ u v : ℝ → ℝ → ℝ,
                IsGlobalCauchySolutionFrom p u₀ u v ∧
                CoMovingWeightedL2Convergence eta c u U ∧
                UniformMovingFrameConvergence c u U :=
  paper1_Theorem_1_2_paperDatum_of_chi_lt_half p hregime (Or.inl hchi)

open Chemotaxis.Paper1 in
/-- `paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical` is dominated by
`paper1_Theorem_1_2_paperDatum_of_chi_lt_half`: right disjunct of the union hypothesis,
identical conclusion. -/
example (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1) :
    ∃ cStarStar : ℝ → ℝ,
      ∃ budget : WaveStabilityBudget p cStarStar,
        StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
        stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
        ∀ c : ℝ, cStarStar p.χ < c →
        ∀ U V : ℝ → ℝ,
          IsTravelingWave p c U V →
          TravelingWaveRegularity p c U V →
          HasStrictWaveUpperTailBound p c U →
          (∃ kappaOne, kappa c < kappaOne ∧ kappaOne < 1 ∧
            HasWaveRightTailAsymptotic c kappaOne U) →
          ∀ eta : ℝ, weightRootMinus c budget.A budget.B < eta →
            eta < stabilityWeightCap p →
            ∀ u₀ : ℝ → ℝ,
              PaperNonnegativeInitialDatum u₀ →
              StrictlyPositiveAtLeft u₀ →
              WeightedL2InitialCloseness eta u₀ U →
              ∃ u v : ℝ → ℝ → ℝ,
                IsGlobalCauchySolutionFrom p u₀ u v ∧
                CoMovingWeightedL2Convergence eta c u U ∧
                UniformMovingFrameConvergence c u U :=
  paper1_Theorem_1_2_paperDatum_of_chi_lt_half p hregime
    (Or.inr ⟨hchi, hchi_half, hcritical⟩)

/-! ## Theorem 1.3 -/

open Chemotaxis.Paper1 in
/-- `Theorem_1_3_amended_chi_nonpos` is dominated by `Theorem_1_3_amended_of_chi_lt_half`:
left disjunct, identical conclusion. -/
example (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ ≤ 0) :
    ∃ cStarStar : ℝ → ℝ, ∃ budget : WaveStabilityBudget p cStarStar,
      StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
      stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
      ∀ c : ℝ, cStarStar p.χ < c →
      ∀ U₁ V₁ U₂ V₂ : ℝ → ℝ,
        IsTravelingWave p c U₁ V₁ →
        TravelingWaveRegularity p c U₁ V₁ →
        IsTravelingWave p c U₂ V₂ →
        TravelingWaveRegularity p c U₂ V₂ →
        HasStrictWaveUpperTailBound p c U₁ →
        HasStrictWaveUpperTailBound p c U₂ →
        (∃ κ₁, weightRootMinus c budget.A budget.B < κ₁ ∧ κ₁ < 1 ∧
          HasWaveRightTailAsymptotic c κ₁ U₁ ∧
          HasWaveRightTailAsymptotic c κ₁ U₂) →
        (∀ x, U₁ x = U₂ x) ∧ (∀ x, V₁ x = V₂ x) :=
  Theorem_1_3_amended_of_chi_lt_half p hregime (Or.inl hchi)

open Chemotaxis.Paper1 in
/-- `Theorem_1_3_amended_chi_neg` is dominated by `Theorem_1_3_amended_of_chi_lt_half`:
left disjunct via `χ < 0 → χ ≤ 0`, identical conclusion. -/
example (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ < 0) :
    ∃ cStarStar : ℝ → ℝ, ∃ budget : WaveStabilityBudget p cStarStar,
      StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
      stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
      ∀ c : ℝ, cStarStar p.χ < c →
      ∀ U₁ V₁ U₂ V₂ : ℝ → ℝ,
        IsTravelingWave p c U₁ V₁ →
        TravelingWaveRegularity p c U₁ V₁ →
        IsTravelingWave p c U₂ V₂ →
        TravelingWaveRegularity p c U₂ V₂ →
        HasStrictWaveUpperTailBound p c U₁ →
        HasStrictWaveUpperTailBound p c U₂ →
        (∃ κ₁, weightRootMinus c budget.A budget.B < κ₁ ∧ κ₁ < 1 ∧
          HasWaveRightTailAsymptotic c κ₁ U₁ ∧
          HasWaveRightTailAsymptotic c κ₁ U₂) →
        (∀ x, U₁ x = U₂ x) ∧ (∀ x, V₁ x = V₂ x) :=
  Theorem_1_3_amended_of_chi_lt_half p hregime (Or.inl hchi.le)

open Chemotaxis.Paper1 in
/-- `Theorem_1_3_amended_chi_pos_of_lt_half` is dominated by
`Theorem_1_3_amended_of_chi_lt_half`: right disjunct, identical conclusion. -/
example (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2) :
    ∃ cStarStar : ℝ → ℝ, ∃ budget : WaveStabilityBudget p cStarStar,
      StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
      stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
      ∀ c : ℝ, cStarStar p.χ < c →
      ∀ U₁ V₁ U₂ V₂ : ℝ → ℝ,
        IsTravelingWave p c U₁ V₁ →
        TravelingWaveRegularity p c U₁ V₁ →
        IsTravelingWave p c U₂ V₂ →
        TravelingWaveRegularity p c U₂ V₂ →
        HasStrictWaveUpperTailBound p c U₁ →
        HasStrictWaveUpperTailBound p c U₂ →
        (∃ κ₁, weightRootMinus c budget.A budget.B < κ₁ ∧ κ₁ < 1 ∧
          HasWaveRightTailAsymptotic c κ₁ U₁ ∧
          HasWaveRightTailAsymptotic c κ₁ U₂) →
        (∀ x, U₁ x = U₂ x) ∧ (∀ x, V₁ x = V₂ x) :=
  Theorem_1_3_amended_of_chi_lt_half p hregime (Or.inr ⟨hchi, hchi_half⟩)

/-! ## Lemma 2.1 -/

/-- `modifiedSemigroup_paper1_L1_Linfty_smoothing_abs` is dominated by
`heatSemigroup_paper1_L1_Linfty_smoothing_abs`: `modifiedSemigroup t f x` is by definition
`exp (-t) * heatSemigroup t f x`; multiply the heat bound by `exp (-t) > 0`. -/
example {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf_int : Integrable f) :
    ∀ x : ℝ,
      |Chemotaxis.PDE.modifiedSemigroup t f x| ≤
        Real.exp (-t) *
          ((1 / Real.sqrt (4 * Real.pi * t)) * ∫ y : ℝ, |f y|) := by
  intro x
  have h := Chemotaxis.Paper1.heatSemigroup_paper1_L1_Linfty_smoothing_abs ht hf_int x
  show |Real.exp (-t) * Chemotaxis.PDE.heatSemigroup t f x| ≤ _
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-! ## Lemma 2.5 -/

/-- `paper1_Lemma_2_5` is dominated by `lemma_2_5`: literally the same statement
`Lemma_2_5` (the former is a wrapper of the latter). -/
example : Chemotaxis.Paper1.Lemma_2_5 :=
  Chemotaxis.Paper1.lemma_2_5

/-! ## Lemma 4.2 -/

open Chemotaxis.Paper1 in
/-- `Lemma_4_2_chi_zero_strengthened_direct` is dominated by
`Lemma_4_2_chi_zero_subsolutions_of_D_ge_one`: at χ = 0 the hypothesis κ̃ ≤ 2κ gives
`c κ̃ - κ̃² - 1 ≤ 1`, hence `1 ≤ D` from the D-threshold; then apply the D ≥ 1 form. -/
example (p : CMParams) (hχ : p.χ = 0) {κ κtilde M c D : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hgap : κ < κtilde)
    (hrange :
      κtilde ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1))
    (hκtilde_twoκ : κtilde ≤ 2 * κ)
    (hM : 1 ≤ M) (hc : c = κ + κ⁻¹)
    (hD : subsolutionDThreshold p.χ M κ κtilde p.m p.γ c < D)
    {u : ℝ → ℝ} (hu : InWaveTrapSet κ M u) :
    IsFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
        (Set.Ioi (lowerBarrierXMinus κ κtilde D)) ∧
      ∀ d : ℝ, 0 < d → d ≤ constantSubsolutionThreshold p.χ κ κtilde D →
        IsFrozenSubSolutionOn p c u (fun _ => d) Set.univ := by
  have hD0 :
      subsolutionDThreshold 0 M κ κtilde p.m p.γ c < D := by
    simpa [hχ] using hD
  have hκtilde1 : κtilde ≤ 1 :=
    kappaTilde_le_one_of_subsolution_range hrange
  have hden_pos : 0 < c * κtilde - κtilde ^ 2 - 1 :=
    lowerBarrierRaw_speed_denominator_pos hκ hκ1 hgap hκtilde1 hc
  have hden_le_one : c * κtilde - κtilde ^ 2 - 1 ≤ 1 :=
    lowerBarrierRaw_speed_denominator_le_one_of_kappaTilde_le_two_kappa
      hκ hκ1 hgap hκtilde1 hκtilde_twoκ hc
  have hD_ge_one : 1 ≤ D :=
    one_le_D_of_subsolutionDThreshold_lt_chi_zero_of_den_le_one
      hden_pos hden_le_one hD0
  exact Lemma_4_2_chi_zero_subsolutions_of_D_ge_one p hχ hκ hκ1 hgap hrange
    hD_ge_one hM hc hD hu

/-! ## Lemma 5.1 -/

open Chemotaxis.Paper1 in
/-- `Lemma_5_1_arbitrary_wave` is dominated by `Lemma_5_1_arbitrary_wave_full_conclusion`:
same hypotheses, its conclusion is the first two conjuncts. -/
example {p : CMParams} {c : ℝ} (hc : 2 < c)
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hresolvent : V = frozenElliptic p U) :
    (∀ x,
      |V x| ≤ (MChi p) ^ p.γ ∧
        |deriv V x| ≤ (MChi p) ^ p.γ) ∧
    (p.γ + p.γ⁻¹ < c →
      ∀ x,
        |V x| ≤
          min ((MChi p) ^ p.γ)
            ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
              Real.exp (-(kappa c) * p.γ * x)) ∧
        |deriv V x| ≤
          min ((MChi p) ^ p.γ)
            ((1 / (1 - (kappa c) ^ 2 * p.γ ^ 2)) *
              Real.exp (-(kappa c) * p.γ * x))) :=
  let h := Lemma_5_1_arbitrary_wave_full_conclusion hc hTW hreg hbound hresolvent
  ⟨h.1, h.2.1⟩

/-! ## Lemma 5.3 -/

/-- `paper1_Lemma_5_3` is dominated by `Lemma_5_3.holds`: literally the same statement
`Lemma_5_3` (wrapper). -/
example : Chemotaxis.Paper1.Lemma_5_3 :=
  Chemotaxis.Paper1.Lemma_5_3.holds

/-- `Lemma_5_3_arbitrary_profiles` is dominated by `Lemma_5_3.holds`: literally the same
statement `Lemma_5_3` (wrapper). -/
example : Chemotaxis.Paper1.Lemma_5_3 :=
  Chemotaxis.Paper1.Lemma_5_3.holds

/-! ## TW Lemma 4.2 (E2) errata rows -/

/-- `paper1_lower_subsolution_gap_not_Lemma_4_2` is dominated by `not_Lemma_4_2`:
literally the same statement `¬ Lemma_4_2` (re-export, same proof term). -/
example : ¬ Chemotaxis.Paper1.Lemma_4_2 :=
  Chemotaxis.Paper1.not_Lemma_4_2

/-! ## Far-left χ = 4: obstruction -/

open Chemotaxis.Paper1 in
/-- `farLeft_floor_arbitraryFrame_false_chi_zero` is dominated by
`exists_genuine_convectiveEscape_counterexample_chi_zero`: instantiate the universal
statement at the constructed speed-3 wave and contradict its last conjunct. -/
example :
    ¬ (∀ (s : ℝ) (U V : ℝ → ℝ),
      IsTravelingWave convectiveEscapeChiZeroParams s U V →
      s < 4 →
      ∃ ell M : ℝ, 0 < ell ∧
        EventualCoMovingLeftBand 4 ell M
          (travelingWaveLaboratoryProfile s U)) := by
  intro hunconditional
  obtain ⟨U, V, hTW, _hU2, _hV2, _hglobal, _hframe,
    _hslices, _hquant, hnoBand⟩ :=
    exists_genuine_convectiveEscape_counterexample_chi_zero
  obtain ⟨ell, M, hell, hband⟩ :=
    hunconditional 3 U V hTW (by norm_num)
  exact (hnoBand ell M hell) hband

end Slice_p1

/-! # Slice p2: Paper 2 (CRS-I), CRS-I errata, slow chemotaxis -/

section Slice_p2

/-! Slice p2: CRS-I (Paper 2) rows, CRS-I errata rows, slow-chemotaxis rows.
One `example` per `dominated-by` claim in p2_AUDIT.md. -/

noncomputable section

/-! ## Theorem 1.1 -/

open Chemotaxis.Paper2 Chemotaxis.IntervalDomain in
/-- `paper2_chiNeg_of_positive_logistic` is dominated by
`paper2_chiNonpos_of_positive_logistic`: χ₀ < 0 specializes χ₀ ≤ 0, same conclusion. -/
example (p : CM2Params) (hχ : p.χ₀ < 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (hα : 1 ≤ p.α) (hγ : 1 ≤ p.γ) :
    Theorem_1_1 intervalDomain p :=
  Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic
    p hχ.le ha hb hα hγ

open Chemotaxis.Paper2 Chemotaxis.IntervalDomain in
/-- `paper2_theorem_1_1_intervalDomain_chiZero_strictLogistic` is dominated by
`paper2_chiNonpos_of_positive_logistic`: χ₀ = 0 specializes χ₀ ≤ 0, same conclusion. -/
example (p : CM2Params) (hchi0 : p.χ₀ = 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (halpha : 1 ≤ p.α) (hgamma : 1 ≤ p.γ) :
    Theorem_1_1 intervalDomain p :=
  Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic
    p hchi0.le ha hb halpha hgamma

/-! ## Theorem 1.2 -/

open Chemotaxis.Paper2 Chemotaxis.IntervalDomain in
/-- `correctedTheorem12_intervalDomainM_model` is dominated by
`correctedTheorem12_intervalDomainM`: literally the same statement (alias). -/
example (p : CM2Params) : CorrectedTheorem_1_2 intervalDomainM p :=
  Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM p

/-! ## Theorem 1.3 -/

open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
  Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
  Chemotaxis.Paper2.IntervalSharpSemigroupLogisticConditions in
/-- `Theorem_1_3_intervalDomainM_caseIV_with_paperConstants` is dominated by
`correctedTheorem13_intervalDomainM`: with the paper constant `K = theorem13CriticalK p`
(definitional) the printed alternatives (i)–(iii) are the corrected ones, and for `1 ≤ m`
the extra (iv) guard is `theorem13_caseIV_exponent_guard_of_one_le_m`; the corrected
conclusion contains the legacy one (first conjunct projected, second read off the
unique global branch). -/
example (p : CM2Params) (hN : p.N = 1) (hχ : 0 < p.χ₀)
    (hm : 1 ≤ p.m) (hcrit : p.α = 2 * p.m + p.γ - 2) :
    Theorem_1_3 intervalDomainM p
      (theorem13PaperConstants p
        (theorem13_caseIV_scale_gt_one_of_one_le_m p hm hcrit)) := by
  intro ha hb _hm0 hstrong
  have hcorr :
      Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness.CorrectedStrongLogisticCondition
        p := by
    rcases hstrong with h | h | h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr
        ⟨h1, h2, theorem13_caseIV_exponent_guard_of_one_le_m p hm, h3⟩))
  have H :=
    Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM
      p hN ha hb hχ hcorr
  refine ⟨fun u₀ hu₀ => (H.1 u₀ hu₀).1, fun hm' u₀ hu₀ => ?_⟩
  obtain ⟨⟨br⟩, hall⟩ := H.2 hm' u₀ hu₀
  have hbr := hall br
  cases br with
  | finite T u v hT hsol htr halt hmge => exact False.elim hbr.1
  | global u v hsol htr => exact ⟨u, v, hsol, htr, hbr.2⟩

open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
  Chemotaxis.Paper2.IntervalSharpSemigroupLogisticConditions
  Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure in
/-- `Theorem_1_3_intervalDomainM_caseIV_all_m` is dominated jointly by
`Theorem_1_3_intervalDomainM_caseIV_with_paperConstants` (m ≥ 1) and
`Theorem_1_3_intervalDomainM_of_m_lt_one` (m < 1): case split on `1 ≤ m`. -/
example (p : CM2Params) (hN : p.N = 1) (hχ : 0 < p.χ₀)
    (hcrit : p.α = 2 * p.m + p.γ - 2) :
    ∃ C : Paper2Constants p, Theorem_1_3 intervalDomainM p C := by
  by_cases hm : 1 ≤ p.m
  · exact ⟨_, Theorem_1_3_intervalDomainM_caseIV_with_paperConstants p hN hχ hm hcrit⟩
  · exact ⟨⟨0, le_rfl⟩,
      Theorem_1_3_intervalDomainM_of_m_lt_one p ⟨0, le_rfl⟩ (not_le.mp hm)⟩

/-! ## Lemma 2.4 (cross-item: dominated by a Lemma 2.3 row) -/

open MeasureTheory Set Filter Chemotaxis.IntervalDomain
  Chemotaxis.Paper2.IntervalFullKernelFullQGradient in
/-- `Lemma_2_4_interval_full_q_sigma_zero` is dominated by `Lemma_2_3_interval_full_q`
(row of Lemma 2.3): `exp (-(ω t)) ≤ exp (-(ω/2) t)` weakens the conclusion. -/
example {omega : ℝ} (homega : 0 < omega) :
    ∃ C > 0, ∀ q > 1, ∀ t > 0, ∀ f : ℝ → ℝ,
      MemLp f (ENNReal.ofReal q) (intervalMeasure 1) →
        lpNorm (intervalShiftedFullDivergenceOperator omega t f)
            (ENNReal.ofReal q) (intervalMeasure 1) ≤
          C * (1 + t ^ (-(1 / 2 : ℝ))) *
            Real.exp (-(omega / 2) * t) *
              lpNorm f (ENNReal.ofReal q) (intervalMeasure 1) := by
  rcases Lemma_2_3_interval_full_q omega with ⟨C, hC, hbase⟩
  refine ⟨C, hC, ?_⟩
  intro q hq t ht f hf
  have h := hbase q hq t ht f hf
  have hexp : Real.exp (-(omega * t)) ≤ Real.exp (-(omega / 2) * t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hpow : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  have hleft : 0 ≤ C * (1 + t ^ (-(1 / 2 : ℝ))) :=
    mul_nonneg hC.le (by linarith)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp hleft) lpNorm_nonneg)

/-! ## Lemma 2.5 -/

open Chemotaxis.Paper2 in
/-- `Lemma_2_5_sharp_bound` is dominated by `Lemma_2_5_full_statement`: its first two
conjuncts, the second instantiated at `v = 1/β`. -/
example {beta : ℝ} (hbeta : 0 < beta) :
    (∀ v > 0, beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta) ∧
      ∃ v > 0, beta * v / (1 + v) ^ (1 + beta) = Psi_beta beta :=
  ⟨fun v hv => Lemma_2_5_full_statement.1 beta v hbeta hv,
    ⟨1 / beta, div_pos one_pos hbeta, Lemma_2_5_full_statement.2.1 beta hbeta⟩⟩

/-! ## Errata E3 (auxiliary rows) -/

open Chemotaxis.Paper2 Chemotaxis.IntervalDomain in
/-- `not_Theorem_1_2_intervalDomain_when_a_pos_b_zero` is dominated by
`not_Theorem_1_2_intervalDomain_of_a_pos_b_zero`: numerical instance. -/
example : ¬ Theorem_1_2 intervalDomain theorem12IntervalRefutationParams :=
  not_Theorem_1_2_intervalDomain_of_a_pos_b_zero
    theorem12IntervalRefutationParams
    (by norm_num [theorem12IntervalRefutationParams])
    (by norm_num [theorem12IntervalRefutationParams])
    (by norm_num [theorem12IntervalRefutationParams])
    (by norm_num [theorem12IntervalRefutationParams])
    (by norm_num [theorem12IntervalRefutationParams, chiBeta])

/-! ## Errata E4 (auxiliary row; cross-item instance of a Theorem 1.3 row) -/

open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
  Chemotaxis.Paper2.IntervalSharpSemigroupLogisticConditions in
/-- `Theorem_1_3_intervalDomainM_caseIVGuardCounter` is dominated by
`Theorem_1_3_intervalDomainM_of_m_lt_one` (row of Theorem 1.3): instance at m = 1/4. -/
example : Theorem_1_3 intervalDomainM caseIVGuardCounterParams caseIVGuardCounterConstants :=
  Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_of_m_lt_one
    caseIVGuardCounterParams caseIVGuardCounterConstants
    (by norm_num [caseIVGuardCounterParams])

/-! ## Slow chemotaxis, interval -/

open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set in
/-- `Chemotaxis.SlowChemotaxis.exists_datum_liminf_infValue_eq_zero` is dominated by
`Chemotaxis.SlowChemotaxis.exists_datum_finite_time_vanishing`: last conjunct via the
library lemma `liminf_infValue_eq_zero`. -/
example (p : CM2Params) (hχ : 0 < p.χ₀) (hm : p.m < 1) :
    ∃ u₀ : intervalDomainPoint → ℝ, PaperPositiveInitialDatum intervalDomainM u₀ ∧
      Nonempty (Paper2MaximalContinuation intervalDomainM p u₀) ∧
      ∀ branch : Paper2MaximalContinuation intervalDomainM p u₀,
        ∃ (Tmax : ℝ) (u v : ℝ → intervalDomainPoint → ℝ) (hT : 0 < Tmax)
          (hsol : IsPaper2ClassicalSolution intervalDomainM p Tmax u v)
          (htrace : InitialTrace intervalDomainM u₀ u)
          (halt : FiniteHorizonAlternative intervalDomainM Tmax u)
          (hmge : 1 ≤ p.m → MGeOneFiniteHorizonAlternative intervalDomainM Tmax u),
          branch = .finite Tmax u v hT hsol htrace halt hmge ∧
          (∀ t ∈ Ioo 0 Tmax, ∀ x, u t x < 3) ∧
          liminf (fun t => intervalDomainM.infValue (u t)) (𝓝[<] Tmax) = 0 := by
  obtain ⟨u₀, hu₀, hne, h⟩ :=
    Chemotaxis.SlowChemotaxis.exists_datum_finite_time_vanishing p hχ hm
  refine ⟨u₀, hu₀, hne, fun branch => ?_⟩
  obtain ⟨Tmax, u, v, hT, hsol, htrace, halt, hmge, hb, hupper, hsmall⟩ := h branch
  exact ⟨Tmax, u, v, hT, hsol, htrace, halt, hmge, hb, hupper,
    Chemotaxis.SlowChemotaxis.liminf_infValue_eq_zero hsol hupper hsmall⟩

/-! ## Slow chemotaxis, smooth domain -/

open Set in
/-- `Chemotaxis.HigherDim.finite_time_vanishing` is dominated by
`Chemotaxis.HigherDim.no_solution_past`: the uniform bound `M` excludes the
upper-blowup side of the assumed alternative. -/
example {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : Chemotaxis.HigherDim.IsSmoothBoundedDomain Ω φ)
    (P : Chemotaxis.HigherDim.Parameters) :
    ∃ (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ε τ : ℝ),
      ContDiff ℝ 2 u₀ ∧ 0 < ε ∧ (∀ x, ε ≤ u₀ x) ∧
        Chemotaxis.HigherDim.NeumannBC Ω φ u₀ ∧ 0 < τ ∧
      ∀ (T : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ), 0 < T →
        Chemotaxis.HigherDim.IsSolution Ω φ P T u₀ u v →
        ((∀ K : ℝ, ∀ s ∈ Ico 0 T, ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, K < u t x) ∨
          (∀ δ > 0, ∀ s ∈ Ico 0 T, ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, u t x < δ)) →
        T ≤ τ ∧ ∀ δ > 0, ∀ s ∈ Ico 0 T, ∃ t ∈ Ioo s T, ∃ x ∈ closure Ω, u t x < δ := by
  obtain ⟨u₀, ε, τ, M, hu₀, hε, hlow, hbc, hτ, hsol⟩ :=
    Chemotaxis.HigherDim.no_solution_past hn hΩ P
  refine ⟨u₀, ε, τ, hu₀, hε, hlow, hbc, hτ, fun T u v hT h halt => ?_⟩
  obtain ⟨hTτ, hM⟩ := hsol T u v h
  refine ⟨hTτ, halt.resolve_left fun hunb => ?_⟩
  obtain ⟨t, ht, x, hx, hlt⟩ := hunb M 0 ⟨le_rfl, hT⟩
  exact absurd (hM t ⟨ht.1.le, ht.2⟩ x hx) (not_le.2 hlt)

end

end Slice_p2

/-! # Slice p3: Paper 3 (CRS-II), CRS-II errata, general-m stability -/

section Slice_p3

/-! ## Paper 3 (CRS-II): dominance claims -/

/- Theorem 2.1 part (1): dominated by `Theorem_2_1_corrected_intervalDomainM` (first conjunct). -/
open Chemotaxis.Paper2 Chemotaxis.Paper3 Chemotaxis.IntervalDomain in
example (p : CM2Params) : Theorem_2_1_part1_corrected intervalDomainM p :=
  (Theorem_2_1_corrected_intervalDomainM p).1

/- Theorem 2.1 part (2): dominated by `Theorem_2_1_corrected_intervalDomainM` (second conjunct). -/
open Chemotaxis.Paper2 Chemotaxis.Paper3 Chemotaxis.IntervalDomain in
example (p : CM2Params) : Theorem_2_1_part2 intervalDomainM p :=
  (Theorem_2_1_corrected_intervalDomainM p).2.1

/- Theorem 2.1 part (3): dominated by `Theorem_2_1_corrected_intervalDomainM` (third conjunct). -/
open Chemotaxis.Paper2 Chemotaxis.Paper3 Chemotaxis.IntervalDomain in
example (p : CM2Params) : Theorem_2_1_part3 intervalDomainM p :=
  (Theorem_2_1_corrected_intervalDomainM p).2.2.1

/- Theorem 2.1 part (4): dominated by `Theorem_2_1_corrected_intervalDomainM` (fourth conjunct,
same constants package). -/
open Chemotaxis.Paper2 Chemotaxis.Paper3 Chemotaxis.IntervalDomain in
example (p : CM2Params) :
    Theorem_2_1_part4_physicalMass intervalDomainM p
      (intervalDomainMPhysicalPart4Constants p) :=
  (Theorem_2_1_corrected_intervalDomainM p).2.2.2

/- Theorem 2.2 concrete: dominated by `intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum`
(instance at the concrete package, which uses the critical spectrum by `rfl`). -/
open Chemotaxis.Paper2 Chemotaxis.Paper3 Chemotaxis.IntervalDomain in
example (p : CM2Params) (M0 uBar vLower : ℝ) :
    Theorem_2_2_EventualExponentialStability
      intervalDomainM p unitIntervalNeumannSpectrum
        intervalDomainMSectorialStabilityNorms
        (intervalDomainMSectorialPaper3Constants p M0 uBar vLower) :=
  intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum p
    (intervalDomainMSectorialPaper3Constants p M0 uBar vLower)
    (intervalDomainMSectorialPaper3Constants_usesCriticalSpectrum p M0 uBar vLower)

/- Theorem 2.5 minimal1: dominated by `intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula`
(left disjunct of `MinimalGlobalStabilityFormulaConditionFullM`). -/
open Chemotaxis.Paper2 Chemotaxis.Paper3 Chemotaxis.IntervalDomain in
example (p : CM2Params) (hN : p.N = 1)
    (hm : 1 ≤ p.m ∧ p.m < 2) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) {uStar : ℝ} (huStar : 0 < uStar)
    (hcond : MinimalGlobalStabilityFormulaConditionM p uStar
      (intervalDomainMMinimalEventualBoxConstants p uStar).1
      (intervalDomainMMinimalEventualBoxConstants p uStar).2) :
    EventuallyGloballyExponentiallyStableMinimal intervalDomainM p
      intervalDomainMSectorialStabilityNorms
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 :=
  intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula
    p hN hm ha0 hb0 hbeta huStar (Or.inl hcond)

/- Theorem 2.5 minimal2: dominated by `intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula`
(right disjunct of `MinimalGlobalStabilityFormulaConditionFullM`). -/
open Chemotaxis.Paper2 Chemotaxis.Paper3 Chemotaxis.IntervalDomain in
example (p : CM2Params) (hN : p.N = 1)
    (hm : 1 ≤ p.m ∧ p.m < 2) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) {uStar : ℝ} (huStar : 0 < uStar)
    (hcond : MinimalGlobalStabilityFormulaCondition2M p uStar
      (intervalDomainMMinimalEventualBoxConstants p uStar).1
      (intervalDomainMMinimalEventualBoxConstants p uStar).2) :
    EventuallyGloballyExponentiallyStableMinimal intervalDomainM p
      intervalDomainMSectorialStabilityNorms
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 :=
  intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula
    p hN hm ha0 hb0 hbeta huStar (Or.inr hcond)

/-- General-m stability (m = 3 branch) `minimalSensitivitySecondJet_neg`: dominated by
`minimalSensitivitySecondJet_eq` (the closed form is visibly negative). -/
example : Chemotaxis.M3Counterexample.minimalSensitivitySecondJet < 0 := by
  rw [Chemotaxis.M3Counterexample.minimalSensitivitySecondJet_eq]
  have hnum : 0 < 6 * Real.pi ^ 4 + 37 * Real.pi ^ 2 + 25 := by positivity
  have hneg : -(6 * Real.pi ^ 4 + 37 * Real.pi ^ 2 + 25) < 0 := by linarith
  exact div_neg_of_neg_of_pos hneg (by positivity)

/-! ### Cross-item duplicates: CRS-II Lemmas A.2–A.4 are definitional aliases of CRS-I Lemmas 2.1–2.3 -/

/-- Lemma A.2 root is the CRS-I Lemma 2.1 root (`CorrectedLemma_A_2 := CorrectedLemma_2_1`). -/
example : Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.CorrectedLemma_A_2 :=
  Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_1

/-- Lemma A.3 root is the CRS-I Lemma 2.2 root. -/
example : Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.CorrectedLemma_A_3 :=
  Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_2

/-- Lemma A.4 root is the CRS-I Lemma 2.3 root. -/
example : Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.CorrectedLemma_A_4 :=
  Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_3

/-! ### Optional: encoding transport at m = 1 (not dominance claims)

If these compile, the m = 1 `intervalDomain` rows of CRS-II Theorems 2.3 and 2.4 follow from the
general-m `intervalDomainM` rows, and can be demoted. Theorem 2.5 has no analogue: its m = 1 row
uses a different threshold formula. -/

/- CRS-II Theorem 2.3, m = 1 `intervalDomain` row, from the `intervalDomainM` row. -/
open Chemotaxis.Paper2 Chemotaxis.Paper3 Chemotaxis.IntervalDomain in
example (p : CM2Params) (hm : p.m = 1) :
    Theorem_2_3_EventualGlobalStability
      intervalDomain p intervalDomainSectorialStabilityNorms := by
  have hT : ∀ u v : ℝ → intervalDomainPoint → ℝ,
      PositiveGlobalBoundedSolution intervalDomain p u v →
        PositiveGlobalBoundedSolution intervalDomainM p u v :=
    fun u v huv =>
      ⟨fun T hT0 =>
          isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm (huv.1 T hT0),
        huv.2.1, huv.2.2⟩
  intro hχ hm1
  have hM := intervalDomainM_Theorem_2_3_EventualGlobalStability p hχ hm1
  refine ⟨fun ha hb => ?_, fun ha0 hb0 uStar huStar => ?_⟩
  · obtain ⟨hg, he⟩ := hM.1 ha hb
    exact ⟨fun u v huv => hg u v (hT u v huv),
      fun u v huv => he u v (hT u v huv)⟩
  · obtain ⟨hg, he⟩ := hM.2 ha0 hb0 uStar huStar
    exact ⟨fun u v huv hmass => hg u v (hT u v huv) hmass,
      fun u v huv hmass => he u v (hT u v huv) hmass⟩

/- CRS-II Theorem 2.4, m = 1 `intervalDomain` row, from the `intervalDomainM` row. -/
open Chemotaxis.Paper2 Chemotaxis.Paper3 Chemotaxis.IntervalDomain in
example (p : CM2Params) (hm : p.m = 1) :
    Theorem_2_4_EventualGlobalStabilityFormula intervalDomain p
      intervalDomainSectorialStabilityNorms
      (unitIntervalNormalizedResolverGradientConstant p) := by
  have hT : ∀ u v : ℝ → intervalDomainPoint → ℝ,
      PositiveGlobalBoundedSolution intervalDomain p u v →
        PositiveGlobalBoundedSolution intervalDomainM p u v :=
    fun u v huv =>
      ⟨fun T hT0 =>
          isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm (huv.1 T hT0),
        huv.2.1, huv.2.2⟩
  intro ha' hb' hβ hα hγ ha hb
  dsimp only
  intro hcond
  obtain ⟨hg, he⟩ :=
    intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula p ha' hb' hβ hα hγ ha hb hcond
  exact ⟨fun u v huv => hg u v (hT u v huv),
    fun u v huv => he u v (hT u v huv)⟩

end Slice_p3

