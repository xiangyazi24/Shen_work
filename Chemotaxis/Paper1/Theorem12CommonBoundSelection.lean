import Chemotaxis.Paper1.Theorem12ConcreteBudget

open Chemotaxis.Paper1

open Filter Topology MeasureTheory

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Selecting the strict Section 5 common bound

The eventual ceiling in Section 5 is a limsup bound by `MChi`; it does not
give the exact eventual pointwise bound `u <= MChi`.  The paper therefore
chooses a slightly larger common bound.  This file justifies that choice:
the corrected energy coefficient depends continuously on the common bound,
so its strict negativity at `MChi` persists at some `M > MChi`.
-/

/-- The corrected scalar energy coefficient is continuous in a positive
common profile bound.  Positivity is needed because some real powers have
negative exponents. -/
theorem weightCommonQuadratic_continuousAt
    (p : CMParams) {M : ℝ} (hM : 0 < M) (c η : ℝ) :
    ContinuousAt
      (fun R => weightQuadratic c
        (weightCommonA p R) (weightCommonB p R) η) M := by
  unfold weightQuadratic weightCommonA weightCommonB
    commonB1 commonB2 commonB3 commonB4
    commonResolverK fluxB1Cap
    fluxB2BoundFromDerivativeData
    weightCorrectedAFromBounds weightCorrectedBFromBounds
    correctedResolverCapFactor
  have hMne : M ≠ 0 := ne_of_gt hM
  have hpow_mg : ContinuousAt (fun R : ℝ => R ^ (p.m + p.γ - 1)) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_m1 : ContinuousAt (fun R : ℝ => R ^ (p.m - 1)) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_2g1 : ContinuousAt (fun R : ℝ => R ^ (2 * (p.γ - 1))) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_g : ContinuousAt (fun R : ℝ => R ^ p.γ) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_m2 : ContinuousAt (fun R : ℝ => R ^ (p.m - 2)) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_m : ContinuousAt (fun R : ℝ => R ^ p.m) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  fun_prop

/-- Strict negativity of the corrected scalar coefficient persists at some
strictly larger positive common bound. -/
theorem exists_common_bound_gt_of_quadratic_neg
    (p : CMParams) {M0 c η : ℝ} (hM0 : 0 < M0)
    (hneg : weightQuadratic c
      (weightCommonA p M0) (weightCommonB p M0) η < 0) :
    ∃ M : ℝ, M0 < M ∧
      weightQuadratic c
        (weightCommonA p M) (weightCommonB p M) η < 0 := by
  let f : ℝ → ℝ := fun M => weightQuadratic c
    (weightCommonA p M) (weightCommonB p M) η
  have hcont : ContinuousAt f M0 := by
    exact weightCommonQuadratic_continuousAt p hM0 c η
  have hbase : f M0 < 0 := by
    simpa [f] using hneg
  have hpre : f ⁻¹' Set.Iio 0 ∈ 𝓝 M0 :=
    hcont (Iio_mem_nhds hbase)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ, hball⟩
  refine ⟨M0 + δ / 2, by linarith, ?_⟩
  have hmem : M0 + δ / 2 ∈ Metric.ball M0 δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact hball hmem

/-- Specialization of the continuity choice at the paper's asymptotic
ceiling `MChi`. -/
theorem exists_common_bound_gt_MChi_of_quadratic_neg
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    {c η : ℝ}
    (hneg : weightQuadratic c
      (weightConcreteA p) (weightConcreteB p) η < 0) :
    ∃ M : ℝ, MChi p < M ∧
      weightQuadratic c
        (weightCommonA p M) (weightCommonB p M) η < 0 := by
  apply exists_common_bound_gt_of_quadratic_neg p hregime.MChi_pos
  have hsimpa := hneg
  simp only [gt_iff_lt] at hsimpa ⊢; exact hsimpa

/-- Every admissible corrected root-window weight admits a strictly larger
common bound while retaining the negative energy coefficient. -/
theorem exists_common_bound_gt_MChi_of_weight_window
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    {c η : ℝ} (hc : correctedCStarStar p p.χ < c)
    (hminus : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < η)
    (hcap : η < stabilityWeightCap p) :
    ∃ M : ℝ, MChi p < M ∧
      weightQuadratic c
        (weightCommonA p M) (weightCommonB p M) η < 0 := by
  apply exists_common_bound_gt_MChi_of_quadratic_neg p hregime
  simpa using (weightConcreteStabilityBudget p hregime).quadratic_neg
    hc hminus hcap

/-! ## Faithful concrete Section 5 capstone

The analytic core is parameterized by the common eventual bound selected
above.  It is not asked to prove an exact eventual `MChi` ceiling. -/


section Theorem12CommonBoundSelectionAxiomAudit


end Theorem12CommonBoundSelectionAxiomAudit

end Chemotaxis.Paper1
