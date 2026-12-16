import Chemotaxis.Paper1.WaveNegativeRotheParameters
import Chemotaxis.Paper1.WaveNegativePinnedSchauder
import Chemotaxis.Paper1.WaveNegativeSelfStepClosedGraph
import Chemotaxis.Paper1.NegativeRawWaveDerivativeConsequences

open Chemotaxis.Paper1

open Filter Topology

noncomputable section

namespace Chemotaxis.Paper1

/-- Canonical strict lower-barrier coefficient. -/
def paper1NegativeRotheD (p : CMParams) (c : ℝ) : ℝ :=
  max 1
    (paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
      p.m p.γ c + 1)

theorem paper1NegativeRotheD_one_le (p : CMParams) (c : ℝ) :
    1 ≤ paper1NegativeRotheD p c :=
  le_max_left _ _

theorem paper1NegativeRotheD_gt (p : CMParams) (c : ℝ) :
    paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
        p.m p.γ c < paper1NegativeRotheD p c := by
  unfold paper1NegativeRotheD
  exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)

/-- Canonical global Green-step constants supplied by the large-parameter
theorem, including the lower-pinned successor comparison gap. -/
noncomputable def paper1NegativeLocalStepScalars
    (p : CMParams) {c : ℝ}
    (hα : p.α ≤ p.m + p.γ - 1) (hχ : p.χ ≤ 0)
    (hc : cStarLower p < c) :
    Paper1NegativeLocalStepScalarData p c (paper1NegativeRotheD p c) :=
  Classical.choice
    (paper1NegativeLocalStepScalarData_exists p (paper1NegativeRotheD p c)
      hα hχ hc)









/-- Unconditional negative headline construction.  A direct Schauder fixed
point of the genuine cross-frozen self implicit step replaces the obsolete
family-level Rothe no-drop residual; all source-box, Green compactness,
closed-graph, and compact-convex hypotheses are internal theorems. -/
theorem paper1_negativeConstruction_selfStep :
    ∀ p : CMParams, p.α ≤ p.m + p.γ - 1 → p.χ ≤ 0 →
      ∀ c : ℝ, cStarLower p < c →
        ∃ U : ℝ → ℝ,
          FrozenStationaryWaveProfile p c U ∧
          (∀ x, deriv U x ≤ 0) ∧
          (∀ x, deriv (frozenElliptic p U) x ≤ 0) ∧
          ShenUpperBoundNegative c U ∧
          ∀ κ₁, kappa c < κ₁ →
            κ₁ < negativeBranchTailCap p c →
              HasWaveRightTailAsymptotic c κ₁ U := by
  intro p hα hχ c hc
  let hcond := negativePaperLemma42ExactConditions_of_branchCap p hα hχ hc
  let D := paper1NegativeRotheD p c
  let s := paper1NegativeLocalStepScalars p hα hχ hc
  obtain ⟨U, hU, _hfix, hstat, hUdiff, hUderivDiff, hsourceTail⟩ :=
    paperNegativePinned_fixed_stationary_of_selfStep
      hcond (paper1NegativeRotheD_gt p c)
      (paper1NegativeRotheD_one_le p c) s
  have hUpin : InLowerPinnedMonotoneTrap (kappa c) 1
      (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) U :=
    hU.toLowerPinned
  have hgap : 0 < negativeBranchTailCap p c - kappa c :=
    sub_pos.mpr hcond.hgap
  have hDpos : 0 < D := D_pos_of_paperDMin_lt hcond
    (paper1NegativeRotheD_gt p c)
  have hnontriv : ProfileNontrivial U :=
    profileNontrivial_of_lowerBarrierRaw_tail_bound hcond
      (paper1NegativeRotheD_gt p c) (fun x _hx => hUpin.lower x)
  have hpos : ∀ x, 0 < U x :=
    stationaryProfile_strictlyPositive_of_trap_regularity
      one_pos hUpin.bare hstat hUdiff hUderivDiff hnontriv
  have hsource : FrozenStationaryGreenSourceTail c s.lam U := by
    simpa [PaperGreenSourceTailData, FrozenStationaryGreenSourceTail] using
      hsourceTail
  have hflat : FrozenStationaryFlatAtLeft p U :=
    frozenStationaryFlatAtLeft_of_green_source_tail
      s.hlam one_pos hUpin hUdiff hsource
  have hleft : Tendsto U atBot (nhds 1) :=
    InMonotoneWaveTrapSet.tendsto_atBot_one_of_stationary_flat_and_lowerBarrierRaw_pin
      hcond.hκ0 hgap hDpos hUpin.bare hUpin.lower hflat hstat
  have hright : Tendsto U atTop (nhds 0) :=
    hUpin.bare.tendsto_atTop_zero hcond.hκ0
  have hcpos : 0 < c := by
    rw [hcond.hc]
    have hinv : 0 < (kappa c)⁻¹ := inv_pos.mpr hcond.hκ0
    nlinarith [hcond.hκ0, hinv]
  let hprofile : FrozenStationaryWaveProfile p c U :=
    FrozenStationaryWaveProfile.mk_auto_limits hcpos hpos
      hUpin.bare.trap.cunif_bdd hstat hleft hright
  have hstrict0 : U 0 < 1 := by
    refine lt_of_le_of_ne (hUpin.bare.le_M 0) ?_
    intro hU0
    exact upperBarrier_interfaceNoContact_of_profile_differentiable
      hcond.hκ0 one_pos hUpin.bare hUdiff 0 (by simp) hU0
  have hupper : ShenUpperBoundNegative c U :=
    ShenUpperBoundNegative_of_strictAtZero hcond.hκ0 hUpin.bare
      hprofile.U_pos hstrict0
  have htail : ∀ κ₁, kappa c < κ₁ →
      κ₁ < negativeBranchTailCap p c →
        HasWaveRightTailAsymptotic c κ₁ U :=
    lowerPinnedRawMonotoneTrap_tail_family_for_branch
      (le_trans zero_le_one (paper1NegativeRotheD_one_le p c))
      (by simp [negativeBranchTailCap]) hUpin
  exact ⟨U, hprofile, hUpin.bare.deriv_nonpos,
    frozenElliptic_deriv_nonpos_of_monotone_trap
      p (kappa c) 1 U hUpin.bare,
    hupper, htail⟩
















section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
