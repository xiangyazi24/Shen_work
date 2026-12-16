/-
  Negative Paper 1 Route-A assembly at the sharp right-tail cap.
-/
import Chemotaxis.Paper1.StationaryUpperTail
import Chemotaxis.Paper1.WavePaperWaveDerivative
import Chemotaxis.Paper1.WaveLemma42LowerBarrierBounds
import Chemotaxis.Paper1.WavePaperAdaptiveSourceCompactness
import Chemotaxis.Paper1.WaveLocalUniformClosedGraph
import Chemotaxis.Paper1.WaveUniformModulusTrap
import Chemotaxis.Paper1.WaveLocalStepConstruction
import Chemotaxis.Paper1.WaveLemma42Paper
import Chemotaxis.Paper1.CompactConvexProfileSchauder
import Chemotaxis.Paper1.WaveLowerRawApproxOperator
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Chemotaxis.Paper1.UpperBarrierContact

open Chemotaxis.Paper1

namespace Chemotaxis.Paper1

noncomputable section

/-- The sharp branch endpoint, used as the raw lower-barrier exponent. -/
def negativeBranchTailCap (p : CMParams) (c : ℝ) : ℝ :=
  min ((1 + p.α) * kappa c) (min (p.m * kappa c + 1 / 2) 1)

theorem kappa_lt_negativeBranchTailCap
    (p : CMParams) {c : ℝ} (hc : cStarLower p < c) :
    kappa c < negativeBranchTailCap p c := by
  have hc2 : 2 < c := two_lt_of_cStarLower_lt hc
  have hκpos : 0 < kappa c := kappa_pos_of_cStarLower_lt hc
  have hκlt1 : kappa c < 1 := kappa_lt_one_of_two_lt hc2
  have hcoeff : (1 : ℝ) < 1 + p.α := by linarith [p.hα]
  have hleft : kappa c < (1 + p.α) * kappa c := by
    calc
      kappa c = (1 : ℝ) * kappa c := by ring
      _ < (1 + p.α) * kappa c :=
        mul_lt_mul_of_pos_right hcoeff hκpos
  have hmk : kappa c ≤ p.m * kappa c := by
    calc
      kappa c = (1 : ℝ) * kappa c := by ring
      _ ≤ p.m * kappa c :=
        mul_le_mul_of_nonneg_right p.hm hκpos.le
  have hmid : kappa c < p.m * kappa c + 1 / 2 := by linarith
  simpa [negativeBranchTailCap] using lt_min hleft (lt_min hmid hκlt1)

/-- Negative Lemma 4.2 conditions at the exact headline tail endpoint. -/
theorem negativePaperLemma42ExactConditions_of_branchCap
    (p : CMParams) {c : ℝ}
    (hα : p.α ≤ p.m + p.γ - 1) (hχ : p.χ ≤ 0)
    (hc : cStarLower p < c) :
    PaperLemma42ExactConditions p c (kappa c)
      (negativeBranchTailCap p c) 1 :=
  { hκ0 := kappa_pos_of_cStarLower_lt hc
    hκ1 := kappa_lt_one_of_two_lt (two_lt_of_cStarLower_lt hc)
    hgap := kappa_lt_negativeBranchTailCap p hc
    hrange := by simp [negativeBranchTailCap]
    hM := le_rfl
    hc := (kappa_add_inv_eq_of_two_lt (two_lt_of_cStarLower_lt hc)).symm
    hχ := hχ
    hα_le := hα }




section AxiomAudit
end AxiomAudit

end

end Chemotaxis.Paper1
