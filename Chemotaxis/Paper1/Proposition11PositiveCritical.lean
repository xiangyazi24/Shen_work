import Chemotaxis.Paper1.Proposition11PositiveErrata
import Chemotaxis.Paper1.WholeLineCauchyChiPosRangeBound
import Chemotaxis.Paper1.WholeLineCauchyLongTimeBound

open Chemotaxis.Paper1

/-!
# Proposition 1.1(2), the critical window covered by the `MChi` ceiling

Mirror of `Proposition_1_1_negative_branch` for positive sensitivity at the
critical exponent `α = m + γ - 1`, on the full window `χ < 1` where the
relaxing `MChi` ceiling is defined and is a supersolution.

This is a FAITHFUL PARTIAL of the paper's Proposition 1.1(2): the source
permits the wider window `paper1PositiveCriticalThreshold` (see
`Proposition11PositiveErrata.lean`), whose complement
`1 ≤ χ` is proved there to be nonempty and is obtained in the paper by a local
`L^p` iteration; no constant-ceiling comparison can reach it, since `MChi` is
not even defined once `χ ≥ 1`.  The
supercritical branch `m + γ - 1 < α` is covered separately and needs no
smallness on `χ` at all.
-/

open Filter Topology

noncomputable section

namespace Chemotaxis.Paper1

/-- The critical positive-sensitivity window of Proposition 1.1(2): global
existence, a time-uniform range bound, eventual uniform boundedness, and the
paper's `MChi` limsup ceiling. -/
theorem Proposition_1_1_positive_critical_branch
    (p : CMParams) (hχ : 0 < p.χ) (hχ_lt : p.χ < 1)
    (hcritical : p.α = p.m + p.γ - 1)
    (u₀ : ℝ → ℝ) (hu₀ : PaperNonnegativeInitialDatum u₀) :
    ∃ u v : ℝ → ℝ → ℝ,
      IsGlobalNonnegativeCauchySolutionFrom p u₀ u v ∧
      (∀ t x, 0 ≤ t → u t x ≤ max (MChi p) ‖wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1‖) ∧
      UniformEventuallyBounded u ∧
      UniformLimsupLe u (MChi p) := by
  let w : WholeLineBUC := wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1
  have hw0 : ∀ x, 0 ≤ w.1 x := by
    intro x
    exact hu₀.2 x
  have hregime : WholeLineCauchyCeilingRegime p :=
    Or.inr ⟨hχ.le, Or.inr ⟨hχ_lt, hcritical⟩⟩
  have hrange : ∀ t x, 0 ≤ t →
      wholeLineCauchyGlobalU p w t x ≤ max (MChi p) ‖w‖ := by
    intro t x ht
    exact wholeLineCauchyGlobal_le_max_of_chi_pos
      p hχ hχ_lt hcritical hregime w hw0 ht x
  have hnonneg : ∀ t x, 0 ≤ t → 0 ≤ wholeLineCauchyGlobalU p w t x := by
    intro t x ht
    exact wholeLineCauchyGlobal_nonnegative p hregime w hw0 ht x
  refine ⟨wholeLineCauchyGlobalU p w, wholeLineCauchyGlobalV p w, ?_, hrange,
    ⟨max (MChi p) ‖w‖, ?_⟩,
    wholeLineCauchyGlobal_uniformLimsupLe_MChi_of_chi_pos
      p hχ hχ_lt hcritical hregime w hw0⟩
  · exact wholeLineCauchyGlobal_isGlobalNonnegativeCauchySolutionFrom
              p hregime w hw0
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht x
    rw [abs_of_nonneg (hnonneg t x ht)]
    exact hrange t x ht


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
