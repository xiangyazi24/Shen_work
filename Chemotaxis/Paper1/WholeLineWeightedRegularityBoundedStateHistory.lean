import Chemotaxis.Paper1.WholeLineWeightedRegularitySemigroupHistoryNatural

open Chemotaxis.PDE

open Filter MeasureTheory Set Topology
open scoped Interval

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Measurable bounded-state heat histories

The terminal weighted-heat history does not require continuity of its
`L²` datum trajectory.  Almost-everywhere strong measurability is enough:
simple datum histories give measurable heat histories by linearity, and the
general case follows by pointwise simple-function approximation.
-/

/-- A strongly measurable `L²` datum trajectory has a strongly measurable
terminal weighted-heat history on every compact time interval. -/
theorem weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_stronglyMeasurable
    {eta c tau a r : ℝ} {G : ℝ → WholeLineRealL2}
    (hG : StronglyMeasurable G) :
    AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (G q))
      (volume.restrict (Set.Icc a r)) := by
  induction G, hG using StronglyMeasurable.induction with
  | ind Z hs =>
      have hbase : AEStronglyMeasurable
          (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) Z)
          (volume.restrict (Set.Icc a r)) :=
        (weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable
          (eta := eta) (c := c) (tau := tau)
          (F := fun _ : ℝ => Z) continuous_const).mono_measure
            Measure.restrict_le_self
      have hind := hbase.indicator hs
      exact hind.congr (Eventually.of_forall fun q => by
        simp only [Set.indicator]
        split
        · rfl
        · exact (map_zero
            (weightedMovingHeatL2Semigroup eta c (tau - q))).symm)
  | add hF hG hFG hdis ihF ihG =>
      exact (ihF.add ihG).congr (Eventually.of_forall fun q => by
        simp only [Pi.add_apply, map_add])
  | lim hF hG ih hlim =>
      apply aestronglyMeasurable_of_tendsto_ae atTop ih
      exact Eventually.of_forall fun q => by
        exact Filter.Tendsto.comp
                  ((weightedMovingHeatL2Semigroup eta c (tau - q)).continuous.tendsto
                    _) (hlim q)

/-- An almost-everywhere strongly measurable `L²` datum trajectory has a
measurable terminal weighted-heat history.  This is the continuity-free
history interface used by bounded restart arguments. -/
theorem weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_aestronglyMeasurable
    {eta c tau a r : ℝ} {G : ℝ → WholeLineRealL2}
    (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (G q))
      (volume.restrict (Set.Icc a r)) := by
  let Gm : ℝ → WholeLineRealL2 := hG.mk G
  have hm : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (Gm q))
      (volume.restrict (Set.Icc a r)) :=
    weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_stronglyMeasurable
      (eta := eta) (c := c) (tau := tau) (a := a) (r := r)
      hG.stronglyMeasurable_mk
  apply hm.congr
  filter_upwards [hG.ae_eq_mk.filter_mono ae_restrict_le]
    with q hq
  rw [show Gm q = G q by simpa only [Gm] using hq.symm]

/-- Joint measurability of a scalar source gives strong measurability of its
weighted-heat history.  This is the scalar product-space companion to the
preceding Hilbert-valued history theorem. -/
theorem weightedMovingHeatEta_history_stronglyMeasurable_of_joint_measurable_bounded
    {eta c tau : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    StronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatEta eta c (tau - z.1) (f z.1) z.2) := by
  let raw : (ℝ × ℝ) × ℝ → ℝ := fun z =>
    weightedMovingHeatMarkovKernel eta c (tau - z.1.1) z.1.2 z.2 *
      f z.1.1 z.2
  have hraw : StronglyMeasurable raw := by
    apply Measurable.stronglyMeasurable
    dsimp only [raw, weightedMovingHeatMarkovKernel, heatKernel]
    fun_prop
  have hint : StronglyMeasurable
      (fun z : ℝ × ℝ => ∫ y : ℝ, raw (z, y)) :=
    hraw.integral_prod_right'
  have hgrowth : Continuous (fun z : ℝ × ℝ =>
      weightedMovingHeatGrowth eta c (tau - z.1)) := by
    dsimp only [weightedMovingHeatGrowth]
    fun_prop
  have hprod := hgrowth.stronglyMeasurable.mul hint
  exact hprod



end Chemotaxis.Paper1
