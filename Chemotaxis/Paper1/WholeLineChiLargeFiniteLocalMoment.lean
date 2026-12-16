import Chemotaxis.Paper1.WholeLineChiLargeNonnegativeEnergyConstruction

/-!
# Uniform local moments on one physical BUC fixed-point segment

The nonnegative energy package gives the same scalar damping estimate as the
strictly-positive package.  Continuity of a BUC trajectory supplies continuity
of the translated local energy at time zero, so the damping estimate closes
uniformly in the terminal time and in the translated centre.
-/

open Filter MeasureTheory Real Set Topology

noncomputable section

namespace Chemotaxis.Paper1

/-- A bounded physical BUC trajectory has continuous translated local energy.
The extension is projected to the compact construction interval, hence the
same spatial majorant works at every ambient time. -/
theorem wholeLineBUCTrajectory_localLpEnergy_continuous
    {M T P κ : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hP : 0 ≤ P) (hκ : 0 < κ)
    (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M)
    (x₀ : ℝ) :
    let u : ℝ → ℝ → ℝ := fun t x =>
      (wholeLineBUCTrajectoryExtend hT U t).1 x
    Continuous (fun t : ℝ => wholeLineLocalLpEnergy P κ u t x₀) := by
  have _ := hM
  dsimp only
  let Ext : ℝ → WholeLineBUC := wholeLineBUCTrajectoryExtend hT U
  let u : ℝ → ℝ → ℝ := fun t x => (Ext t).1 x
  have hExt : Continuous Ext :=
    wholeLineBUCTrajectoryExtend_continuous hT U
  have hstripExt : ∀ s x, u s x ∈ Set.Icc (0 : ℝ) M := by
    intro s x
    dsimp [u, Ext, wholeLineBUCTrajectoryExtend]
    exact hstrip (Set.projIcc 0 T hT s) x
  rw [continuous_iff_continuousAt]
  intro t
  let F : ℝ → ℝ → ℝ := fun s x =>
    (u s x) ^ P * localizingWeightAt κ x₀ x
  let bound : ℝ → ℝ := fun x =>
    M ^ P * localizingWeightAt κ x₀ x
  have hmeas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (F s) volume := by
    filter_upwards [] with s
    exact (((Real.continuous_rpow_const hP).comp
      (WholeLineBUC.isCUnifBdd (Ext s)).1).mul
        continuous_localizingWeightAt).aestronglyMeasurable
  have hbound : ∀ᶠ s in 𝓝 t,
      ∀ᵐ x ∂volume, ‖F s x‖ ≤ bound x := by
    filter_upwards [] with s
    filter_upwards [] with x
    have hu0 := (hstripExt s x).1
    have huM := (hstripExt s x).2
    have hpow := Real.rpow_le_rpow hu0 huM hP
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hu0 P),
      abs_of_pos (localizingWeightAt_pos κ x₀ x)]
    exact mul_le_mul_of_nonneg_right hpow
      (localizingWeightAt_pos κ x₀ x).le
  have hboundInt : Integrable bound volume :=
    (localizingWeightAt_integrable hκ x₀).const_mul (M ^ P)
  have hlim : ∀ᵐ x ∂volume,
      Tendsto (fun s => F s x) (𝓝 t) (𝓝 (F t x)) := by
    filter_upwards [] with x
    have heval : Continuous (fun w : WholeLineBUC => w.1 x) := by
      fun_prop
    have hu : Tendsto (fun s => u s x) (𝓝 t) (𝓝 (u t x)) := by
      change Tendsto (fun s => (Ext s).1 x) (𝓝 t) (𝓝 ((Ext t).1 x))
      exact heval.continuousAt.tendsto.comp
        (show ContinuousAt Ext t from hExt.continuousAt)
    exact (((Real.continuous_rpow_const hP).tendsto (u t x)).comp hu).mul_const _
  have hint := tendsto_integral_filter_of_dominated_convergence
    bound hmeas hbound hboundInt hlim
  change Tendsto
    (fun s => (1 / P) * ∫ x, F s x) (𝓝 t)
      (𝓝 ((1 / P) * ∫ x, F t x))
  exact hint.const_mul (1 / P)


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
