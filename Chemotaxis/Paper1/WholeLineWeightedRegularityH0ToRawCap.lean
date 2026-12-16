import Chemotaxis.Paper1.WholeLineWeightedRegularityDampedH0
import Chemotaxis.Paper1.WholeLineWeightedRegularityCrudeRawDQ
import Chemotaxis.Paper1.WholeLineWeightedRegularityRawDQIdentity

open Function MeasureTheory Real Set

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Exact-weight H0 bounds as fixed-cap raw-DQ inputs

The damped H0 propagation theorem gives a bound in the full exponential
weight.  This file turns that bound into the four fixed-cap inputs consumed by
the raw-DQ history estimates.  The conversion is independent of the cap
radius and does not use any weighted spatial derivative.
-/

/-- Full exponential H0 control dominates the value energy at every fixed
logistic cap, with the same bound. -/
theorem capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
    {eta R F : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    Integrable (fun x : ℝ => capWeight eta R x * |w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤ F ^ 2 := by
  have hcap : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2) :=
    capWeight_mul_sq_integrable_of_full hw hfull
  refine ⟨hcap, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤
        ∫ x : ℝ, Real.exp (2 * eta * x) * |w x| ^ 2 := by
      apply integral_mono hcap hfull
      intro x
      exact mul_le_mul_of_nonneg_right
        (capWeight_le_full eta R x) (sq_nonneg _)
    _ ≤ F ^ 2 := hfull_energy

/-- Full exponential H0 control produces the crude fixed-step raw-DQ cap
bound.  The displayed constant depends on the step but not on the cap
radius. -/
theorem capWeighted_rawSpatialDifferenceQuotient_integrable_and_energy_le_of_fullWeightedL2
    {eta R h F : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0) (hF : 0 ≤ F)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    Integrable (fun x : ℝ => capWeight eta R x *
      |rawSpatialDifferenceQuotient eta h w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ≤
      (eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2 := by
  have hvalue :=
    capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
      (R := R) hw hfull hfull_energy
  obtain ⟨Z, hZrep, hZnorm⟩ :=
    exists_capWeighted_rawSpatialDifferenceQuotientL2_of_value
      heta hh hF hw hvalue.1 hvalue.2
  have hK : 0 ≤ eta * F +
      Real.sqrt
        (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F :=
    add_nonneg (mul_nonneg heta hF)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  have hcap := capEnergy_of_wholeLineRealL2_rep hK Z
    (by simpa only [rawSpatialDifferenceQuotient] using hZrep) hZnorm
  exact hcap

/-- Bundled fixed-cap value/raw-DQ inputs obtained from one exact-weight H0
bound. -/
theorem capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
    {eta R h F : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0) (hF : 0 ≤ F)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    (Integrable (fun x : ℝ => capWeight eta R x * |w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤ F ^ 2) ∧
    (Integrable (fun x : ℝ => capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ≤
      (eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2) := by
  exact ⟨
    capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
      (R := R) hw hfull hfull_energy,
    capWeighted_rawSpatialDifferenceQuotient_integrable_and_energy_le_of_fullWeightedL2
      (R := R) heta hh hF hw hfull hfull_energy⟩

/-- Uniform-in-time exact-weight H0 control supplies the four hypotheses used
by the one-step raw-DQ histories, simultaneously for every cap radius. -/
theorem capWeighted_value_rawDQ_window_hypotheses_of_fullWeightedL2
    {eta h F H : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0) (hF : 0 ≤ F)
    {w : ℝ → ℝ → ℝ}
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) H, Continuous (w s))
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) H,
      Integrable (fun x : ℝ =>
        Real.exp (2 * eta * x) * |w s x| ^ 2))
    (hfull_energy : ∀ s ∈ Set.Icc (0 : ℝ) H,
      (∫ x : ℝ, Real.exp (2 * eta * x) * |w s x| ^ 2) ≤ F ^ 2) :
    ∀ R : ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) H,
        Integrable (fun x : ℝ => capWeight eta R x * |w s x| ^ 2)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) H,
        Integrable (fun x : ℝ => capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (w s) x| ^ 2)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) H,
        (∫ x : ℝ, capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (w s) x| ^ 2) ≤
        (eta * F +
          Real.sqrt
            (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) H,
        (∫ x : ℝ, capWeight eta R x * |w s x| ^ 2) ≤ F ^ 2) := by
  intro R
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
      (R := R) heta hh hF (hw s hs) (hfull s hs)
        (hfull_energy s hs)).1.1
  · intro s hs
    exact (capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
      (R := R) heta hh hF (hw s hs) (hfull s hs)
        (hfull_energy s hs)).2.1
  · intro s hs
    exact (capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
      (R := R) heta hh hF (hw s hs) (hfull s hs)
        (hfull_energy s hs)).2.2
  · intro s hs
    exact (capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
      (R := R) heta hh hF (hw s hs) (hfull s hs)
        (hfull_energy s hs)).1.2

/-- Canonical co-moving specialization of the preceding window producer.
Its output order is exactly `hvalue`, `hraw`, `hraw_energy`,
`hvalue_energy` from the one-step raw-DQ history interface. -/
theorem capWeighted_coMoving_value_rawDQ_window_hypotheses_of_fullWeightedL2
    {T eta h c F : ℝ} (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (hh : h ≠ 0) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2))
    (hfull_energy : ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2) :
    ∀ R : ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (fun x : ℝ => capWeight eta R x *
          |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x| ^ 2)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (fun x : ℝ => capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        (∫ x : ℝ, capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤
        (eta * F +
          Real.sqrt
            (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        (∫ x : ℝ, capWeight eta R x *
          |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x| ^ 2) ≤ F ^ 2) := by
  let w : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - W.1 x
  have hw : ∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (w s) := by
    intro s _hs
    exact ((wholeLineBUCTrajectoryExtend hT Traj s).1.continuous.comp
      (continuous_id.add continuous_const)).sub W.1.continuous
  simpa only [w] using
    capWeighted_value_rawDQ_window_hypotheses_of_fullWeightedL2
      heta hh hF hw hfull hfull_energy



end Chemotaxis.Paper1
