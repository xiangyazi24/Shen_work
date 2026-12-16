import Chemotaxis.Paper1.WholeLineWeightedRegularityRawDQHistory

open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Canonical `L²` profile for the co-moving raw spatial quotient

The Volterra closure for the positive-time spatial difference quotient needs
one canonical `L²` representative at every intermediate time.  The scalar
representative below is defined directly from the canonical BUC trajectory;
in particular, it does not use a spatial derivative of the solution.
-/

/-- The cap-weighted conjugated raw quotient of the co-moving perturbation. -/
def capWeightedCoMovingRawDQScalar
    {T : ℝ} (hT : 0 ≤ T) (eta R c h : ℝ)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (s x : ℝ) : ℝ :=
  capWeightSqrt eta R x *
    rawSpatialDifferenceQuotient eta h (fun y =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W.1 y) x



/-- Translation is jointly continuous in the shift and the BUC profile. -/
theorem wholeLineBUCTranslate_joint_continuous :
    Continuous (fun q : ℝ × WholeLineBUC =>
      wholeLineBUCTranslate q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, u⟩
  rw [Metric.continuousAt_iff]
  intro eps heps
  obtain ⟨da, hda, hshift⟩ :=
    (Metric.continuousAt_iff.mp
      (wholeLineBUCTranslate_continuous u).continuousAt)
      (eps / 2) (by linarith)
  refine ⟨min da (eps / 2), lt_min hda (by linarith), ?_⟩
  rintro ⟨b, v⟩ hbv
  have hbv' : max (dist b a) (dist v u) < min da (eps / 2) := by
    simpa only [Prod.dist_eq] using hbv
  have hb : dist b a < da :=
    lt_of_le_of_lt (le_max_left _ _) (hbv'.trans_le (min_le_left _ _))
  have hv : dist v u < eps / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (hbv'.trans_le (min_le_right _ _))
  calc
    dist (wholeLineBUCTranslate b v) (wholeLineBUCTranslate a u) ≤
        dist (wholeLineBUCTranslate b v) (wholeLineBUCTranslate b u) +
          dist (wholeLineBUCTranslate b u) (wholeLineBUCTranslate a u) :=
      dist_triangle _ _ _
    _ < eps / 2 + eps / 2 :=
      add_lt_add
        ((wholeLineBUCTranslate_dist_le_prime b v u).trans_lt hv)
        (hshift hb)
    _ = eps := by ring

/-- BUC-valued realization of the canonical cap-weighted raw quotient. -/
def capWeightedCoMovingRawDQBUCHistory
    {T : ℝ} (hT : 0 ≤ T) (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (s : ℝ) : WholeLineBUC :=
  capWeightSqrtMulBUC eta R heta
    (wholeLineBUCRawSpatialDifferenceQuotientCLM eta h
      (wholeLineBUCPointwiseSub
        (wholeLineBUCTranslate (c * s)
          (wholeLineBUCTrajectoryExtend hT Traj s)) W))

@[simp] theorem capWeightedCoMovingRawDQBUCHistory_apply
    {T s x : ℝ} (hT : 0 ≤ T) (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    (capWeightedCoMovingRawDQBUCHistory
      hT eta R c h heta Traj W s).1 x =
      capWeightedCoMovingRawDQScalar hT eta R c h Traj W s x := by
  simp only [capWeightedCoMovingRawDQBUCHistory,
    capWeightSqrtMulBUC_apply,
    wholeLineBUCRawSpatialDifferenceQuotientCLM_coe,
    capWeightedCoMovingRawDQScalar]
  congr 1

theorem capWeightedCoMovingRawDQBUCHistory_continuous
    {T : ℝ} (hT : 0 ≤ T) (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    Continuous
      (capWeightedCoMovingRawDQBUCHistory hT eta R c h heta Traj W) := by
  have hpair : Continuous (fun s : ℝ =>
      (c * s, wholeLineBUCTrajectoryExtend hT Traj s)) :=
    Continuous.prodMk (continuous_const.mul continuous_id)
      (wholeLineBUCTrajectoryExtend_continuous hT Traj)
  have htrans : Continuous (fun s : ℝ =>
      wholeLineBUCTranslate (c * s)
        (wholeLineBUCTrajectoryExtend hT Traj s)) :=
    wholeLineBUCTranslate_joint_continuous.comp hpair
  have hsub : Continuous (fun s : ℝ => wholeLineBUCPointwiseSub
      (wholeLineBUCTranslate (c * s)
        (wholeLineBUCTrajectoryExtend hT Traj s)) W) := by
    rw [← continuousOn_univ]
    exact wholeLineBUCPointwiseSub_continuousOn
      htrans.continuousOn continuous_const.continuousOn
  exact (capWeightSqrtMulBUC_lipschitz eta R heta).continuous.comp
    ((wholeLineBUCRawSpatialDifferenceQuotientCLM eta h).continuous.comp hsub)








end Chemotaxis.Paper1
