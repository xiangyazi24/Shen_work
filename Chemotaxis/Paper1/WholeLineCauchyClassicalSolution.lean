import Chemotaxis.Paper1.WholeLineCauchyTimeRegularity

open Chemotaxis.Paper1

open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval

noncomputable section

namespace Chemotaxis.Paper1

/-!
# The canonical whole-line Cauchy fixed point is classical

This file packages the positive-time space and time regularity of the
canonical BUC mild fixed point together with the frozen elliptic resolver.
The result is the semantic `IsClassicalSolution` interface used by the
continuation and traveling-wave arguments.
-/

/-- Norm continuity of a BUC trajectory gives the uniform initial trace
required by the Paper 1 Cauchy-solution interface. -/
theorem wholeLineBUCTrajectoryExtend_hasUniformInitialTrace
    {T : ℝ} (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (u₀ : WholeLineBUC)
    (hinit : U ⟨0, le_rfl, hT⟩ = u₀) :
    HasUniformInitialTrace
      (fun t x => (wholeLineBUCTrajectoryExtend hT U t).1 x) u₀.1 := by
  intro ε hε
  have hcont : ContinuousAt (wholeLineBUCTrajectoryExtend hT U) 0 :=
    (wholeLineBUCTrajectoryExtend_continuous hT U).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont ε hε with ⟨δ, hδ, hclose⟩
  refine ⟨δ, hδ, ?_⟩
  intro t x ht htδ
  have hdist : dist t 0 < δ := by
    simpa [Real.dist_eq, abs_of_nonneg ht] using htδ
  have hclose' := hclose hdist
  have hext0 : wholeLineBUCTrajectoryExtend hT U 0 = U ⟨0, le_rfl, hT⟩ :=
    wholeLineBUCTrajectoryExtend_eq hT U ⟨le_rfl, hT⟩
  rw [hext0, hinit] at hclose'
  exact (WholeLineBUC.pointwise_abs_sub_le_dist
    (wholeLineBUCTrajectoryExtend hT U t) u₀ x).trans_lt hclose'

/-- On every physical construction strip, the canonical population and its
frozen elliptic resolver form a classical solution of the original system. -/
theorem wholeLineCauchyBUCMildFixedPoint_isClassicalSolution
    (p : CMParams) {M T theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun t x =>
      (wholeLineBUCTrajectoryExtend hT.le U t).1 x
    let v : ℝ → ℝ → ℝ := fun t => frozenElliptic p (u t)
    IsClassicalSolution p T u v := by
  dsimp only
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun t x =>
    (wholeLineBUCTrajectoryExtend hT.le U t).1 x
  let v : ℝ → ℝ → ℝ := fun t => frozenElliptic p (u t)
  refine
    { hT := hT
      u_smooth := ?_
      v_smooth := ?_
      pde_u := ?_
      pde_v := ?_ }
  · intro t x ht htT
    let zt : Set.Icc (0 : ℝ) T := ⟨t, ht.le, htT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT.le U t = U zt :=
      wholeLineBUCTrajectoryExtend_eq hT.le U zt.2
    constructor
    · simpa [u, U] using
        (wholeLineCauchyBUCMildFixedPoint_physical_pde_hasDerivAt
          p hM hT.le u₀ hsmall ht htT htheta0 htheta1
            heta0 heta1 hrel hstrip x).differentiableAt
    · have hspace :=
        (wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
          p hM hT.le u₀ hsmall zt ht x).differentiableAt
      change DifferentiableAt ℝ
        (fun y : ℝ => (wholeLineBUCTrajectoryExtend hT.le U t).1 y) x
      rw [hext]
      exact hspace
  · intro t x ht htT
    let zt : Set.Icc (0 : ℝ) T := ⟨t, ht.le, htT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT.le U t = U zt :=
      wholeLineBUCTrajectoryExtend_eq hT.le U zt.2
    have huC : IsCUnifBdd (u t) := by
      simpa [u, hext] using WholeLineBUC.isCUnifBdd (U zt)
    have hu0 : ∀ y, 0 ≤ u t y := by
      intro y
      simpa [u, hext] using (hstrip zt y).1
    exact frozenElliptic_differentiable p huC hu0 x
  · intro t x ht htT
    let zt : Set.Icc (0 : ℝ) T := ⟨t, ht.le, htT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT.le U t = U zt :=
      wholeLineBUCTrajectoryExtend_eq hT.le U zt.2
    have hpde :=
      (wholeLineCauchyBUCMildFixedPoint_physical_pde_hasDerivAt
        p hM hT.le u₀ hsmall ht htT htheta0 htheta1
          heta0 heta1 hrel hstrip x).deriv
    have hsimpa := hpde
    simp only [wholeLineLogisticSource, reactionFun, hext, iteratedDeriv_succ, iteratedDeriv_zero,
               U, zt] at hsimpa ⊢; exact hsimpa
  · intro t x ht htT
    let zt : Set.Icc (0 : ℝ) T := ⟨t, ht.le, htT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT.le U t = U zt :=
      wholeLineBUCTrajectoryExtend_eq hT.le U zt.2
    have huC : IsCUnifBdd (u t) := by
      simpa [u, hext] using WholeLineBUC.isCUnifBdd (U zt)
    have hu0 : ∀ y, 0 ≤ u t y := by
      intro y
      simpa [u, hext] using (hstrip zt y).1
    exact frozenElliptic_ode p huC hu0 x


section WholeLineCauchyClassicalSolutionAxiomAudit


end WholeLineCauchyClassicalSolutionAxiomAudit

end Chemotaxis.Paper1
