/- Strong-space all-time stability obtained by sending positive restart times
to the strong initial trace. -/
import Chemotaxis.Paper3.IntervalDomainStrongBootstrap
import Chemotaxis.Paper3.IntervalDomainSignalRegularityConstruction
import Chemotaxis.Paper2.IntervalChiNegPointwiseResolverBounds

namespace Chemotaxis.Paper3

open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator

noncomputable section

/-- The uniform elliptic value/gradient estimates specialized to a realized
`X_2^sigma` slice. -/
theorem paper3SignalComponents_strong_bounds_of_X2Sigma_ball
    {p : CM2Params} {T t sigma uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t))
    (hsmall : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar) :
    let C := paper3UniformSignalStrongConstant p uStar heq.u_pos
    let M := intervalDomainX2SigmaC1Envelope sigma *
      intervalDomainX2SigmaDistance sigma uStar (u t)
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3LinearSignalValue p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalGradient p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalLaplacian p uStar (u t) x| ≤ C * M ∧
      |paper3QuadraticSignalValue p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalLaplacian p uStar (u t) x| ≤ C * M ^ 2 := by
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  let M := intervalDomainX2SigmaC1Envelope sigma * d
  have henv := Hreal.local_envelope_bounds hsmall
  have hM0 : 0 ≤ M := by simpa [M, d] using henv.1
  have hvalue : ∀ x : intervalDomainPoint, |u t x - uStar| ≤ M := by
    simpa [M, d] using henv.2.2.1
  have hdistPos : d ≤ intervalDomainX2SigmaPositivityRadius sigma uStar :=
    hsmall.trans (min_le_left _ _)
  have hnearAbs : ∀ x : intervalDomainPoint, |u t x - uStar| ≤ uStar / 2 := by
    intro x
    let Cinf := intervalDomainX2SigmaValueTrace sigma
    have hCinf : 0 ≤ Cinf := intervalDomainX2SigmaValueTrace_nonneg sigma
    have hden : 0 < 1 + Cinf := by linarith
    calc
      |u t x - uStar| ≤ Cinf * d := Hreal.value_bound x
      _ ≤ Cinf * intervalDomainX2SigmaPositivityRadius sigma uStar :=
        mul_le_mul_of_nonneg_left hdistPos hCinf
      _ = (uStar / 2) * (Cinf / (1 + Cinf)) := by
        dsimp [Cinf, intervalDomainX2SigmaPositivityRadius]
        field_simp [hden.ne']
      _ ≤ uStar / 2 := by
        have hfrac : Cinf / (1 + Cinf) ≤ 1 := by
          rw [div_le_one hden]
          linarith
        simpa using mul_le_mul_of_nonneg_left hfrac (by linarith [heq.u_pos])
  have hu_near : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ∈ Set.Icc (uStar / 2) (3 * uStar / 2) := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, hx⟩
    have ha := hnearAbs xp
    have hlift : intervalDomainLift (u t) x = u t xp := by
      simp [intervalDomainLift, xp, hx]
    rw [hlift]
    exact ⟨by linarith [neg_le_of_abs_le ha], by linarith [le_of_abs_le ha]⟩
  have hphi_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalPerturbationProfile uStar (u t) x| ≤ M := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, hx⟩
    simpa [paper3IntervalPerturbationProfile, intervalDomainLift, xp, hx]
      using hvalue xp
  have hphiCont : ContinuousOn
      (paper3IntervalPerturbationProfile uStar (u t))
      (Set.Icc (0 : ℝ) 1) := by
    have huCont : ContinuousOn (intervalDomainLift (u t))
        (Set.Icc (0 : ℝ) 1) :=
      ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
    exact huCont.sub continuousOn_const
  have hphi : MemLp (paper3IntervalPerturbationProfile uStar (u t)) 2
      (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hphiCont
  have hphi_l2 : intervalL2Size
      (paper3IntervalPerturbationProfile uStar (u t)) ≤ M :=
    intervalL2Size_le_of_pointwise_abs_bound hM0 hphi
      (fun x hx => hphi_sup x (Set.Ioo_subset_Icc_self hx))
  rcases paper3SignalSourceRegularity_of_classical_slice hsol ht heq with
    ⟨⟨Hlin, Hquad⟩⟩
  simpa [M, d] using
    paper3SignalComponents_strong_bounds_uniform
      p heq.u_pos hM0 (u t) hu_near hphi
        Hlin.profile_aestronglyMeasurable
        Hquad.profile_aestronglyMeasurable hphi_sup hphi_l2

/-- Subtracting a spatial constant does not change the concrete derivative
part of the interval `C¹` gauge, including at the two zero-extension
endpoints. -/
theorem intervalDomain_gradNorm_sub_const_eq
    (f : intervalDomainPoint → ℝ) (c : ℝ) (x : intervalDomainPoint) :
    intervalDomain.gradNorm (fun y => f y - c) x =
      |deriv (intervalDomainLift f) x.1| := by
  change |deriv (intervalDomainLift (fun y => f y - c)) x.1| = _
  by_cases hx0 : x.1 = 0
  · rw [hx0, intervalDomainLift_deriv_at_zero_eq_zero,
      intervalDomainLift_deriv_at_zero_eq_zero]
  by_cases hx1 : x.1 = 1
  · rw [hx1, intervalDomainLift_deriv_at_one_eq_zero,
      intervalDomainLift_deriv_at_one_eq_zero]
  have hx : x.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne x.2.1 (Ne.symm hx0),
      lt_of_le_of_ne x.2.2 hx1⟩
  have hevent : Filter.EventuallyEq (nhds x.1)
      (intervalDomainLift (fun y => f y - c))
      (fun z => intervalDomainLift f z - c) := by
    refine Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx) ?_
    intro z hz
    simp [intervalDomainLift, Set.Ioo_subset_Icc_self hz]
  rw [hevent.deriv_eq, deriv_sub_const]

theorem intervalDomainSupNorm_le_of_pointwise_abs
    {f : intervalDomainPoint → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : intervalDomain.supNorm f ≤ M := by
  have hM0 : 0 ≤ M := by
    let x₀ : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
    exact (abs_nonneg (f x₀)).trans (hM x₀)
  change intervalDomainSupNorm f ≤ M
  unfold intervalDomainSupNorm
  exact Real.sSup_le (by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact hM x) hM0

open Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds
  (solution_v_eq_resolver_pointwise_Icc) in
/-- On the local strong ball, the elliptically resolved signal is controlled
in the same concrete `C¹` gauge by the strong `u` distance. -/
theorem intervalDomainSignal_c1Distance_le_X2Sigma
    {p : CM2Params} {T t sigma uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t))
    (hsmall : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar) :
    intervalDomainSectorialC1Distance (v t) (fun _ => vStar) ≤
      4 * paper3UniformSignalStrongConstant p uStar heq.u_pos *
        intervalDomainX2SigmaC1Envelope sigma *
          intervalDomainX2SigmaDistance sigma uStar (u t) := by
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  let E := intervalDomainX2SigmaC1Envelope sigma
  let M := E * d
  let C := paper3UniformSignalStrongConstant p uStar heq.u_pos
  have henv := Hreal.local_envelope_bounds hsmall
  have hM0 : 0 ≤ M := by simpa [M, E, d] using henv.1
  have hM1 : M ≤ 1 := by simpa [M, E, d] using henv.2.1
  have hC : 0 < C := by
    simpa [C] using paper3UniformSignalStrongConstant_pos p uStar heq.u_pos
  have hsignal := paper3SignalComponents_strong_bounds_of_X2Sigma_ball
    hsol ht heq Hreal hsmall
  let Hsplit := intervalSolutionSignalSplitData_of_classical_slice
    (p := p) (uStar := uStar) hsol ht
  have hvalue : ∀ x : intervalDomainPoint,
      |v t x - vStar| ≤ 2 * C * M := by
    intro x
    have hphys :=
      solution_v_eq_resolver_pointwise_Icc
        hsol ht x.2
    have hlift : intervalDomainLift (v t) x.1 = v t x :=
      intervalDomainLift_coe_apply (v t) x
    rw [hlift] at hphys
    have hphys' : intervalNeumannResolverR p (u t) x = v t x := by
      simpa using hphys
    have hsplit := paper3IntervalResolver_value_sub_eq_signalComponents
      p uStar (u t) Hsplit.linear_integrable Hsplit.remainder_integrable
      Hsplit.source_sq_summable Hsplit.equilibrium_source_sq_summable
      Hsplit.linear_source_sq_summable Hsplit.remainder_source_sq_summable x
    have hconst := intervalNeumannResolverR_const_eq_vStar p heq x
    have heqValue : v t x - vStar =
        paper3LinearSignalValue p uStar (u t) x.1 +
          paper3QuadraticSignalValue p uStar (u t) x.1 := by
      linarith [hphys']
    rw [heqValue]
    calc
      |paper3LinearSignalValue p uStar (u t) x.1 +
          paper3QuadraticSignalValue p uStar (u t) x.1| ≤
        |paper3LinearSignalValue p uStar (u t) x.1| +
          |paper3QuadraticSignalValue p uStar (u t) x.1| := abs_add_le _ _
      _ ≤ C * M + C * M ^ 2 :=
        add_le_add (hsignal x.1 x.2).1
          (hsignal x.1 x.2).2.2.2.1
      _ ≤ 2 * C * M := by
        nlinarith [mul_nonneg hC.le hM0]
  have hgrad : ∀ x : intervalDomainPoint,
      intervalDomain.gradNorm (fun y => v t y - vStar) x ≤ 2 * C * M := by
    intro x
    rw [intervalDomain_gradNorm_sub_const_eq]
    have hphys := solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht x.2
    rw [resolverGradReal_eq p (u t) x] at hphys
    have hsplit := paper3IntervalResolver_gradient_sub_eq_signalComponents
      p uStar (u t) Hsplit.linear_integrable Hsplit.remainder_integrable
      Hsplit.source_sq_summable Hsplit.equilibrium_source_sq_summable
      Hsplit.linear_source_sq_summable Hsplit.remainder_source_sq_summable x
    have hconst := intervalNeumannResolverRGrad_const p uStar x
    have heqGrad : deriv (intervalDomainLift (v t)) x.1 =
        paper3LinearSignalGradient p uStar (u t) x.1 +
          paper3QuadraticSignalGradient p uStar (u t) x.1 := by
      linarith
    rw [heqGrad]
    calc
      |paper3LinearSignalGradient p uStar (u t) x.1 +
          paper3QuadraticSignalGradient p uStar (u t) x.1| ≤
        |paper3LinearSignalGradient p uStar (u t) x.1| +
          |paper3QuadraticSignalGradient p uStar (u t) x.1| := abs_add_le _ _
      _ ≤ C * M + C * M ^ 2 :=
        add_le_add (hsignal x.1 x.2).2.1
          (hsignal x.1 x.2).2.2.2.2.1
      _ ≤ 2 * C * M := by
        nlinarith [mul_nonneg hC.le hM0]
  have hvalueSup : intervalDomain.supNorm (fun x => v t x - vStar) ≤
      2 * C * M := intervalDomainSupNorm_le_of_pointwise_abs hvalue
  have hgradSup : intervalDomain.supNorm
      (fun x => intervalDomain.gradNorm (fun y => v t y - vStar) x) ≤
      2 * C * M := by
    apply intervalDomainSupNorm_le_of_pointwise_abs
    intro x
    have hx0 : 0 ≤ intervalDomain.gradNorm (fun y => v t y - vStar) x := by
      change 0 ≤ |deriv (intervalDomainLift (fun y => v t y - vStar)) x.1|
      exact abs_nonneg _
    simpa [abs_of_nonneg hx0] using hgrad x
  unfold intervalDomainSectorialC1Distance
  calc
    intervalDomain.supNorm (fun x => v t x - vStar) +
        intervalDomain.supNorm
          (fun x => intervalDomain.gradNorm (fun y => v t y - vStar) x) ≤
      2 * C * M + 2 * C * M := add_le_add hvalueSup hgradSup
    _ = 4 * C * E * d := by simp [M]; ring

end

end Chemotaxis.Paper3
