import Chemotaxis.Paper1.WholeLineWeightedRegularityGeneratorRestartNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityRestart
import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingL2Trajectory
import Chemotaxis.Paper1.WholeLineWeightedRegularityCoMovingMatchedSource
import Chemotaxis.Paper1.WholeLineWeightedRegularitySemigroupHistoryNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityForcingContinuityNatural
import Chemotaxis.Paper1.WholeLineWeightedRegularityBoundedDriftRestart
import Chemotaxis.Paper1.WholeLineWeightedRegularityRawDQProfile
import Chemotaxis.Paper1.WholeLineWeightedRegularityBoundedStateHistory
import Chemotaxis.Paper1.WholeLineWeightedRegularityCandidateContinuity

open Chemotaxis.Paper1

open Filter MeasureTheory Set Topology
open scoped Interval

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Natural positive-window generator restart

This file removes the artificial ambient forcing window, its numerical
forcing bound, every terminal heat-history measurability premise, and the
damped `Z + F` Bochner-integrability premise from the actual-state damping
removal theorem.  Continuity of the genuine exact-weight forcing supplies
all forcing histories.  Continuity of the actual state on the restart
window supplies the remaining damped history after clamping that state to
the window.

No spatial derivative of the state or forcing is used here.
-/

/-- Exponential conjugation of the undamped moving heat flow.  Unlike the
modified-semigroup identity, no residual `exp (-t)` factor remains. -/
theorem exp_mul_wholeLineDriftHeatOp_eq_weightedMovingHeatEta
    {eta c t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    Real.exp (eta * x) * wholeLineDriftHeatOp c t f x =
      weightedMovingHeatEta eta c t
        (fun y => Real.exp (eta * y) * f y) x := by
  have hbase := exp_mul_movingFrameHeatOp_eq_weightedMovingHeatEta
    ht f x (eta := eta) (c := c)
  unfold wholeLineDriftHeatOp wholeLineCauchyMovingHeatOp
  unfold movingFrameHeatOp at hbase
  rw [show Real.exp (eta * x) *
      (Real.exp t * wholeLineCauchyHeatOp t f (x + c * t)) =
      Real.exp t *
        (Real.exp (eta * x) *
          wholeLineCauchyHeatOp t f (x + c * t)) by ring,
    hbase]
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- Canonical co-moving perturbation restart with the physical generator as
a value source.  The proof applies the bounded-joint drift theorem directly
to `u(t,x+ct)-U(x)`.  Thus no integration by parts in the nonlinear flux and
no weighted spatial derivative of the solution is used. -/
theorem wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart
    (p : CMParams) {M T a b theta zeta c D E : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw))) (x : ℝ) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let Ext := wholeLineBUCTrajectoryExtend hT Traj
    (Ext b).1 (x + c * b) - Uw x =
      wholeLineDriftHeatOp c (b - a)
        (fun y => (Ext a).1 (y + c * a) - Uw y) x +
      ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
        (canonicalGeneratorForcingRaw p c hM hT
          Traj Uw Vw s) x := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let Ext : ℝ → WholeLineBUC := wholeLineBUCTrajectoryExtend hT Traj
  let Ec : ℝ → WholeLineBUC := fun r =>
    wholeLineBUCTranslate (c * r) (Ext r)
  have hMChi : 0 ≤ MChi p :=
    (hbound.pos 0).le.trans (hbound.le_MChi 0)
  have hUwBound : ∀ y, |Uw y| ≤ MChi p := by
    intro y
    rw [abs_of_pos (hbound.pos y)]
    exact hbound.le_MChi y
  let UwBUC : WholeLineBUC := wholeLineBUCOfUniformBound Uw
    (travelingWave_U_uniformContinuous hTW hreg.U_cont) (MChi p) hUwBound
  let W : ℝ → WholeLineBUC := fun r =>
    wholeLineBUCPointwiseSub (Ec r) UwBUC
  let e : ℝ → ℝ → ℝ := fun r y => (Ext r).1 y
  let Wt : ℝ → ℝ → ℝ := fun r y =>
    coMovingMaterialTime c e r y
  let Wx : ℝ → ℝ → ℝ := fun r y =>
    deriv (e r) (y + c * r) - deriv Uw y
  let Wxx : ℝ → ℝ → ℝ := fun r y =>
    deriv (deriv (e r)) (y + c * r) - deriv (deriv Uw) y
  let Flux : ℝ → WholeLineBUC :=
    wholeLineCauchyFluxSourceTrajectory p hM hT Traj
  let React : ℝ → WholeLineBUC :=
    wholeLineCauchyReactionSourceTrajectory p hM hT Traj
  have hstripHalf : ∀ s ∈ Set.Icc (a / 2) b, ∀ y,
      (Ext s).1 y ∈ Set.Icc (0 : ℝ) M := by
    intro s hs y
    have hs0 : 0 ≤ s := (half_pos ha).le.trans hs.1
    have hsT : s ≤ T := hs.2.trans hbT.le
    let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
    rw [show Ext s = Traj zs by
      exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
    exact hstrip zs y
  have hstripWindow : ∀ s ∈ Set.Icc a b, ∀ y,
      (Ext s).1 y ∈ Set.Icc (0 : ℝ) M := by
    intro s hs y
    exact hstripHalf s
      ⟨(div_le_self ha.le (by norm_num)).trans hs.1, hs.2⟩ y
  rcases wholeLineCauchyBUCMildFixedPoint_spatial_deriv_bounded_positive_window
      p hM hT ha hab.le hbT.le u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripWindow) with
    ⟨Bx, hBx, hxBound⟩
  rcases wholeLineCauchyBUCMildFixedPoint_spatial_second_bounded_positive_window
      p hM hT ha hab.le hbT.le u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripHalf) with
    ⟨Bxx, hBxx, hxxBound⟩
  rcases wholeLineCauchyBUCMildFixedPoint_time_deriv_bounded_positive_window
      p hM hT ha hab.le hbT u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel hstrip with
    ⟨Bt, hBt, htBound⟩
  rcases wholeLineCauchyFluxSourceTrajectory_deriv_holder_positive_window
      p hM hT ha hab.le hbT.le u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripWindow) with
    ⟨rho, HF, hrho, _hrho1, hHF, hfluxHolder⟩
  have hExtcont : Continuous Ext := by
    simpa [Ext] using wholeLineBUCTrajectoryExtend_continuous hT Traj
  have hEccont : Continuous Ec := by
    exact wholeLineBUCTranslate_joint_continuous.comp
      ((continuous_const.mul continuous_id).prodMk hExtcont)
  have hWcont : Continuous W := by
    rw [← continuousOn_univ]
    exact wholeLineBUCPointwiseSub_continuousOn
      hEccont.continuousOn continuous_const.continuousOn
  have hWleft : Tendsto W (nhdsWithin a (Set.Ioi a)) (nhds (W a)) :=
    hWcont.continuousAt.mono_left nhdsWithin_le_nhds
  have hWright : Tendsto W (nhdsWithin b (Set.Iio b)) (nhds (W b)) :=
    hWcont.continuousAt.mono_left nhdsWithin_le_nhds
  have hvalue : ∀ r ∈ Set.Ioo a b, ∀ y,
      |(W r).1 y| ≤ M + MChi p := by
    intro r hr y
    have hdyn := hstripWindow r ⟨hr.1.le, hr.2.le⟩ (y + c * r)
    change |(Ext r).1 (y + c * r) - Uw y| ≤ M + MChi p
    exact (abs_sub _ _).trans
      (add_le_add (by simpa [abs_of_nonneg hdyn.1] using hdyn.2) (hUwBound y))
  have htbound : ∀ r ∈ Set.Ioo a b, ∀ y,
      |Wt r y| ≤ Bt + |c| * Bx := by
    intro r hr y
    have ht := htBound r ⟨hr.1.le, hr.2.le⟩ (y + c * r)
    have hx := hxBound r ⟨hr.1.le, hr.2.le⟩ (y + c * r)
    unfold Wt coMovingMaterialTime coMovingPath
    rw [deriv_comp_add_const]
    calc
      |deriv (fun s => e s (y + c * r)) r +
          c * deriv (e r) (y + c * r)| ≤
          |deriv (fun s => e s (y + c * r)) r| +
            |c| * |deriv (e r) (y + c * r)| := by
              simpa only [abs_mul] using
                abs_add_le
                  (deriv (fun s => e s (y + c * r)) r)
                  (c * deriv (e r) (y + c * r))
      _ ≤ Bt + |c| * Bx := by
        exact add_le_add (by simpa [e, Ext, Traj] using ht)
          (mul_le_mul_of_nonneg_left
            (by simpa [e, Ext, Traj] using hx) (abs_nonneg c))
  have hxbound : ∀ r ∈ Set.Ioo a b, ∀ y,
      |Wx r y| ≤ Bx + D := by
    intro r hr y
    exact (abs_sub _ _).trans (add_le_add
      (by simpa [Wx, e, Ext, Traj] using
        hxBound r ⟨hr.1.le, hr.2.le⟩ (y + c * r)) (hUd y))
  have hxxbound : ∀ r ∈ Set.Ioo a b, ∀ y,
      |Wxx r y| ≤ Bxx + E := by
    intro r hr y
    exact (abs_sub _ _).trans (add_le_add
      (by simpa [Wxx, e, Ext, Traj] using
        hxxBound r ⟨hr.1.le, hr.2.le⟩ (y + c * r)) (hUdd y))
  have hspace1 : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasDerivAt (W r).1 (Wx r y) y := by
    intro r hr y
    let zr : Set.Icc (0 : ℝ) T :=
      ⟨r, (ha.trans hr.1).le, (hr.2.trans hbT).le⟩
    have hext : Ext r = Traj zr :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zr.2
    have hs := wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
      p hM hT u₀ hsmall zr (ha.trans hr.1) (y + c * r)
    have hs' : HasDerivAt (e r)
        (deriv (e r) (y + c * r)) (y + c * r) := by
      simpa [e, Ext, Traj, hext] using
        hs.differentiableAt.hasDerivAt
    have hshift : HasDerivAt (fun z : ℝ => e r (z + c * r))
        (deriv (e r) (y + c * r)) y := by
      simpa [Function.comp_def] using
        hs'.comp y ((hasDerivAt_id y).add_const (c * r))
    have hwave := (hreg.U_diff y).hasDerivAt
    change HasDerivAt (fun z => e r (z + c * r) - Uw z)
      (deriv (e r) (y + c * r) - deriv Uw y) y
    exact hshift.sub hwave
  have hspace2 : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasDerivAt (Wx r) (Wxx r y) y := by
    intro r hr y
    let zr : Set.Icc (0 : ℝ) T :=
      ⟨r, (ha.trans hr.1).le, (hr.2.trans hbT).le⟩
    have hext : Ext r = Traj zr :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zr.2
    have hstripR : ∀ s ∈ Set.Icc (r / 2) r, ∀ q,
        (Ext s).1 q ∈ Set.Icc (0 : ℝ) M := by
      intro s hs q
      have hs0 : 0 ≤ s := (half_pos (ha.trans hr.1)).le.trans hs.1
      have hsT : s ≤ T := hs.2.trans (hr.2.trans hbT).le
      let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
      rw [show Ext s = Traj zs by
        exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
      exact hstrip zs q
    have hs :=
      wholeLineCauchyBUCMildFixedPoint_spatial_second_hasDerivAt_positive
        p hM hT u₀ hsmall zr (ha.trans hr.1) htheta0 htheta1
          hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripR)
          (y + c * r)
    have hs' : HasDerivAt (deriv (e r))
        (deriv (deriv (e r)) (y + c * r)) (y + c * r) := by
      simpa [e, Ext, Traj, hext] using
        hs.differentiableAt.hasDerivAt
    have hshift : HasDerivAt
        (fun z : ℝ => deriv (e r) (z + c * r))
        (deriv (deriv (e r)) (y + c * r)) y := by
      simpa [Function.comp_def] using
        hs'.comp y ((hasDerivAt_id y).add_const (c * r))
    have hwave := (hreg.deriv_U_diff y).hasDerivAt
    change HasDerivAt
      (fun z => deriv (e r) (z + c * r) - deriv Uw z)
      (deriv (deriv (e r)) (y + c * r) - deriv (deriv Uw) y) y
    exact hshift.sub hwave
  have hxcont : ∀ r ∈ Set.Ioo a b, Continuous (Wx r) := by
    intro r hr
    rw [continuous_iff_continuousAt]
    intro y
    exact (hspace2 r hr y).continuousAt
  have hxxcont : ∀ r ∈ Set.Ioo a b, Continuous (Wxx r) := by
    intro r hr
    let zr : Set.Icc (0 : ℝ) T :=
      ⟨r, (ha.trans hr.1).le, (hr.2.trans hbT).le⟩
    have hext : Ext r = Traj zr :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zr.2
    have hstripR : ∀ s ∈ Set.Icc (r / 2) r, ∀ q,
        (Ext s).1 q ∈ Set.Icc (0 : ℝ) M := by
      intro s hs q
      have hs0 : 0 ≤ s := (half_pos (ha.trans hr.1)).le.trans hs.1
      have hsT : s ≤ T := hs.2.trans (hr.2.trans hbT).le
      let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
      rw [show Ext s = Traj zs by
        exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
      exact hstrip zs q
    have hc := wholeLineCauchyBUCMildFixedPoint_spatial_second_continuous_positive
      p hM hT u₀ hsmall zr (ha.trans hr.1) htheta0 htheta1
        hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripR)
    have hcanonXX : Continuous (deriv (deriv (e r))) := by
      simpa [e, Ext, hext] using hc
    exact (hcanonXX.comp
      (continuous_id.add continuous_const)).sub hUddcont
  have htcont : ∀ r ∈ Set.Ioo a b, Continuous (Wt r) := by
    intro r hr
    have hfluxCont : Continuous (fun y => deriv (Flux r).1 y) :=
      wholeLineContinuous_of_holder hrho hHF
        (fun y q => hfluxHolder r ⟨hr.1.le, hr.2.le⟩ y q)
    have hcanonXX : Continuous (deriv (deriv (e r))) := by
      let zr : Set.Icc (0 : ℝ) T :=
        ⟨r, (ha.trans hr.1).le, (hr.2.trans hbT).le⟩
      have hext : Ext r = Traj zr :=
        wholeLineBUCTrajectoryExtend_eq hT Traj zr.2
      have hstripR : ∀ s ∈ Set.Icc (r / 2) r, ∀ q,
          (Ext s).1 q ∈ Set.Icc (0 : ℝ) M := by
        intro s hs q
        have hs0 : 0 ≤ s := (half_pos (ha.trans hr.1)).le.trans hs.1
        have hsT : s ≤ T := hs.2.trans (hr.2.trans hbT).le
        let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
        rw [show Ext s = Traj zs by
          exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
        exact hstrip zs q
      have hc := wholeLineCauchyBUCMildFixedPoint_spatial_second_continuous_positive
        p hM hT u₀ hsmall zr (ha.trans hr.1) htheta0 htheta1
          hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripR)
      simpa [e, Ext, hext] using hc
    have hformula : Wt r = fun y =>
        deriv (deriv (e r)) (y + c * r) - e r (y + c * r) +
          (-p.χ) * deriv (Flux r).1 (y + c * r) +
          (React r).1 (y + c * r) +
          c * deriv (e r) (y + c * r) := by
      funext y
      have htderiv :=
        wholeLineCauchyBUCMildFixedPoint_time_hasDerivAt_positive
          p hM hT u₀ hsmall (ha.trans hr.1) (hr.2.trans hbT)
            htheta0 htheta1 hzeta0 hzeta1 hrel hstrip (y + c * r)
      have heq := htderiv.deriv
      unfold Wt coMovingMaterialTime coMovingPath
      rw [deriv_comp_add_const]
      have heq' : deriv (fun s => e s (y + c * r)) r =
          deriv (deriv (e r)) (y + c * r) - e r (y + c * r) +
            (-p.χ) * deriv (Flux r).1 (y + c * r) +
            (React r).1 (y + c * r) := by
        simpa [e, Ext, Traj, Flux, React] using heq
      rw [heq']
    rw [hformula]
    have hcanonXShift : Continuous
        (fun y => deriv (e r) (y + c * r)) := by
      have hsum := (hxcont r hr).add hreg.deriv_U_cont
      have heq : (fun y => deriv (e r) (y + c * r)) =
          Wx r + deriv Uw := by
        funext y
        simp only [Pi.add_apply, Wx, sub_add_cancel]
      rw [heq]
      exact hsum
    have hshift : Continuous (fun y : ℝ => y + c * r) :=
      continuous_id.add continuous_const
    exact ((((hcanonXX.comp hshift).sub
      ((Ext r).1.continuous.comp hshift)).add
      (continuous_const.mul (hfluxCont.comp hshift))).add
      ((React r).1.continuous.comp hshift)).add
      (continuous_const.mul hcanonXShift)
  have hjoint : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasFDerivAt
        (fun q : ℝ × ℝ => (W q.1).1 q.2)
        (Wt r y • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Wx r y • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (r, y) := by
    intro r hr y
    let zr : Set.Icc (0 : ℝ) T :=
      ⟨r, (ha.trans hr.1).le, (hr.2.trans hbT).le⟩
    have hcjoint := wholeLineCauchyBUCMildFixedPoint_joint_hasFDerivAt_positive
      p hM hT u₀ hsmall zr (ha.trans hr.1) (hr.2.trans hbT)
        htheta0 htheta1 hzeta0 hzeta1 hrel hstrip (y + c * r)
    have htimeCore := coMovingPath_hasDerivAt_of_joint
      (c := c) (t := r) (x := y) (u := e) (by
        simpa [e, Ext, Traj] using hcjoint)
    have htime : HasDerivAt (fun s => (W s).1 y) (Wt r y) r := by
      have hsub := htimeCore.sub_const (Uw y)
      simpa [W, Ec, UwBUC, e, Wt, coMovingPath,
        wholeLineBUCOfUniformBound_apply] using hsub
    have hspace : ∀ᶠ s in nhds r, ∀ z,
        HasDerivAt (W s).1 (Wx s z) z := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hspace1 s hs
    have hcanonDx :=
      wholeLineCauchyBUCMildFixedPoint_spatial_deriv_jointContinuousAt_positive
        p hM hT u₀ hsmall zr (ha.trans hr.1) (hr.2.trans hbT)
          htheta0 htheta1 hzeta0 hzeta1 hrel (y + c * r)
    have hphi : ContinuousAt (fun q : ℝ × ℝ =>
        (q.1, q.2 + c * q.1)) (r, y) := by fun_prop
    have hfx : ContinuousAt (fun q : ℝ × ℝ => Wx q.1 q.2)
        (r, y) := by
      have hcanonShift := hcanonDx.comp
        (f := fun q : ℝ × ℝ => (q.1, q.2 + c * q.1)) hphi
      have hwaveShift : ContinuousAt
          (fun q : ℝ × ℝ => deriv Uw q.2) (r, y) :=
        (hreg.deriv_U_cont.comp continuous_snd).continuousAt
      exact hcanonShift.sub hwaveShift
    exact hasFDerivAt_prod_of_time_slice_of_spatial_continuousAt
      htime hspace hfx
  have hrestart := wholeLineDrift_restart_identity_of_bounded_joint_auto
    (a := a) (b := b) (d := c) (x := x)
    (W := W) (Wt := Wt) (Wx := Wx) (Wxx := Wxx)
    hab hWleft hWright (add_nonneg hM hMChi) (add_nonneg hBt
      (mul_nonneg (abs_nonneg c) hBx)) (add_nonneg hBx hD)
      (add_nonneg hBxx hE)
      hvalue htbound hxbound hxxbound htcont hxcont hxxcont
      hspace1 hspace2 hjoint
  have hsource : ∀ s ∈ Set.Ioo a b, ∀ y,
      Wt s y - Wxx s y - c * Wx s y =
        canonicalGeneratorForcingRaw p c hM hT
          Traj Uw Vw s y := by
    intro s hs y
    have htderiv := wholeLineCauchyBUCMildFixedPoint_time_hasDerivAt_positive
      p hM hT u₀ hsmall (ha.trans hs.1) (hs.2.trans hbT)
        htheta0 htheta1 hzeta0 hzeta1 hrel hstrip (y + c * s)
    have htimeEq : deriv (fun r => e r (y + c * s)) s =
        deriv (deriv (e s)) (y + c * s) - e s (y + c * s) +
          (-p.χ) * deriv (Flux s).1 (y + c * s) +
          (React s).1 (y + c * s) := by
      simpa [e, Ext, Traj, Flux, React] using htderiv.deriv
    have hreactEq : (React s).1 (y + c * s) =
        e s (y + c * s) + reactionFun p.α (e s (y + c * s)) := by
      have hraw := congrFun
        (wholeLineCauchyCoMovingReactionSource_eq_genuineReaction_of_strip
          p c hM hT Traj hstrip s) y
      simpa [React, e, Ext, wholeLineCauchyCoMovingReactionSource,
        wholeLineCauchyShiftedReaction, wholeLineLogisticSource] using hraw
    have hwave := wholeLineTravelingWave_movingGenerator_balance
      p hTW (x := y)
    have hwaveEq : deriv (deriv Uw) y + c * deriv Uw y =
        p.χ * deriv (fun z => Uw z ^ p.m * deriv Vw z) y -
          reactionFun p.α (Uw y) := by
      unfold wholeLineTravelingWaveShiftedSource wholeLineTravelingWaveFlux
        wholeLineCauchyShiftedReaction wholeLineLogisticSource at hwave
      linarith
    unfold Wt coMovingMaterialTime coMovingPath Wxx Wx
    rw [deriv_comp_add_const, htimeEq, hreactEq]
    unfold canonicalGeneratorForcingRaw
    linarith [hwaveEq]
  have hintegral :
      (∫ s in a..b, wholeLineDriftHeatOp c (b - s)
          (fun y => Wt s y - Wxx s y - c * Wx s y) x) =
        ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
          (canonicalGeneratorForcingRaw p c hM hT
            Traj Uw Vw s) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume b]
      with s hsa hsb hsI
    rw [Set.uIoc_of_le hab.le] at hsI
    have hs : s ∈ Set.Ioo a b :=
      ⟨hsI.1, lt_of_le_of_ne hsI.2 hsb⟩
    rw [show (fun y => Wt s y - Wxx s y - c * Wx s y) =
        canonicalGeneratorForcingRaw p c hM hT Traj Uw Vw s by
      funext y
      exact hsource s hs y]
  rw [hintegral] at hrestart
  exact hrestart

/-- Exponential conjugation of the canonical co-moving drift restart gives
the exact-weight full-generator restart.  The source is the physical
chemotaxis/reaction forcing itself; no damping term and no differentiated
weighted flux are introduced. -/
theorem wholeLineCauchyBUCMildFixedPoint_weighted_generator_restart
    (p : CMParams) {M T a b theta zeta eta c D E : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw))) (x : ℝ) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s y =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 y
    let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
    weightedPopulation eta (coMovingPath c u) Uw b x =
      weightedMovingHeatEta eta c (b - a)
          (weightedPopulation eta (coMovingPath c u) Uw a) x +
        ∫ s in a..b, weightedMovingHeatEta eta c (b - s)
          (weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) Uw Vw s) x := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let Ext : ℝ → WholeLineBUC := wholeLineBUCTrajectoryExtend hT Traj
  let u : ℝ → ℝ → ℝ := fun s y => (Ext s).1 y
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  have hraw :=
    wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1 hzeta0 hzeta1 hrel
        hstrip hTW hbound hreg hD hE hUd hUdd hUddcont x
  have hhom := exp_mul_wholeLineDriftHeatOp_eq_weightedMovingHeatEta
    (eta := eta) (c := c) (t := b - a) (sub_pos.mpr hab)
      (fun y => (Ext a).1 (y + c * a) - Uw y) x
  change Real.exp (eta * x) * ((Ext b).1 (x + c * b) - Uw x) = _
  rw [show (Ext b).1 (x + c * b) - Uw x =
      wholeLineDriftHeatOp c (b - a)
          (fun y => (Ext a).1 (y + c * a) - Uw y) x +
        ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
          (canonicalGeneratorForcingRaw p c hM hT
            Traj Uw Vw s) x by
      simpa [Traj, Ext] using hraw,
    mul_add, hhom]
  change weightedMovingHeatEta eta c (b - a)
      (weightedPopulation eta (coMovingPath c u) Uw a) x +
      Real.exp (eta * x) *
        ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
          (canonicalGeneratorForcingRaw p c hM hT
            Traj Uw Vw s) x = _
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume b] with s hsb hsI
  rw [Set.uIoc_of_le hab.le] at hsI
  have hsb' : s < b := lt_of_le_of_ne hsI.2 hsb
  have hs0 : 0 ≤ s := ha.le.trans hsI.1.le
  have hsT : s ≤ T := hsI.2.trans hbT.le
  let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
  have hstripS : ∀ y, (Ext s).1 y ∈ Set.Icc (0 : ℝ) M := by
    intro y
    rw [show Ext s = Traj zs by
      exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
    exact hstrip zs y
  have hconj := exp_mul_wholeLineDriftHeatOp_eq_weightedMovingHeatEta
    (eta := eta) (c := c) (t := b - s) (sub_pos.mpr hsb')
      (canonicalGeneratorForcingRaw p c hM hT Traj Uw Vw s) x
  rw [hconj]
  congr 2
  funext y
  simpa [u, v, Ext, Traj] using
    (canonicalGeneratorForcingRaw_exp_eq_weighted
      (eta := eta) (c := c) (s := s)
      p hM hT Traj Uw Vw hstripS y)

/-- A pointwise full-generator restart lifts directly to `L²` under
joint measurability, a uniform forcing square budget, and measurable `L²`
realizations.  Neither the state nor the forcing trajectory is assumed
continuous in time. -/
theorem weightedMovingHeatFullGeneratorCandidate_eq_of_pointwise_restart_bounded_measurable
    {eta c a r Cf : ℝ} (har : a < r) (hCf : 0 ≤ Cf)
    {z f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hz_joint : Measurable (Function.uncurry z))
    (hf_joint : Measurable (Function.uncurry f))
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ Cf)
    (hFrep : ∀ q ∈ Set.Icc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hFtime : AEStronglyMeasurable F volume)
    (hpoint : ∀ᵐ x ∂volume,
      z r x = weightedMovingHeatEta eta c (r - a) (z a) x +
        ∫ q in a..r,
          weightedMovingHeatEta eta c (r - q) (f q) x) :
    wholeLineRealL2Total (z r) =
      weightedMovingHeatFullGeneratorCandidate eta c a
        (wholeLineRealL2Total (z a)) F r := by
  have hz_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (z q) volume := by
    intro q hq
    exact hz_joint.of_uncurry_left.aestronglyMeasurable
  have hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume := by
    intro q hq
    exact hf_joint.of_uncurry_left.aestronglyMeasurable
  have hFeq : ∀ q ∈ Set.Icc a r,
      wholeLineRealL2Total (f q) = F q := by
    intro q hq
    apply Lp.ext
    filter_upwards [wholeLineRealL2Total_coe_ae (f q)
        (hf_meas q hq) (hf_sq q hq), hFrep q hq]
      with x htotal hrep
    rw [htotal, hrep]
  have hhistF : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      (volume.restrict (Set.Icc a r)) :=
    weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_aestronglyMeasurable
      (eta := eta) (c := c) (tau := r) (a := a) (r := r) hFtime
  have hhistTotal : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r)) := by
    apply hhistF.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    rw [hFeq q hq]
  have hjointHeat : AEStronglyMeasurable
      (fun w : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - w.1) (f w.1) w.2)
      ((volume.restrict (Set.Ioc a r)).prod volume) :=
    (weightedMovingHeatEta_history_stronglyMeasurable_of_joint_measurable_bounded
      (eta := eta) (c := c) (tau := r) hf_joint).aestronglyMeasurable
  have hraw :=
    weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total_of_uniform_square_bound
      (eta := eta) (c := c) har hCf hz_meas hz_sq hf_meas hf_sq
        hf_le hhistTotal hjointHeat hpoint
  rw [hraw]
  unfold weightedMovingHeatFullGeneratorCandidate
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  rw [Set.uIcc_of_le har.le] at hq
  change weightedMovingHeatL2Semigroup eta c (r - q)
      (wholeLineRealL2Total (f q)) =
    weightedMovingHeatL2Semigroup eta c (r - q) (F q)
  rw [hFeq q hq]

/-- Closed-window form of the continuity-free pointwise-to-`L²` lift.  The
left endpoint is the semigroup identity; every later terminal slice uses the
same joint measurability, square budget, and measurable Hilbert forcing. -/
theorem
    weightedMovingHeatFullGeneratorCandidate_eq_on_window_of_pointwise_restart_bounded_measurable
    {eta c a r Cf : ℝ} (hCf : 0 ≤ Cf)
    {z f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hz_joint : Measurable (Function.uncurry z))
    (hf_joint : Measurable (Function.uncurry f))
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ Cf)
    (hFrep : ∀ q ∈ Set.Icc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hFtime : AEStronglyMeasurable F volume)
    (hpoint : ∀ t ∈ Set.Ioc a r, ∀ᵐ x ∂volume,
      z t x = weightedMovingHeatEta eta c (t - a) (z a) x +
        ∫ q in a..t,
          weightedMovingHeatEta eta c (t - q) (f q) x) :
    ∀ t ∈ Set.Icc a r,
      wholeLineRealL2Total (z t) =
        weightedMovingHeatFullGeneratorCandidate eta c a
          (wholeLineRealL2Total (z a)) F t := by
  intro t ht
  rcases ht.1.eq_or_lt with hta | hat
  · subst t
    simp [weightedMovingHeatFullGeneratorCandidate,
      weightedMovingHeatL2Semigroup_zero]
  · exact
      weightedMovingHeatFullGeneratorCandidate_eq_of_pointwise_restart_bounded_measurable
        hat hCf hz_joint hf_joint
          (fun q hq => hz_sq q ⟨hq.1, hq.2.trans ht.2⟩)
          (fun q hq => hf_sq q ⟨hq.1, hq.2.trans ht.2⟩)
          (fun q hq => hf_le q ⟨hq.1, hq.2.trans ht.2⟩)
          (fun q hq => hFrep q ⟨hq.1, hq.2.trans ht.2⟩)
          hFtime (hpoint t ⟨hat, ht.2⟩)

end Chemotaxis.Paper1
