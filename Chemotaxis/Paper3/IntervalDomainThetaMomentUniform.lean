import Chemotaxis.Paper3.IntervalDomainNegativeSensitivityMassConvergence
import Chemotaxis.Paper3.LyapunovFunction

/-!
# Theta-moment convergence implies uniform convergence on the interval

This file closes the compactness half of the stabilization argument on the
actual unit interval.  A bounded family of nonnegative profiles with a common
spatial Lipschitz constant cannot have vanishing theta dissipation while
remaining a fixed distance from the positive equilibrium.  The dynamic result
then combines this static coercivity with the concrete positive-time Lipschitz
producer for bounded classical solutions.

No stability, persistence, basin-entry, or convergence package is assumed.
-/

namespace Chemotaxis.Paper3

open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2

noncomputable section

local instance intervalDomainThetaMomentMetricSpace : MetricSpace intervalDomainPoint :=
  inferInstanceAs (MetricSpace (Set.Icc (0 : ℝ) 1))

/-- The scalar theta-dissipation integrand. -/
def intervalDomainThetaDissipationIntegrand
    (uStar theta z : ℝ) : ℝ :=
  (z - uStar) * (z ^ theta - uStar ^ theta)

theorem continuous_intervalDomainThetaDissipationIntegrand
    {uStar theta : ℝ} (htheta : 0 ≤ theta) :
    Continuous (intervalDomainThetaDissipationIntegrand uStar theta) := by
  unfold intervalDomainThetaDissipationIntegrand
  exact (continuous_id.sub continuous_const).mul
    ((Real.continuous_rpow_const htheta).sub continuous_const)

theorem intervalDomainThetaDissipationIntegrand_nonneg
    {uStar theta z : ℝ}
    (huStar : 0 ≤ uStar) (htheta : 0 ≤ theta) (hz : 0 ≤ z) :
    0 ≤ intervalDomainThetaDissipationIntegrand uStar theta z := by
  exact thetaDissipationIntegrand_nonneg huStar htheta hz

/-- For a positive exponent and a positive equilibrium, the theta-dissipation
integrand vanishes only at the equilibrium. -/
theorem intervalDomainThetaDissipationIntegrand_eq_zero_iff
    {uStar theta z : ℝ}
    (huStar : 0 < uStar) (htheta : 0 < theta) (hz : 0 ≤ z) :
    intervalDomainThetaDissipationIntegrand uStar theta z = 0 ↔ z = uStar := by
  constructor
  · intro hzero
    rcases mul_eq_zero.mp hzero with hzu | hpow
    · exact sub_eq_zero.mp hzu
    · have hpow_eq : z ^ theta = uStar ^ theta := sub_eq_zero.mp hpow
      exact le_antisymm
        ((Real.rpow_le_rpow_iff hz huStar.le htheta).mp hpow_eq.le)
        ((Real.rpow_le_rpow_iff huStar.le hz htheta).mp hpow_eq.ge)
  · rintro rfl
    simp [intervalDomainThetaDissipationIntegrand]

/-- Static coercivity of theta dissipation on uniformly bounded and uniformly
Lipschitz nonnegative interval profiles.  Small integrated dissipation forces
pointwise closeness to the positive equilibrium, with a threshold uniform over
the whole family. -/
theorem intervalDomain_thetaDissipation_uniform_small_of_integral_small
    {uStar theta K G eps : ℝ}
    (huStar : 0 < uStar) (htheta : 0 < theta)
    (hK : 0 ≤ K) (hG : 0 ≤ G) (heps : 0 < eps) :
    ∃ q > 0, ∀ f : C(intervalDomainPoint, ℝ),
      (∀ x, 0 ≤ f x) →
      (∀ x, |f x| ≤ K) →
      LipschitzWith ⟨G, hG⟩ f →
      intervalDomain.integral
          (fun x => intervalDomainThetaDissipationIntegrand uStar theta (f x)) < q →
      ∀ x, |f x - uStar| < eps := by
  by_contra hcoercive
  push Not at hcoercive
  let q : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hq_pos : ∀ n, 0 < q n := by
    intro n
    positivity
  let f : ℕ → C(intervalDomainPoint, ℝ) := fun n =>
    Classical.choose (hcoercive (q n) (hq_pos n))
  have hf_spec (n : ℕ) :
      (∀ x, 0 ≤ f n x) ∧
      (∀ x, |f n x| ≤ K) ∧
      LipschitzWith ⟨G, hG⟩ (f n) ∧
      intervalDomain.integral
          (fun x => intervalDomainThetaDissipationIntegrand uStar theta (f n x)) <
        q n ∧
      ∃ x, eps ≤ |f n x - uStar| := by
    simpa [f] using Classical.choose_spec (hcoercive (q n) (hq_pos n))
  obtain ⟨g, phi, hphi, hfg⟩ :=
    intervalDomain_exists_uniform_convergent_subseq_of_lipschitz f
      hK hG (fun n x => (hf_spec n).2.1 x) (fun n => (hf_spec n).2.2.1)
  have hq_zero : Tendsto q atTop (𝓝 0) := by
    simpa [q, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0))
  have hq_subseq_zero : Tendsto (fun n => q (phi n)) atTop (𝓝 0) :=
    hq_zero.comp hphi.tendsto_atTop
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hfg.tendsto_at x)
      (Filter.Eventually.of_forall fun n => (hf_spec (phi n)).1 x)
  have hg_le_K : ∀ x, g x ≤ K := by
    intro x
    exact le_of_tendsto (hfg.tendsto_at x)
      (Filter.Eventually.of_forall fun n =>
        le_trans (le_abs_self (f (phi n) x)) ((hf_spec (phi n)).2.1 x))
  have htheta_uniform : TendstoUniformly
      (fun n x =>
        intervalDomainThetaDissipationIntegrand uStar theta (f (phi n) x))
      (fun x => intervalDomainThetaDissipationIntegrand uStar theta (g x)) atTop := by
    apply UniformContinuousOn.comp_tendstoUniformly
      (s := Set.Icc (0 : ℝ) K)
    · intro n x
      exact ⟨(hf_spec (phi n)).1 x,
        le_trans (le_abs_self (f (phi n) x)) ((hf_spec (phi n)).2.1 x)⟩
    · exact fun x => ⟨hg_nonneg x, hg_le_K x⟩
    · exact isCompact_Icc.uniformContinuousOn_of_continuous
        (continuous_intervalDomainThetaDissipationIntegrand htheta.le).continuousOn
    · exact hfg
  have htheta_int : Tendsto
      (fun n => intervalDomain.integral
        (fun x =>
          intervalDomainThetaDissipationIntegrand uStar theta (f (phi n) x)))
      atTop
      (𝓝 (intervalDomain.integral
        (fun x => intervalDomainThetaDissipationIntegrand uStar theta (g x)))) := by
    let F : ℕ → C(intervalDomainPoint, ℝ) := fun n =>
      ⟨fun x => intervalDomainThetaDissipationIntegrand uStar theta (f (phi n) x),
        (continuous_intervalDomainThetaDissipationIntegrand htheta.le).comp
          (f (phi n)).continuous⟩
    let Fg : C(intervalDomainPoint, ℝ) :=
      ⟨fun x => intervalDomainThetaDissipationIntegrand uStar theta (g x),
        (continuous_intervalDomainThetaDissipationIntegrand htheta.le).comp g.continuous⟩
    exact intervalDomain_integral_tendsto_of_tendstoUniformly
      (f := F) (g := Fg) (by simpa [F, Fg] using htheta_uniform)
  have htheta_int_nonpos :
      intervalDomain.integral
          (fun x => intervalDomainThetaDissipationIntegrand uStar theta (g x)) ≤ 0 := by
    exact le_of_tendsto_of_tendsto htheta_int hq_subseq_zero
      (Filter.Eventually.of_forall fun n => (hf_spec (phi n)).2.2.2.1.le)
  let Fg : C(intervalDomainPoint, ℝ) :=
    ⟨fun x => intervalDomainThetaDissipationIntegrand uStar theta (g x),
      (continuous_intervalDomainThetaDissipationIntegrand htheta.le).comp g.continuous⟩
  have hFg_nonneg : ∀ x, 0 ≤ Fg x := by
    intro x
    exact intervalDomainThetaDissipationIntegrand_nonneg
      huStar.le htheta.le (hg_nonneg x)
  have hFg_zero : ∀ x, Fg x = 0 := by
    intro x
    apply le_antisymm
    · by_contra hx
      have hxpos : 0 < Fg x := lt_of_not_ge hx
      have hint_pos :=
        intervalDomain_integral_pos_of_continuous_nonneg_of_exists_pos
          Fg hFg_nonneg ⟨x, hxpos⟩
      have : intervalDomain.integral Fg ≤ 0 := by
        exact htheta_int_nonpos
      exact (not_lt_of_ge this) hint_pos
    · exact hFg_nonneg x
  have hg_eq : ∀ x, g x = uStar := by
    intro x
    exact (intervalDomainThetaDissipationIntegrand_eq_zero_iff
      huStar htheta (hg_nonneg x)).mp (by simpa [Fg] using hFg_zero x)
  have huniform := Metric.tendstoUniformly_iff.mp hfg (eps / 2) (by linarith)
  rcases eventually_atTop.1 huniform with ⟨N, hN⟩
  obtain ⟨x, hx⟩ := (hf_spec (phi N)).2.2.2.2
  have hclose := hN N le_rfl x
  rw [Real.dist_eq, hg_eq x] at hclose
  rw [abs_sub_comm] at hclose
  linarith



end

end Chemotaxis.Paper3
