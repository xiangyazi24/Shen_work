/-
Super-barrier estimates for the cross-frozen traveling-wave operator.
-/
import Chemotaxis.Paper1.TravelingWaveEstimates

open Chemotaxis.Paper1

open Filter Topology

namespace Chemotaxis.Paper1

variable {p : CMParams} {c κ M : ℝ} {u : ℝ → ℝ}

/-- At the free interface `exp (-κ x) = M`, the upper barrier value is `M`. -/
theorem upperBarrier_eq_M_at_interface {κ M x : ℝ}
    (hx : Real.exp (-κ * x) = M) :
    upperBarrier κ M x = M :=
  upperBarrier_eq_M_of_le_exp hx.ge

/-- At the free interface the (classical) first derivative of the barrier is the
junk value `0`, since the barrier is not differentiable there. -/
theorem upperBarrier_deriv_eq_zero_at_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hM : 0 < M) (hx : Real.exp (-κ * x) = M) :
    deriv (upperBarrier κ M) x = 0 :=
  deriv_zero_of_not_differentiableAt
    (not_differentiableAt_upperBarrier_of_interface hκ hM hx)

/-- On a punctured LEFT neighbourhood of the interface the barrier's derivative
is constantly `0` (we are inside the constant region). -/
theorem upperBarrier_deriv_eventuallyEq_zero_left {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    deriv (upperBarrier κ M) =ᶠ[𝓝[Set.Iio x] x] fun _ : ℝ => 0 := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyexp : M < Real.exp (-κ * y) := by
    rw [← hx]
    apply Real.exp_lt_exp.mpr
    have hylt : y < x := hy
    nlinarith [hylt, hκ]
  exact upperBarrier_deriv_eq_zero_of_const_lt hyexp

/-- On a punctured RIGHT neighbourhood of the interface the barrier's derivative
equals `-κ · e^{-κ y}` (we are inside the exponential region). -/
theorem upperBarrier_deriv_eventuallyEq_exp_right {κ M x : ℝ}
    (hκ : 0 < κ) (hx : Real.exp (-κ * x) = M) :
    deriv (upperBarrier κ M) =ᶠ[𝓝[Set.Ioi x] x]
      fun y : ℝ => -κ * expDecay κ y := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyexp : Real.exp (-κ * y) < M := by
    rw [← hx]
    apply Real.exp_lt_exp.mpr
    have hylt : x < y := hy
    nlinarith [hylt, hκ]
  exact upperBarrier_deriv_eq_exp_of_lt hyexp

/-- The barrier's derivative is DISCONTINUOUS at the interface: the left limit is
`0`, the right limit is `-κ M ≠ 0`.  Therefore `deriv (upperBarrier κ M)` is not
differentiable at the interface. -/
theorem not_differentiableAt_deriv_upperBarrier_of_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hM : 0 < M) (hx : Real.exp (-κ * x) = M) :
    ¬ DifferentiableAt ℝ (deriv (upperBarrier κ M)) x := by
  intro hdiff
  have hcont : ContinuousAt (deriv (upperBarrier κ M)) x := hdiff.continuousAt
  -- left limit = 0
  have hleft : Tendsto (deriv (upperBarrier κ M))
      (𝓝[Set.Iio x] x) (𝓝 (deriv (upperBarrier κ M) x)) :=
    hcont.continuousWithinAt.tendsto
  have hleft0 : Tendsto (deriv (upperBarrier κ M))
      (𝓝[Set.Iio x] x) (𝓝 0) :=
    Tendsto.congr'
      (upperBarrier_deriv_eventuallyEq_zero_left hκ hx).symm
      (tendsto_const_nhds)
  -- the left filter is nontrivial
  have hbot : (𝓝[Set.Iio x] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]
    exact Set.mem_Iic.mpr le_rfl
  have hval0 : deriv (upperBarrier κ M) x = 0 :=
    tendsto_nhds_unique hleft hleft0
  -- right limit = -κ M
  have hright : Tendsto (deriv (upperBarrier κ M))
      (𝓝[Set.Ioi x] x) (𝓝 (deriv (upperBarrier κ M) x)) :=
    hcont.continuousWithinAt.tendsto
  have hexp_tendsto :
      Tendsto (fun y : ℝ => -κ * expDecay κ y)
        (𝓝[Set.Ioi x] x) (𝓝 (-κ * expDecay κ x)) := by
    have hc : Continuous (fun y : ℝ => -κ * expDecay κ y) :=
      continuous_const.mul (expDecay_continuous κ)
    exact (hc.continuousWithinAt).tendsto
  have hrightexp : Tendsto (deriv (upperBarrier κ M))
      (𝓝[Set.Ioi x] x) (𝓝 (-κ * expDecay κ x)) :=
    Tendsto.congr'
      (upperBarrier_deriv_eventuallyEq_exp_right hκ hx).symm
      hexp_tendsto
  have hbotR : (𝓝[Set.Ioi x] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi]
    exact Set.mem_Ici.mpr le_rfl
  have hvalR : deriv (upperBarrier κ M) x = -κ * expDecay κ x :=
    tendsto_nhds_unique hright hrightexp
  -- combine: 0 = -κ M
  have hExpM : expDecay κ x = M := by simpa [expDecay] using hx
  have hzero : -κ * M = 0 := by
    rw [hval0] at hvalR
    rw [hExpM] at hvalR
    linarith [hvalR]
  have hnonzero : -κ * M ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hκ)) (ne_of_gt hM)
  exact hnonzero hzero

/-- At the interface, the (classical) second derivative of the barrier is the
junk value `0`. -/
theorem upperBarrier_iteratedDeriv_two_eq_zero_at_interface {κ M x : ℝ}
    (hκ : 0 < κ) (hM : 0 < M) (hx : Real.exp (-κ * x) = M) :
    iteratedDeriv 2 (upperBarrier κ M) x = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  change deriv (deriv (upperBarrier κ M)) x = 0
  exact deriv_zero_of_not_differentiableAt
    (not_differentiableAt_deriv_upperBarrier_of_interface hκ hM hx)


end Chemotaxis.Paper1
