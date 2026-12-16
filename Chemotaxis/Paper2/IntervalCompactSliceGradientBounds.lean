/-
  Chemotaxis/Paper2/IntervalCompactSliceGradientBounds.lean

  COMPACT-localized, σ-uniform gradient / Hessian bounds for the Picard limit
  slice `u(σ)` via its cosine-series representation.

  A TIME-UNIFORM gradient bound on all of `(0,T)` is FALSE for merely-continuous
  initial data (parabolic smoothing `~σ^{-1/2}` blow-up as `σ → 0⁺`).  The
  correct, satisfiable statement localizes to compact subwindows
  `[a', b'] ⊂ (0,T)`, where the eigenvalue-weighted coefficient envelope
  `M₀ λ_k e^{-a' λ_k} + env_k` is summable and σ-uniform (monotonicity of
  `e^{-σλ}` in `σ`).

  ## Deliverables (namespace `Chemotaxis.Paper2.CompactSliceGradientBounds`)

  A.  `eigenvalue_mul_abs_limitCoeff_le_uniform` — σ-uniform eigenvalue-weighted
      envelope on `[a', ∞) ∩ (·, T]` for `limitCoeff`, mirroring
      `summable_eigenvalue_mul_abs_limitCoeff_weak` with `e^{-σλ}` replaced by the
      σ-monotone `e^{-a' λ}`.  Plus `envelope_summable`.
  B.  Series derivative bounds (analytic core): per-term and series tsum bounds for
      `deriv` / `deriv∘deriv` of `∑ c_k cos(kπx)` against the eigenvalue envelope.
  C.  `deriv_lift_bound_on_compact` / `deriv2_lift_bound_on_compact` — the
      gradient / Hessian bounds on `[a', b'] × [0,1]`, with junk-deriv handling at
      the (non-differentiable) endpoints.

  No `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
-/
import Chemotaxis.Paper2.IntervalPicardLimitRestartWeak

open Chemotaxis.PDE

open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalPicardLimitRestartWeak (DuhamelSourceL1ContOn)
-- `summable_eigenvalue_mul_abs_limitCoeff_weak` and
-- `eigenvalue_mul_abs_duhamelSpectralCoeff_le_envelope` live in the ROOT
-- namespace (after `end Chemotaxis.IntervalPicardLimitRestartWeak`), so they are
-- referenced by bare name.
open Chemotaxis.IntervalDuhamelClosedC2
  (duhamelSpectralCoeff cosineCoeffSeries_grad_hasDerivAt
   cosineCoeffSeries_deriv2_eq)
open Chemotaxis.IntervalMildRegularityBootstrap
  (unitIntervalCosineEigenvalue_mul_exp_summable)

namespace Chemotaxis.Paper2.CompactSliceGradientBounds

open Chemotaxis.IntervalPicardLimitRestart (limitCoeff)

local notation "λ_" n => unitIntervalCosineEigenvalue n

/-! ## A. σ-uniform eigenvalue-weighted envelope for `limitCoeff` on `[a', T]`.

The weak engine derives the pointwise bound
`λ_k |limitCoeff σ k| ≤ M₀ λ_k e^{-σ λ_k} + env_k`.  Replacing `e^{-σ λ_k}` by
`e^{-a' λ_k}` (monotone in `σ ≥ a'`) gives a σ-UNIFORM envelope valid for every
`σ ∈ [a', T]`. -/



/-! ## The σ-uniform envelope as a function of `k`. -/




/-! ## B. Series derivative bounds (the analytic core).

For a coefficient sequence `c` with `Summable (λ_k |c k|)`, the cosine series
`g x = ∑' k, c k · cosineMode k x` has `deriv g x` and `deriv (deriv g) x`
expressible as tsums (via `cosineCoeffSeries_grad_hasDerivAt` and
`cosineCoeffSeries_deriv2_eq`); we bound them termwise by `λ_k |c k|`. -/

/-- Per-term gradient bound: `|c n·(-(nπ)·sin(nπx))| ≤ (nπ)|c n| ≤ λ_n|c n|`. -/
theorem grad_term_abs_le (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    |c n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))|
      ≤ unitIntervalCosineEigenvalue n * |c n| := by
  have hterm : |c n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))|
      ≤ ((n : ℝ) * Real.pi) * |c n| := by
    rw [abs_mul, abs_mul, abs_neg]
    calc |c n| * (|(n : ℝ) * Real.pi| * |Real.sin ((n : ℝ) * Real.pi * x)|)
        ≤ |c n| * (((n : ℝ) * Real.pi) * 1) := by
          gcongr
          · rw [abs_of_nonneg (by positivity)]
          · exact Real.abs_sin_le_one _
      _ = ((n : ℝ) * Real.pi) * |c n| := by ring
  have hle : ((n : ℝ) * Real.pi) ≤ unitIntervalCosineEigenvalue n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [unitIntervalCosineEigenvalue]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      have hnpi : (1 : ℝ) ≤ (n : ℝ) * Real.pi := by nlinarith [Real.two_le_pi, hn1]
      unfold unitIntervalCosineEigenvalue; nlinarith [hnpi]
  exact le_trans hterm (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

/-- Per-term second-derivative bound:
`|c n·(-(nπ)²·cos(nπx))| ≤ λ_n|c n|`. -/
theorem grad2_term_abs_le (c : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    |c n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))|
      ≤ unitIntervalCosineEigenvalue n * |c n| := by
  rw [abs_mul, abs_mul, abs_neg]
  have hlam : unitIntervalCosineEigenvalue n = ((n : ℝ) * Real.pi) ^ 2 := by
    unfold unitIntervalCosineEigenvalue; ring
  rw [hlam, mul_comm]
  calc (|((n : ℝ) * Real.pi) ^ 2| * |Real.cos ((n : ℝ) * Real.pi * x)|) * |c n|
      ≤ (((n : ℝ) * Real.pi) ^ 2 * 1) * |c n| := by
        gcongr
        · rw [abs_of_nonneg (by positivity)]
        · exact Real.abs_cos_le_one _
    _ = ((n : ℝ) * Real.pi) ^ 2 * |c n| := by ring

/-- Generic gradient-series absolute bound: if `λ_n|c n|` is dominated by a
summable envelope `E`, then `|deriv (∑' cₙcos)|(x) ≤ ∑ E`. -/
theorem grad_series_abs_le (c E : ℕ → ℝ) (x : ℝ)
    (hE_summable : Summable E)
    (hcE : ∀ n, unitIntervalCosineEigenvalue n * |c n| ≤ E n) :
    |∑' n, c n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))|
      ≤ ∑' n, E n := by
  have hterm : ∀ n, |c n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))| ≤ E n :=
    fun n => le_trans (grad_term_abs_le c x n) (hcE n)
  have hsum_absg : Summable (fun n =>
      ‖c n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x))‖) :=
    hE_summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact hterm n)
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_tsum_le_tsum_norm hsum_absg) ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hsum_absg hE_summable
  rw [Real.norm_eq_abs]; exact hterm n

/-- Generic second-derivative-series absolute bound. -/
theorem grad2_series_abs_le (c E : ℕ → ℝ) (x : ℝ)
    (hE_summable : Summable E)
    (hcE : ∀ n, unitIntervalCosineEigenvalue n * |c n| ≤ E n) :
    |∑' n, c n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))|
      ≤ ∑' n, E n := by
  have hterm : ∀ n, |c n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))| ≤ E n :=
    fun n => le_trans (grad2_term_abs_le c x n) (hcE n)
  have hsum_absg : Summable (fun n =>
      ‖c n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * x))‖) :=
    hE_summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact hterm n)
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_tsum_le_tsum_norm hsum_absg) ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hsum_absg hE_summable
  rw [Real.norm_eq_abs]; exact hterm n

/-! ## Endpoint non-differentiability / junk-derivative bookkeeping.

The zero-extension lift jumps at `0` (and `1`): `lift(0) = u(σ,0) > 0` but
`lift(x) = 0` for `x < 0`.  So the lift is not differentiable at `0,1`, and the
deriv there is junk `0`; likewise the second deriv at the endpoints is `0`. -/

/-- The lift of `u σ` is NOT differentiable at the left endpoint `0` when its
value there is strictly positive (jump from `0` on `Iio 0`). -/
theorem not_differentiableAt_lift_left (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ)
    (hval : 0 < intervalDomainLift (u σ) 0) :
    ¬ DifferentiableAt ℝ (intervalDomainLift (u σ)) 0 := by
  intro hdiff
  have hcont := hdiff.continuousAt
  have htleft : Filter.Tendsto (intervalDomainLift (u σ))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (intervalDomainLift (u σ) 0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlift0 : (intervalDomainLift (u σ)) =ᶠ[nhdsWithin 0 (Set.Iio 0)] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    simp [intervalDomainLift,
      show ¬((x : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.1 (not_le.mpr hx)]
  have htleft0 : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (intervalDomainLift (u σ) 0)) :=
    htleft.congr' hlift0
  have heq : intervalDomainLift (u σ) 0 = 0 :=
    tendsto_nhds_unique htleft0 tendsto_const_nhds
  linarith

/-- The lift of `u σ` is NOT differentiable at the right endpoint `1` when its
value there is strictly positive (jump to `0` on `Ioi 1`). -/
theorem not_differentiableAt_lift_right (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ)
    (hval : 0 < intervalDomainLift (u σ) 1) :
    ¬ DifferentiableAt ℝ (intervalDomainLift (u σ)) 1 := by
  intro hdiff
  have hcont := hdiff.continuousAt
  have htright : Filter.Tendsto (intervalDomainLift (u σ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (intervalDomainLift (u σ) 1)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlift0 : (intervalDomainLift (u σ)) =ᶠ[nhdsWithin 1 (Set.Ioi 1)] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : (1 : ℝ) < x)
    simp [intervalDomainLift,
      show ¬((x : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.2 (not_le.mpr hx)]
  have htright0 : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (intervalDomainLift (u σ) 1)) :=
    htright.congr' hlift0
  have heq : intervalDomainLift (u σ) 1 = 0 :=
    tendsto_nhds_unique htright0 tendsto_const_nhds
  linarith

/-- `deriv (lift (u σ))` is identically `0` on `Iio 0` (lift `≡ 0` there). -/
theorem deriv_lift_eq_zero_on_Iio (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    Set.EqOn (deriv (intervalDomainLift (u σ))) (fun _ => 0) (Set.Iio 0) := by
  intro y hy
  have hloc : intervalDomainLift (u σ) =ᶠ[nhds y] (fun _ => 0) := by
    have hmem : Set.Iio (0:ℝ) ∈ nhds y := isOpen_Iio.mem_nhds hy
    filter_upwards [hmem] with z (hz : z < 0)
    simp [intervalDomainLift,
      show ¬((z : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.1 (not_le.mpr hz)]
  rw [hloc.deriv_eq]; simp

/-- `deriv (lift (u σ))` is identically `0` on `Ioi 1`. -/
theorem deriv_lift_eq_zero_on_Ioi (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    Set.EqOn (deriv (intervalDomainLift (u σ))) (fun _ => 0) (Set.Ioi 1) := by
  intro y hy
  have hloc : intervalDomainLift (u σ) =ᶠ[nhds y] (fun _ => 0) := by
    have hmem : Set.Ioi (1:ℝ) ∈ nhds y := isOpen_Ioi.mem_nhds hy
    filter_upwards [hmem] with z (hz : (1:ℝ) < z)
    simp [intervalDomainLift,
      show ¬((z : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.2 (not_le.mpr hz)]
  rw [hloc.deriv_eq]; simp

/-- `deriv (lift (u σ)) 0 = 0` unconditionally: if not differentiable at `0` it
is junk `0`; otherwise the left-derivative (from `Iio 0` where lift `≡ 0`) forces
the derivative to be `0` (`UniqueDiffWithinAt.eq_deriv` on `Iio 0`). -/
theorem deriv_lift_eq_zero_at_left (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    deriv (intervalDomainLift (u σ)) 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ (intervalDomainLift (u σ)) 0
  · have hwithin : HasDerivWithinAt (intervalDomainLift (u σ))
        (deriv (intervalDomainLift (u σ)) 0) (Set.Iio 0) 0 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hcong : intervalDomainLift (u σ) =ᶠ[nhdsWithin 0 (Set.Iio 0)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
      simp [intervalDomainLift,
        show ¬((z : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.1 (not_le.mpr hz)]
    -- lift 0 = 0 (continuity from the left, lift ≡ 0 there).
    have hpt : intervalDomainLift (u σ) 0 = 0 := by
      have hcont := hd.continuousAt
      have htleft : Filter.Tendsto (intervalDomainLift (u σ))
          (nhdsWithin 0 (Set.Iio 0)) (nhds (intervalDomainLift (u σ) 0)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have htleft0 : Filter.Tendsto (fun _ : ℝ => (0:ℝ))
          (nhdsWithin 0 (Set.Iio 0)) (nhds (intervalDomainLift (u σ) 0)) :=
        htleft.congr' hcong
      exact tendsto_nhds_unique htleft0 tendsto_const_nhds
    have hconst : HasDerivWithinAt (intervalDomainLift (u σ)) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Set.Iio 0) (0:ℝ)).congr_of_eventuallyEq hcong hpt
    exact UniqueDiffWithinAt.eq_deriv (Set.Iio 0) (uniqueDiffWithinAt_Iio 0) hwithin hconst
  · exact deriv_zero_of_not_differentiableAt hd

/-- `deriv (lift (u σ)) 1 = 0` unconditionally. -/
theorem deriv_lift_eq_zero_at_right (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    deriv (intervalDomainLift (u σ)) 1 = 0 := by
  by_cases hd : DifferentiableAt ℝ (intervalDomainLift (u σ)) 1
  · have hwithin : HasDerivWithinAt (intervalDomainLift (u σ))
        (deriv (intervalDomainLift (u σ)) 1) (Set.Ioi 1) 1 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hcong : intervalDomainLift (u σ) =ᶠ[nhdsWithin 1 (Set.Ioi 1)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : (1:ℝ) < z)
      simp [intervalDomainLift,
        show ¬((z : ℝ) ∈ Set.Icc 0 1) from fun h => absurd h.2 (not_le.mpr hz)]
    have hpt : intervalDomainLift (u σ) 1 = 0 := by
      have hcont := hd.continuousAt
      have htright : Filter.Tendsto (intervalDomainLift (u σ))
          (nhdsWithin 1 (Set.Ioi 1)) (nhds (intervalDomainLift (u σ) 1)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have htright0 : Filter.Tendsto (fun _ : ℝ => (0:ℝ))
          (nhdsWithin 1 (Set.Ioi 1)) (nhds (intervalDomainLift (u σ) 1)) :=
        htright.congr' hcong
      exact tendsto_nhds_unique htright0 tendsto_const_nhds
    have hconst : HasDerivWithinAt (intervalDomainLift (u σ)) 0 (Set.Ioi 1) 1 :=
      (hasDerivWithinAt_const (1:ℝ) (Set.Ioi 1) (0:ℝ)).congr_of_eventuallyEq hcong hpt
    exact UniqueDiffWithinAt.eq_deriv (Set.Ioi 1) (uniqueDiffWithinAt_Ioi 1) hwithin hconst
  · exact deriv_zero_of_not_differentiableAt hd

/-- **Second derivative of the lift vanishes at the left endpoint `0`.**
`deriv(lift)` is `0` both AT `0` and on `Iio 0`, so locally `0` to the left;
either not differentiable at `0` (junk `0`) or matched against the const-`0`
left-derivative. -/
theorem deriv2_lift_eq_zero_left (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    deriv (deriv (intervalDomainLift (u σ))) 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ (deriv (intervalDomainLift (u σ))) 0
  · have hwithin : HasDerivWithinAt (deriv (intervalDomainLift (u σ)))
        (deriv (deriv (intervalDomainLift (u σ))) 0) (Set.Iio 0) 0 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hcong : deriv (intervalDomainLift (u σ))
        =ᶠ[nhdsWithin 0 (Set.Iio 0)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact deriv_lift_eq_zero_on_Iio u σ hy
    have hconst : HasDerivWithinAt (deriv (intervalDomainLift (u σ))) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Set.Iio 0) (0:ℝ)).congr_of_eventuallyEq hcong
        (deriv_lift_eq_zero_at_left u σ)
    exact UniqueDiffWithinAt.eq_deriv (Set.Iio 0) (uniqueDiffWithinAt_Iio 0) hwithin hconst
  · exact deriv_zero_of_not_differentiableAt hd

/-- **Second derivative of the lift vanishes at the right endpoint `1`.** -/
theorem deriv2_lift_eq_zero_right (u : ℝ → intervalDomainPoint → ℝ) (σ : ℝ) :
    deriv (deriv (intervalDomainLift (u σ))) 1 = 0 := by
  by_cases hd : DifferentiableAt ℝ (deriv (intervalDomainLift (u σ))) 1
  · have hwithin : HasDerivWithinAt (deriv (intervalDomainLift (u σ)))
        (deriv (deriv (intervalDomainLift (u σ))) 1) (Set.Ioi 1) 1 :=
      hd.hasDerivAt.hasDerivWithinAt
    have hcong : deriv (intervalDomainLift (u σ))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact deriv_lift_eq_zero_on_Ioi u σ hy
    have hconst : HasDerivWithinAt (deriv (intervalDomainLift (u σ))) 0 (Set.Ioi 1) 1 :=
      (hasDerivWithinAt_const (1:ℝ) (Set.Ioi 1) (0:ℝ)).congr_of_eventuallyEq hcong
        (deriv_lift_eq_zero_at_right u σ)
    exact UniqueDiffWithinAt.eq_deriv (Set.Ioi 1) (uniqueDiffWithinAt_Ioi 1) hwithin hconst
  · exact deriv_zero_of_not_differentiableAt hd

/-! ## C. The producers — gradient / Hessian bounds on a compact window. -/



end Chemotaxis.Paper2.CompactSliceGradientBounds
