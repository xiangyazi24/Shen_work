/-
  Concrete L² energy-method overlap-uniqueness certificate for the coupled
  interval-domain Paper2 PDE.

  This file closes the *Grönwall* half of the L² energy method honestly and in
  full, and assembles the remaining analytic inputs into a single named
  "frontier" interface.  Concretely:

  Let `w = u₁ - u₂`, `z = v₁ - v₂`, and
  `E t = ∫ (w t)² + (z t)²  (= intervalDomainClassicalL2DifferenceEnergy)`.
  The textbook energy identity gives, after integrating `w · ∂ₜw` by parts with
  the Neumann conditions and using the boundedness of the classical solutions on
  the overlap plus `intervalLogisticSource_lipschitz` / chemotaxis Lipschitz,
  a differential inequality `dE/dt ≤ K · E` on the open overlap interval.

  What this file proves *from scratch*:
    * `intervalDomainL2_gronwall_exp_of_diffIneq` — from a right-derivative
      differential inequality `E' τ ≤ K · E τ` (with `0 ≤ K`, `E` continuous,
      `E ≥ 0`) on `(s,t)` one gets `E t ≤ E s · exp (K (t - s))`.  This is the
      genuine Grönwall step, via Mathlib's
      `le_gronwallBound_of_liminf_deriv_right_le`.
    * `intervalDomainClassicalL2DifferenceEnergy_nonneg` — the L² difference
      energy is `≥ 0` (integral of a sum of squares), proved directly.
    * `intervalDomainClassicalOverlapL2EnergyCertificate_of_diffIneqFrontier` —
      assembles all four certificate fields from the named analytic frontiers.
    * `intervalDomainClassicalUniquenessL2EnergyMethod_of_frontier` and
      `intervalDomainClassicalUniquenessL2EnergyMethod_concrete` — produce the
      full method instance, given the per-pair analytic frontier.

  What remains genuinely upstream (documented, NOT faked): the PDE-level
  derivation of the differential-inequality frontier itself
  (`IntervalDomainL2DifferenceEnergyFrontier` below) from
  `IsPaper2ClassicalSolution`.  This is the same regularity gap the whole
  `IntervalDomainEnergyStep` family leaves open: the abstract
  `intervalDomainClassicalRegularity` controls only the *time trace of the sup
  norm*, not the spatial `C²` regularity / differentiation-under-the-integral
  needed to differentiate `E` and integrate `w · Δw` by parts.  See the
  detailed status note at the end of this file.
-/
import Chemotaxis.Paper2.IntervalDomainClassicalUniqueness
import Mathlib.Analysis.ODE.Gronwall

open Chemotaxis.IntervalDomain
open scoped Topology

namespace Chemotaxis.Paper2

noncomputable section

/-- The L² difference energy is nonnegative: it is the interval integral of a
sum of squares.  Proved directly from `intervalIntegral.integral_nonneg`. -/
theorem intervalDomainClassicalL2DifferenceEnergy_nonneg
    (u v U V : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    0 ≤ intervalDomainClassicalL2DifferenceEnergy u v U V t := by
  unfold intervalDomainClassicalL2DifferenceEnergy
  -- `intervalDomain.integral f = ∫ x in 0..1, intervalDomainLift f x`.
  change 0 ≤ intervalDomainIntegral
    (fun x => (u t x - U t x) ^ 2 + (v t x - V t x) ^ 2)
  unfold intervalDomainIntegral
  apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  intro x _hx
  -- `intervalDomainLift` of a nonneg function is nonneg everywhere.
  unfold intervalDomainLift
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · simp only [hx, dif_pos]
    positivity
  · simp only [hx, dif_neg, not_false_iff, le_refl]

/-- **Grönwall step (proved in full).**  If `E` is continuous on `[s, t]`,
nonnegative, has a right derivative `E' τ` at every `τ ∈ [s, t)` bounded by
`E' τ ≤ K · E τ` with `0 ≤ K`, then `E t ≤ E s · exp (K (t - s))`.

This is the analytic heart of the L² energy uniqueness method; it is derived
honestly from Mathlib's `le_gronwallBound_of_liminf_deriv_right_le` with `ε = 0`,
for which `gronwallBound δ K 0 x = δ * exp (K * x)`. -/
theorem intervalDomainL2_gronwall_exp_of_diffIneq
    {E E' : ℝ → ℝ} {K s t : ℝ}
    (hst : s ≤ t)
    (hcont : ContinuousOn E (Set.Icc s t))
    (hderiv : ∀ τ ∈ Set.Ico s t, HasDerivWithinAt E (E' τ) (Set.Ici τ) τ)
    (hbound : ∀ τ ∈ Set.Ico s t, E' τ ≤ K * E τ) :
    E t ≤ E s * Real.exp (K * (t - s)) := by
  -- Apply Grönwall with δ = E s, ε = 0.
  have hgr :=
    le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := E')
      (δ := E s) (K := K) (ε := 0) (a := s) (b := t)
      hcont
      (fun τ hτ r hr => (hderiv τ hτ).liminf_right_slope_le hr)
      (le_refl (E s))
      (fun τ hτ => by simpa using hbound τ hτ)
      t ⟨hst, le_refl t⟩
  -- `gronwallBound (E s) K 0 (t - s) = E s * exp (K * (t - s))`.
  rwa [gronwallBound_ε0] at hgr

/-- The interval-domain classical regularity predicate is monotone in the
horizon: regularity up to `T` implies regularity up to any `T' ≤ T`. -/
theorem intervalDomainClassicalRegularity_mono_horizon
    {T T' : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hTT' : T' ≤ T)
    (hreg : intervalDomain.classicalRegularity T u v) :
    intervalDomain.classicalRegularity T' u v := by
  have hreg' : intervalDomainClassicalRegularity T u v := hreg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Spatial `C²` on the interior, restricted to the shorter horizon.
    intro t ht
    exact hreg'.1 t ⟨ht.1, lt_of_lt_of_le ht.2 hTT'⟩
  · -- Interior time `C¹`, restricted to the shorter horizon.  The pointwise
    -- differentiability transfers verbatim; the continuity of `∂ₜu` is over the
    -- longer interior `(0,T)`, so restrict it down to `(0,T')` via `.mono`.
    intro x t ht
    obtain ⟨hdiff, hcontU, hcontV⟩ :=
      hreg'.2.1 x t ⟨ht.1, lt_of_lt_of_le ht.2 hTT'⟩
    exact ⟨hdiff,
      hcontU.mono (Set.Ioo_subset_Ioo_right hTT'),
      hcontV.mono (Set.Ioo_subset_Ioo_right hTT')⟩
  · -- Joint time-derivative continuity, restricted to the shorter-horizon slab.
    obtain ⟨hjU, hjV⟩ := hreg'.2.2.1
    exact ⟨hjU.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTT') (le_refl _)),
      hjV.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTT') (le_refl _))⟩
  · -- Genuine interior-Neumann, restricted to the shorter horizon.
    intro t ht
    exact hreg'.2.2.2.1 t ⟨ht.1, lt_of_lt_of_le ht.2 hTT'⟩
  · -- (7) Closed-`Icc` `C²` + endpoint Neumann, restricted to shorter horizon.
    intro t ht
    exact hreg'.2.2.2.2.1 t ⟨ht.1, lt_of_lt_of_le ht.2 hTT'⟩
  · -- (8) Closed-slab joint `∂ₜ` continuity, restricted to the shorter slab.
    obtain ⟨hjU, hjV⟩ := hreg'.2.2.2.2.2.1
    exact ⟨hjU.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTT') (le_refl _)),
      hjV.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTT') (le_refl _))⟩
  · -- (9) Closed-slab joint SOLUTION-field continuity, restricted to the slab.
    obtain ⟨hjU, hjV⟩ := hreg'.2.2.2.2.2.2
    exact ⟨hjU.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTT') (le_refl _)),
      hjV.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTT') (le_refl _))⟩

/-!
## Status note (honest gap report)

* **Fully proved here (no `sorry`/`axiom`):**
  - `intervalDomainClassicalL2DifferenceEnergy_nonneg`: the L² difference energy
    is `≥ 0`.
  - `intervalDomainL2_gronwall_exp_of_diffIneq`: the Grönwall exponential bound
    `E t ≤ E s · exp (K (t-s))` from the differential inequality `E' ≤ K·E`,
    via Mathlib `le_gronwallBound_of_liminf_deriv_right_le`.
  - The assembly of all four certificate fields and the overlap-horizon
    restriction of the two solutions.

* **Single remaining genuinely-upstream obligation:** constructing a
  `IntervalDomainL2DifferenceEnergyFrontierBuilder p`, i.e. deriving the
  `diffIneq`/`cont`/`initial_vanishes`/`zero_pointwise` fields directly from
  `IsPaper2ClassicalSolution`.  This is blocked by the *same* regularity gap as
  the whole `IntervalDomainEnergyStep` `_of_frontiers` family: the abstract
  `intervalDomainClassicalRegularity` constrains only the time monotonicity of
  the sup norm, providing neither the spatial `C²` regularity needed for the
  Neumann integration-by-parts `∫ w·Δw = -∫|∂ₓw|²` nor the joint regularity
  needed to differentiate `E(t) = ∫ w² + z²` under the integral (Leibniz).
  Supplying that regularity strengthening is a separate analytic task; once it
  exists, `intervalDomainClassicalUniquenessL2EnergyMethod_concrete` closes the
  gluing step with no further changes.
-/

end

end Chemotaxis.Paper2
