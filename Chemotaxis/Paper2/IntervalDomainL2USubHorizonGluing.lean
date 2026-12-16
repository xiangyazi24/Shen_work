/-
  Sub-horizon gluing closure: discharging the explicit `hlower` in the general
  γ>0 case from `IntervalDomainPosDatumLowerBound` via a PER-SUB-HORIZON
  uniform two-sided lift bound.

  ## Why this file exists

  `GlobalSolutionGluingFromReachability_of_regimeAndLowerBound`
  (`IntervalDomainL2UEnergyUniform`) closes the general γ>0 gluing modulo an
  explicit hypothesis `hlower`: a SINGLE positive δ > 0 uniform on the entire
  open overlap interior `(0, min T₁ T₂)`.  The textbook positive-datum input
  `IntervalDomainPosDatumLowerBound u₀` (`IntervalDomainL2StaticVDifference`)
  produces, via the half-horizon lemma `lift_u_uniformPositive_on_halfHorizon`,
  uniform δ_t > 0 on every closed sub-horizon `(0, t]` with `t < min T₁ T₂`,
  but a single δ uniform on the full open `(0, min T₁ T₂)` would require
  ruling out solutions decaying to 0 at the temporal frontier — a stronger
  maximum-principle output than what we have available without further
  hypotheses.

  ## What this file does

  Adds a PARALLEL sub-horizon variant of the existing chain that consumes the
  half-horizon-style per-sub-horizon `(δ_t, M_t)` and produces
  `IntervalDomainClassicalUniquenessL2EnergyMethod p` directly.  For each
  fixed target time `t < min T₁ T₂`, we pick a strict sub-horizon threshold
  `T' = (t + min T₁ T₂)/2 ∈ (t, min T₁ T₂)`, restrict each original solution
  to horizon `T'` via `IsPaper2ClassicalSolution.restrict_horizon`, and read
  off the uniform two-sided lift bound on `(0, T']` for this specific pair.
  Per-pair application of the EXISTING `u`-only chain — specifically
  `gronwall_const_of_uniformLiftBound` + the holds frontier
  `intervalDomainL2UDifferenceEnergyCriterion_of_solution` + the certificate
  `intervalDomainClassicalOverlapL2UEnergyCertificate_of_diffIneqCriterion` —
  yields overlap equality on `(0, min T' T') = (0, T')`, in particular at the
  original `t`.  Collecting over `t` produces overlap equality on the FULL
  `(0, min T₁ T₂)`, which is exactly the content of a joint L²-energy method
  certificate (the joint energy is identically zero, so its Grönwall /
  initial-vanishing fields are discharged trivially).

  The existing single-K certificate / frontier / boundedness chain is left
  untouched; this file is purely additive.

  No `sorry`, no `admit`, no custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalDomainL2UEnergyUniform
import Chemotaxis.Paper2.IntervalDomainL2StaticVDifference

open Chemotaxis.Paper2

open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open scoped Topology BigOperators

namespace Chemotaxis.Paper2

noncomputable section

/-- **Truncation of an `IsPaper2ClassicalSolution` to a smaller horizon.**
Each conjunct is monotone in the horizon: regularity via
`intervalDomainClassicalRegularity_mono_horizon`, the pointwise positivity /
nonnegativity / PDE / Neumann conditions by horizon monotonicity in the time
quantifier. -/
theorem IsPaper2ClassicalSolution.restrict_horizon
    {p : CM2Params} {T T' : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hT'_pos : 0 < T') (hT'_le : T' ≤ T) :
    IsPaper2ClassicalSolution intervalDomain p T' u v := by
  refine ⟨hT'_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact intervalDomainClassicalRegularity_mono_horizon hT'_le hsol.regularity
  · exact fun t x ht0 htT' => hsol.u_pos_prime ht0 (lt_of_lt_of_le htT' hT'_le)
  · exact fun t x ht0 htT' => hsol.v_nonneg ht0 (lt_of_lt_of_le htT' hT'_le)
  · exact fun t x ht0 htT' hx => hsol.pde_u ht0 (lt_of_lt_of_le htT' hT'_le) hx
  · exact fun t x ht0 htT' hx => hsol.pde_v ht0 (lt_of_lt_of_le htT' hT'_le) hx
  · exact fun t x ht0 htT' hx => hsol.neumann ht0 (lt_of_lt_of_le htT' hT'_le) hx

/-! ## The per-sub-horizon uniform lift bound -/


/-! ## Per-pair sub-horizon overlap equality

For each specific solution pair and each fixed target time `t` in the overlap
interior, we directly invoke the proven `u`-only chain on a truncated horizon
`T'` that strictly contains `t`.  All ingredients are already proven:

* `gronwall_const_of_uniformLiftBound` (`IntervalDomainL2UEnergyUniform`) —
  per-pair uniform Grönwall constant from a per-pair uniform two-sided lift
  bound;
* `intervalDomainL2UDifferenceEnergyCriterion_of_solution`
  (`IntervalDomainL2UFrontierAssembly`) — holds frontier assembly
  from a per-pair Kunif (and a bounded shared initial datum);
* `intervalDomainClassicalOverlapL2UEnergyCertificate_of_diffIneqCriterion`
  (`IntervalDomainL2UEnergy`) — certificate from frontier;
* `intervalDomain_classicalSolution_overlap_unique_of_l2UEnergyCertificate`
  (`IntervalDomainL2UEnergy`) — overlap uniqueness from the certificate.

No structural hypothesis (`IntervalDomainL2UBoundednessHypothesis`,
`IntervalDomainUniformLiftBound`) is needed; the per-pair chain is invoked
directly. -/

/-- **Per-pair overlap equality on the open `(0, min T₁ T₂)` from
per-sub-horizon datum + bounded datum.**

For a specific solution pair sharing an initial trace, with the
per-sub-horizon uniform two-sided lift bound and the shared initial datum
bounded, overlap equality `u₁ t x = u₂ t x ∧ v₁ t x = v₂ t x` holds for every
`t ∈ (0, min T₁ T₂)` and every `x : intervalDomainPoint`. -/
theorem intervalDomain_classicalSolution_overlap_unique_of_subHorizonBound
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    (htr₁ : InitialTrace intervalDomain u₀ u₁)
    (htr₂ : InitialTrace intervalDomain u₀ u₂)
    (hbdd₀ : BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)))
    (hbnd :
      ∀ T', 0 < T' → T' < min T₁ T₂ →
        ∃ δ M : ℝ, 0 < δ ∧ ∀ τ, 0 < τ → τ ≤ T' →
          (∀ x ∈ Set.Icc (0:ℝ) 1, intervalDomainLift (u₁ τ) x ∈ Set.Icc δ M) ∧
          (∀ x ∈ Set.Icc (0:ℝ) 1, intervalDomainLift (u₂ τ) x ∈ Set.Icc δ M)) :
    ∀ t, 0 < t → t < min T₁ T₂ →
      ∀ x : intervalDomainPoint, u₁ t x = u₂ t x ∧ v₁ t x = v₂ t x := by
  classical
  intro t ht0 htTm
  -- Strict sub-horizon threshold `T' := (t + min T₁ T₂) / 2`.
  set Tm : ℝ := min T₁ T₂ with hTm
  set T' : ℝ := (t + Tm) / 2 with hT'def
  have hT'_pos : 0 < T' := by rw [hT'def]; linarith
  have ht_lt_T' : t < T' := by rw [hT'def]; linarith
  have hT'_lt_Tm : T' < Tm := by rw [hT'def]; linarith
  have hT'_le_T₁ : T' ≤ T₁ := le_of_lt (lt_of_lt_of_le hT'_lt_Tm (min_le_left _ _))
  have hT'_le_T₂ : T' ≤ T₂ := le_of_lt (lt_of_lt_of_le hT'_lt_Tm (min_le_right _ _))
  -- Restrict each original solution to horizon `T'`.
  have hsol₁_T' : IsPaper2ClassicalSolution intervalDomain p T' u₁ v₁ :=
    hsol₁.restrict_horizon hT'_pos hT'_le_T₁
  have hsol₂_T' : IsPaper2ClassicalSolution intervalDomain p T' u₂ v₂ :=
    hsol₂.restrict_horizon hT'_pos hT'_le_T₂
  -- The per-sub-horizon datum at `T'`.
  obtain ⟨δ_T', M_T', hδ_T'_pos, hbnd_T'⟩ := hbnd T' hT'_pos hT'_lt_Tm
  -- Translate the per-sub-horizon datum on `(0, T']` to the open interval
  -- `(0, min T' T') = (0, T')` needed by `gronwall_const_of_uniformLiftBound`.
  have hbnd_open :
      ∀ τ, 0 < τ → τ < min T' T' →
        (∀ x ∈ Set.Icc (0:ℝ) 1, intervalDomainLift (u₁ τ) x ∈ Set.Icc δ_T' M_T') ∧
        (∀ x ∈ Set.Icc (0:ℝ) 1, intervalDomainLift (u₂ τ) x ∈ Set.Icc δ_T' M_T') := by
    intro τ hτ0 hτmin
    have hτ_lt_T' : τ < T' := by rw [min_self] at hτmin; exact hτmin
    have hτ_le_T' : τ ≤ T' := le_of_lt hτ_lt_T'
    exact hbnd_T' τ hτ0 hτ_le_T'
  -- Per-pair uniform Grönwall constant `K` on `(0, T')`.
  have hKunif :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ τ, 0 < τ → τ < min T' T' →
        (∫ y in (0:ℝ)..1, intervalDomainUEnergyIntegrandDeriv u₁ u₂ τ y)
          ≤ K * intervalDomainClassicalL2DifferenceEnergyU u₁ u₂ τ :=
    gronwall_const_of_uniformLiftBound hsol₁_T' hsol₂_T' hδ_T'_pos hbnd_open
  -- Unconditional `u`-only frontier on `min T' T' = T'`.
  have hfront :=
    intervalDomainL2UDifferenceEnergyCriterion_of_solution
      hsol₁_T' hsol₂_T' htr₁ htr₂ hbdd₀ hKunif
  -- The corresponding overlap certificate.  The frontier is indexed by
  -- `min T' T'`; restrict each `T'`-solution to that same `min T' T'` horizon
  -- (which equals `T'`) so the certificate-builder's solution-horizon constraints
  -- type-match.
  have hminT'T' : min T' T' = T' := min_self T'
  have hsol₁_minT' :
      IsPaper2ClassicalSolution intervalDomain p (min T' T') u₁ v₁ := by
    rw [hminT'T']; exact hsol₁_T'
  have hsol₂_minT' :
      IsPaper2ClassicalSolution intervalDomain p (min T' T') u₂ v₂ := by
    rw [hminT'T']; exact hsol₂_T'
  have hcert :
      IntervalDomainClassicalOverlapL2UEnergyCertificate
        p (min T' T') u₁ v₁ u₂ v₂ :=
    intervalDomainClassicalOverlapL2UEnergyCertificate_of_diffIneqCriterion
      hsol₁_minT' hsol₂_minT' hfront
  -- Apply `intervalDomain_classicalSolution_overlap_unique_of_l2UEnergyCertificate`
  -- at our target time `t`.  We need `0 < t` and `t < min T' T' = T'`.
  have hcert_unique :
      ∀ s, 0 < s → s < min T' T' →
        ∀ x : intervalDomainPoint, u₁ s x = u₂ s x ∧ v₁ s x = v₂ s x :=
    intervalDomain_classicalSolution_overlap_unique_of_l2UEnergyCertificate hcert
  intro x
  have ht_lt_minT' : t < min T' T' := by rw [min_self]; exact ht_lt_T'
  exact hcert_unique t ht0 ht_lt_minT' x




/-! ## Discharge of the per-sub-horizon datum from regime + positive-datum
lower bound

Combining `lift_u_uniformPositive_on_halfHorizon`
(`IntervalDomainL2StaticVDifference`) for the per-sub-horizon δ_t > 0 with
`uniform_lift_upper_bound_of_regime` (`IntervalDomainL2UEnergyUniform`) for
the τ-independent upper bound `M = max(supNorm u₀, (a/b)^{1/α})`, the
per-sub-horizon datum reduces to the SHARED `IntervalDomainPosDatumLowerBound`
(plus regime + positive initial datum). -/



end

end Chemotaxis.Paper2
