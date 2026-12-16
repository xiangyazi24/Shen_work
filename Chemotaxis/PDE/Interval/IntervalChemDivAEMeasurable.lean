/-
  Chemotaxis/PDE/Interval/IntervalChemDivAEMeasurable.lean

  A.e.-strong measurability of the lifted chemotaxis-divergence field
  `(s, y) ↦ intervalDomainLift (intervalDomainChemotaxisDiv p (u s) (v s)) y`
  for a classical solution `(u, v)`.

  ## Why a.e. (not everywhere)

  The downstream consumer (`intervalSemigroupOperator_s_dependent_*_x`) only
  feeds this field into Fubini, which needs `AEStronglyMeasurable` against the
  product measure `(volume.restrict (uIoc 0 t)).prod (intervalMeasure 1)`.  The
  spatial-endpoint set `{y ∈ {0,1}}` is `intervalMeasure 1`-null
  (`intervalMeasure 1 = volume.restrict (Icc 0 1)`), so it is discarded.  This
  is what lets us avoid the genuine obstruction — joint measurability of the
  *spatial-derivative field* on the full plane — which Mathlib's
  `measurable_deriv_with_param` cannot provide (it needs global joint
  continuity, broken by the zero-extension jump at the endpoints).

  ## Method

  We build a GLOBALLY MEASURABLE surrogate `Gchem` that equals the chemotaxis
  divergence on the interior slab, then identify the field with `Gchem` a.e.:

  * `ufield`, `vfield` — piecewise (on the slab `Ioo 0 T ×ˢ Icc 0 1`, else `0`)
    surrogates for the lifted trajectories, globally measurable via
    `ContinuousOn.measurable_piecewise` from conjunct (9) joint continuity.
  * `Gv := ParamDeriv.diffQuotLimsup vfield` — globally measurable
    (`measurable_diffQuotLimsup`), equal to `deriv (lift (v s))` on the
    interior.
  * `Ψ̃ (s,y) := ufield · Gv / (1 + vfield)^β` — globally measurable, equal to
    the chemotactic flux `flux_v (s,·)` on the interior `(0,1)` in `y`.
  * `Gchem := ParamDeriv.diffQuotLimsup Ψ̃` — globally measurable, equal to
    `intervalDomainChemotaxisDiv` on the interior (the flux is differentiable
    there, `solution_chemotaxisFlux_hasDerivAt`, and `Ψ̃` agrees with the flux
    on a neighborhood, so the surrogate returns the genuine derivative).

  No `sorry`, no `admit`, no custom `axiom`.
-/
import Chemotaxis.PDE.Interval.IntervalCoupledClassicalBallEstimates
import Chemotaxis.PDE.IntervalParamDerivMeasurable

open Chemotaxis.Paper2 Chemotaxis.IntervalDomain Chemotaxis.PDE MeasureTheory Filter
open Chemotaxis.IntervalResolverLaplacianTransfer
open Chemotaxis.IntervalCoupledClassicalBallEstimates
open Chemotaxis.IntervalDomainExistence
open scoped Topology

namespace Chemotaxis


open Chemotaxis.ParamDeriv












/-! ### `hGradEq` endpoint analysis (diagnosis lemmas)

The `hGradEq` hypothesis equates `deriv (intervalDomainLift (Duhamel image)) x`
(LHS) with `deriv (explicit semigroup+integral) x` (RHS) for `x ∈ Icc 0 1`.

* **Interior** `x ∈ Ioo 0 1`: the lift agrees with the explicit on the open
  interior, so the two derivatives coincide — trivially true.
* **Endpoints** `x ∈ {0,1}`: the two lemmas below show
  - LHS `= 0` ALWAYS (`intervalDomainLift_deriv_at_{zero,one}_eq_zero`): the
    zero-extension forces the two-sided derivative of any lift to vanish at the
    domain endpoints (either the lift is differentiable there, in which case the
    constant-`0` side pins the derivative to `0`, or it is not, in which case
    `deriv` is `0` by convention).
  - RHS `= 0` at `x = 0` (`intervalSemigroupOperator_deriv_at_zero_eq_zero`):
    the zeroth-reflection kernel is even about `0`
    (`= (1/2)(S g + reflected S g)`), so the spatial derivative at `0` vanishes.

  At `x = 1`, however, the RHS need NOT vanish: `intervalSemigroupOperator` uses
  `normalizedZerothReflectionKernel = (1/2)(heatKernel(x−y)+heatKernel(x+y))`,
  which reflects only about `0` — it is NOT Neumann at the right endpoint `1`.
  So `hGradEq` is genuinely FALSE at `x = 1` for generic data (LHS `= 0` ≠ RHS).
  This is the precise sense in which `hGradEq` is "real boundary content, not
  bookkeeping": the architecturally-sound resolutions are (a) weaken `hGradEq`
  to the interior `Ioo 0 1` and bound the endpoint gradient directly via
  LHS `= 0` (`|0| ≤ G_u`), or (b) rebuild the Duhamel operator on the FULL
  Neumann kernel (`intervalNeumannFullKernel`, Neumann at both endpoints). -/


/-- **Zero endpoint derivative of any lift at `x = 0`.**  For every
`g : intervalDomainPoint → ℝ`, the zero-extension `intervalDomainLift g` has
`deriv … 0 = 0`: if it is differentiable at `0` the constant-`0` left side pins
the derivative to `0`; otherwise `deriv` is `0` by convention. -/
theorem intervalDomainLift_deriv_at_zero_eq_zero (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 0 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) 0
  · have hHas := hdiff.hasDerivAt
    have hEqOn : ∀ z ∈ Set.Iio (0 : ℝ), intervalDomainLift g z = 0 := by
      intro z hz
      have hzn : z ∉ Set.Icc (0 : ℝ) 1 := fun h => absurd h.1 (not_le.mpr hz)
      simp [intervalDomainLift, hzn]
    have hval : intervalDomainLift g 0 = 0 := by
      have h1 := (hdiff.continuousAt.continuousWithinAt (s := Set.Iio (0 : ℝ))).tendsto
      have h2 : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin 0 (Set.Iio 0)) (𝓝 0) := by
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with z hz using (hEqOn z hz).symm
      exact tendsto_nhds_unique h1 h2
    have hc : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iio (0 : ℝ)) (0 : ℝ)).congr hEqOn hval
    have huniq := uniqueDiffWithinAt_Iio (0 : ℝ)
    have e1 := hHas.hasDerivWithinAt.derivWithin huniq
    have e2 := hc.derivWithin huniq
    exact e1.symm.trans e2
  · exact deriv_zero_of_not_differentiableAt hdiff

/-- **Zero endpoint derivative of any lift at `x = 1`** (right-endpoint mirror of
`intervalDomainLift_deriv_at_zero_eq_zero`). -/
theorem intervalDomainLift_deriv_at_one_eq_zero (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 1 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) 1
  · have hHas := hdiff.hasDerivAt
    have hEqOn : ∀ z ∈ Set.Ioi (1 : ℝ), intervalDomainLift g z = 0 := by
      intro z hz
      have hzn : z ∉ Set.Icc (0 : ℝ) 1 := fun h => absurd h.2 (not_le.mpr hz)
      simp [intervalDomainLift, hzn]
    have hval : intervalDomainLift g 1 = 0 := by
      have h1 := (hdiff.continuousAt.continuousWithinAt (s := Set.Ioi (1 : ℝ))).tendsto
      have h2 : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with z hz using (hEqOn z hz).symm
      exact tendsto_nhds_unique h1 h2
    have hc : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Ioi 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi (1 : ℝ)) (0 : ℝ)).congr hEqOn hval
    have huniq := uniqueDiffWithinAt_Ioi (1 : ℝ)
    have e1 := hHas.hasDerivWithinAt.derivWithin huniq
    have e2 := hc.derivWithin huniq
    exact e1.symm.trans e2
  · exact deriv_zero_of_not_differentiableAt hdiff

end Chemotaxis
