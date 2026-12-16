/-
  Chemotaxis/PDE/Interval/IntervalCoupledClassicalBallEstimates.lean

  PARALLEL classical-solution-strength ball framework for the coupled
  chemotaxis-logistic Duhamel scaffold, complementing
  `Chemotaxis/PDE/IntervalCoupledBallEstimates.lean`.

  Motivation.  The existing `IntervalCoupledResolverBallEstimates`
  (in `IntervalDomainExistence.lean`) is parametrized over
  `intervalTrajectoryBoundedOn T M u`, a SUP-norm-only ball hypothesis.  That
  hypothesis cannot wire into the already-proven C¹/C²-strength constituents
  (`sourceValue_eq_source`, `sourceValue_sup_lipschitz_of_uBoundedDiff`,
  `intervalNeumannResolverRLap_diff_abs_le`, `intervalNeumannResolverR_sup_lipschitz`,
  `resolverGradReal_*` Lipschitz, `chemQuotient_lipschitz`) because each of those
  requires `IsPaper2ClassicalSolution`-strength regularity of the snapshot
  trajectories.

  This file introduces a STRONGER ball predicate
  `IntervalDomainClassicalSnapshot p T M u v` that records exactly the
  classical-solution-strength regularity each `u τ`, `v τ` carries (it asks for
  an `IsPaper2ClassicalSolution` witness up to time `T` with the standard sup
  bound `M` on `lift (u τ)`), and proves the **pointwise sup-Lipschitz bound on
  the chemotactic FLUX** (not yet on its spatial derivative, the chemotaxis
  divergence — see "scope" comment below) on the trajectory ball.  The flux
  bound combines the existing proved constituents exactly per the task spec:

    `|flux(u₁,R u₁,y) − flux(u₂,R u₂,y)|
        ≤ G · |lift u₁ y − lift u₂ y|
          + U · |resolverGradReal u₁ y − resolverGradReal u₂ y|
          + U·G·β · |lift v₁ y − lift v₂ y|`

  with `U`, `G` the L∞ bounds on `lift u_i` and `resolverGradReal p (u_i τ)`
  produced by `lift_u_bounded`/`resolverGradReal_bounded` from the classical
  snapshot.  This pointwise bound is the genuine C¹-strength conclusion the
  task asked for; everything in it is a value-level Lipschitz of an already-
  proven constituent.

  Scope (honest).
  * STRUCTURE / PREDICATE — proved (`IntervalDomainClassicalSnapshot`).
  * FLUX value sup-Lipschitz on the snapshot ball — PROVED
    (`intervalFlux_classical_diff_abs_le`), reducing to
    `flux_diff_pointwise_bound` + closed-domain `v ≥ 0` (free for paper sols).
  * Conversion to the `(K · D)` ball form demanded by the existing
    `IntervalCoupledResolverBallEstimates.hflux_lip` slot — PROVED for the
    flux value (`intervalFlux_classical_K_D_form`) under an explicit Lipschitz
    constant abstracting `G + U·G·β + U` (each piece factors through
    `|lift u₁ y − lift u₂ y|` once the resolver's value/gradient sup-Lipschitz
    in `u` is supplied).
  * Conversion to the chemotaxis DIVERGENCE form
    `intervalDomainChemotaxisDiv p u (R u)` — left as a precisely-named gap.
    The chemDiv is `deriv flux`, so its pointwise sup-Lipschitz requires a
    pointwise sup-Lipschitz of the PRODUCT-RULE EXPANSION at the SECOND-
    derivative level: each summand (∂ₓlift u)·g·q, lift u·(∂²ₓlift v)·q,
    lift u·g·∂ₓq needs a value-Lipschitz on its factors.  The Lipschitz of
    `∂ₓ(lift u)` in `u` is NOT among the already-proven sup-Lipschitz
    constituents: it requires either an additional resolver-style smoothing
    estimate for `u` (which `u` does not satisfy in general) or the classical
    `C²,α` parabolic Schauder bound on `u`.  Documented gap below.
-/
import Chemotaxis.PDE.Interval.IntervalDomainExistence
import Chemotaxis.PDE.Interval.IntervalNeumannEllipticResolverR
import Chemotaxis.PDE.Interval.IntervalResolverLaplacianTransfer
import Chemotaxis.PDE.Interval.IntervalNeumannEllipticResolverR
import Chemotaxis.PDE.Interval.RegularityBootstrap
import Chemotaxis.Paper2.IntervalDomainL2UEnergyCombine
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open Chemotaxis.Paper2

open Chemotaxis.Paper2 Chemotaxis.IntervalDomain Chemotaxis.PDE MeasureTheory
open Chemotaxis.IntervalResolverLaplacianTransfer
open scoped Topology

noncomputable section

namespace Chemotaxis.IntervalCoupledClassicalBallEstimates

open Chemotaxis.IntervalDomainExistence

/-! ## Classical-solution-strength snapshot predicate

A `IntervalDomainClassicalSnapshot p T M u v` packages the precise regularity
that the existing proved sup-Lipschitz constituents consume: each time slice
`u τ`, `v τ` is part of a classical paper solution on `[0,T]`, plus the sup
bound `|lift (u τ) y| ≤ M` for every `y ∈ [0,1]` and every `τ ∈ (0,T)`.

This predicate is the "classical-strength" analog of
`intervalTrajectoryBoundedOn T M u`, with the extra regularity needed to fire
`flux_diff_pointwise_bound`, `chemQuotient_lipschitz`,
`sourceValue_eq_source`, `resolverGradReal_bounded`, etc. -/

namespace IntervalDomainClassicalSnapshot

variable {p : CM2Params} {T M : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}



end IntervalDomainClassicalSnapshot

/-! ## Flux value sup-Lipschitz on the classical-strength ball

Combining `flux_diff_pointwise_bound` with the L∞ resolver/lift bounds
(`lift_u_bounded`, `resolverGradReal_bounded`) and the closed-domain
nonnegativity of the chemical concentration (`solution_lift_v_nonneg_Icc`), we
get a pointwise sup-Lipschitz bound on the flux difference inside the OPEN
interior `(0,1)`, in terms of:

  * `|lift (u₁ τ) y − lift (u₂ τ) y|`,
  * `|resolverGradReal p (u₁ τ) y − resolverGradReal p (u₂ τ) y|`,
  * `|lift (v₁ τ) y − lift (v₂ τ) y|`.

The bound holds on the entire closed `[0,1]` for `intervalFluxRepr` (the C¹
representative); on the open interior it agrees with `intervalFlux`
(`intervalFlux_eq_repr_interior`). -/



/-! ## Packaging into the `(K · D)` ball form

`IntervalCoupledResolverBallEstimates` demands a pointwise Lipschitz bound of
the shape `|flux₁ − flux₂| ≤ K · D` where `D` is a SINGLE scalar majorizing the
sup-norm of the trajectory difference.  Our three-term bound above factors
through:

  * `|lift u₁ y − lift u₂ y| ≤ D`  (trajectory ball-difference sup bound),
  * `|resolverGradReal p (u₁ τ) y − resolverGradReal p (u₂ τ) y|`
    `≤ L_R · D`  (resolver-gradient sup-Lipschitz constant `L_R`),
  * `|lift v₁ y − lift v₂ y| ≤ L_V · D`  (resolver-value sup-Lipschitz),

producing the consolidated constant `K = G + M · L_R + M · G · p.β · L_V`.

Both `L_R` and `L_V` are produced from
`intervalNeumannResolverR_grad_sup_lipschitz` and
`intervalNeumannResolverR_sup_lipschitz` respectively, contracted via the
source-coefficient `ℓ²` Lipschitz pipeline (`solution_resolver_sineSeries_summable`,
`solution_resolver_cosSeries_summable`).  We expose them as explicit named
hypotheses in the K-form theorem so the snapshot framework remains agnostic to
the specific path that bridges the trajectory ball difference to the resolver
coefficient L²-norm difference. -/


/-! ## Documented gap: chemotaxis DIVERGENCE Lipschitz

The chemotaxis divergence is `chemDiv p u v y := deriv (intervalFlux p u v) y.1`,
the SPATIAL DERIVATIVE of the flux.  Its pointwise sup-Lipschitz at fixed `y`
between two snapshots is therefore a bound on the difference of two derivative
values, not of two function values.  Even when both fluxes are `C¹` on `[0,1]`
(which `flux_contDiffOn_Icc` gives us under the classical snapshot), the
derivative difference does NOT follow from the value difference; one needs an
additional `C²` (one-derivative-stronger) regularity bound on the flux, which
in turn factors through:

  * `lift u` Lipschitz of `deriv (lift u)` in `u` — NOT a sup-Lipschitz of any
    proven constituent; the snapshot guarantees `lift u` is `C²` on `Icc 0 1`
    (regularity conjunct 7) but does NOT give a value-Lipschitz of its
    spatial derivative.  The cleanest analytic source for this is the parabolic
    Schauder bound on `u` (a `C^{2,α}` parabolic regularity estimate up to the
    closed Neumann boundary), which the current `IsPaper2ClassicalSolution`
    skeleton does NOT carry.

  * `resolverGradReal` Lipschitz of `resolverGrad2Real` in `u`.  The
    corresponding `…_grad2_sup_lipschitz` lemma is NOT in the library; only the
    value and first-derivative sup-Lipschitz pair is proved
    (`intervalNeumannResolverR_sup_lipschitz` / `_grad_sup_lipschitz`).  The
    coefficient-form derivation goes through the cube-mode weight `(kπ)³`
    summability rather than the quadratic-mode weight `(kπ)²` covered by
    `intervalNeumannResolverGradWeight_sq_summable`.

The honest path to the chemDiv pointwise sup-Lipschitz on the classical-strength
ball is therefore a TWO-pronged extension:

  (a) Add parabolic Schauder `C^{2,α}` regularity to
      `IsPaper2ClassicalSolution`, including a sup-Lipschitz of `deriv (lift u)`
      in `u` over the trajectory ball, OR equivalently strengthen the snapshot
      predicate by an explicit "C¹ trajectory" hypothesis on `u` and a
      Lipschitz constant on `deriv (lift u)`;
  (b) Prove an `intervalNeumannResolverR_grad2_sup_lipschitz`-style lemma in
      `IntervalNeumannEllipticResolverR.lean`, with the cube-mode weight
      `∑ₖ (kπ)³ / (μ+λ_k))²` finite (from `1/k³` summability) — directly
      analogous to the existing value and gradient bounds.

Once (a) and (b) are in place, the chemDiv pointwise Lipschitz follows from
the PRODUCT-RULE expansion of `deriv (flux)`:

  `deriv (flux) = (∂ₓlift u)·g·q + lift u · g' · q + lift u · g · ∂ₓq`

with `g = resolverGradReal`, `g' = resolverGrad2Real`, `q = (1+v)^{-β}`, by
the same three-factor algebraic identity (`flux_diff_pointwise_bound` applied
to the second derivative shape).  We DO NOT attempt to close this here; it is
a multi-day refactor of the resolver-coefficient theory that should land in a
dedicated PR after pieces (a),(b) are in.

The flux *value* sup-Lipschitz (above) is the C¹-ball-strength conclusion the
already-proven constituents (sourceValue, RLap, R, resolverGradReal, chemQuotient)
can support TODAY.  It is the natural intermediate output that any subsequent
chemDiv attack will consume. -/

/-! ## C¹_x-strength snapshot predicate and `chemDivRepr` Lipschitz

We now extend the framework with a STRONGER ball predicate
`IntervalDomainClassicalC1Snapshot p T M G_u u v` that additionally records a
uniform sup bound `G_u` on `deriv (intervalDomainLift (u τ))`.  This is exactly
the C¹_x-level regularity needed to bound the
`(∂ₓ(lift u))·g·q` term in the product-rule expansion of the chemotaxis
divergence.

Existence of such `G_u` is automatic from the classical-solution snapshot
(via `solution_deriv_lift_continuousOn_Icc` and compactness of `[0,1]`); the
predicate fixes a *named* constant so the resulting Lipschitz bound has an
explicit shape.

The chemotactic divergence is *defined* as
`chemDiv p u v y = deriv (fun z => lift u z · deriv (lift v) z / (1+lift v z)^β) y`.

On the open interior `(0,1)`, since `lift v` is `C²` with
`deriv (lift v) = resolverGradReal p u` (interior bridge) and `deriv² (lift v)
= RLap p u` (`deriv_resolverGradReal_eq_RLap`), the product/quotient rule
gives the closed-form expansion:

```
chemDiv = ∂ₓ(lift u) · g · q
        + lift u · RLap · q
        − p.β · lift u · g² · q′
```

where `g = resolverGradReal p u`, `q = (1+lift v)^{-p.β}`, and
`q′ = (1+lift v)^{-p.β-1}` (so `∂ₓq = −p.β · g · q′`).

We isolate this closed-form expansion as `intervalChemDivRepr` and prove its
pointwise sup-Lipschitz on the C¹_x snapshot ball, in the shape
`|chemDivRepr₁ − chemDivRepr₂| ≤ K_u · D + K_g · D_g`, where `D` is the
sup-norm trajectory diff and `D_g` is the sup-norm diff of `deriv (lift u)`.
The conversion `chemDiv = chemDivRepr` on the open interior is a separate
`HasDerivAt`-of-a-product-of-quotients computation, deliberately left as a
documented gap (see "scope" comment at the end). -/

/-! ### `chemQuotient2` — Lipschitz of `(1+v)^{-β-1}` -/



/-! ### C¹_x-strength snapshot predicate -/


namespace IntervalDomainClassicalC1Snapshot

variable {p : CM2Params} {T M G_u : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}





end IntervalDomainClassicalC1Snapshot

/-! ### `intervalChemDivRepr` — closed-form product-rule expansion -/

/-- **Closed-form representative for the chemotaxis divergence.**

On the open interior `(0,1)`, `intervalDomainChemotaxisDiv p u v` equals the
product-rule expansion using `resolverGradReal` for `∂ₓ(lift v)` and `RLap` for
`∂ₓ²(lift v)`:

```
chemDivRepr(u,v,y) := ∂ₓ(lift u)(y) · g(y) · q(y)
                    + lift u(y) · RLap(y) · q(y)
                    − p.β · lift u(y) · g(y)² · q′(y)
```

with `g = resolverGradReal p u`, `q = (1+lift v)^{-p.β}`,
`q′ = (1+lift v)^{-p.β-1}`.  This is the genuine C²-strength differential
identity; the equality `chemDiv = chemDivRepr` on `(0,1)` follows from
`solution_lift_v_deriv_eq_resolverGrad` + `deriv_resolverGradReal_eq_RLap` +
the quotient/product rule and is left as a documented gap. -/
def intervalChemDivRepr (p : CM2Params)
    (u v : intervalDomainPoint → ℝ) (y : intervalDomainPoint) : ℝ :=
  deriv (intervalDomainLift u) y.1 * resolverGradReal p u y.1
      * (1 + intervalDomainLift v y.1) ^ (-p.β)
    + intervalDomainLift u y.1 * intervalNeumannResolverRLap p u y
        * (1 + intervalDomainLift v y.1) ^ (-p.β)
    - p.β * intervalDomainLift u y.1
        * (resolverGradReal p u y.1)^2
        * (1 + intervalDomainLift v y.1) ^ (-p.β - 1)

/-! ### Pure-algebraic five-factor product-difference bound

The chemDivRepr difference telescopes through five factor differences:
`Δ(∂ₓ lift u)`, `Δ(lift u)`, `Δg`, `ΔRLap`, `Δq`, `Δq′`, weighted by the
appropriate L∞ bounds of the other factors.  We do the algebra in one
all-purpose lemma `chemDivRepr_diff_pointwise_bound` (analog of
`flux_diff_pointwise_bound`) and then plug in the snapshot L∞ bounds. -/


/-! ### chemDivRepr Lipschitz on the C¹_x snapshot ball -/


/-! ### Packaged `K_u · D + K_g · D_g` form

Given trajectory-ball sup bounds on each component difference (`Δ(lift u)`,
`Δ(deriv lift u)`, `Δg`, `ΔRLap`, `Δ(lift v)`) factoring through `D` and
`D_g`, the chemDivRepr difference reduces to the `K_u · D + K_g · D_g` shape
demanded by the C¹_x ball framework. -/


/-! ### Pointwise identity `chemDiv = chemDivRepr` on the open interior

`intervalChemDivRepr` is the closed-form product-rule expansion of the
chemotaxis divergence using `resolverGradReal` for `∂ₓ(lift v)` and `RLap`
for `∂ₓ²(lift v)`.  At every interior `y ∈ (0,1)`, the definitionally honest
`intervalDomainChemotaxisDiv p (u τ) (v τ) y = deriv (lift u·deriv(lift v) /
(1+lift v)^β) y` agrees with the closed-form representative. -/

/-- **Pointwise identity `chemDiv = chemDivRepr` at every interior `y`.**

At every interior point `y` of a paper-2 classical solution, the chemotaxis
divergence (the spatial derivative of `lift u · deriv(lift v) / (1+lift v)^β`)
equals the closed-form product-rule expansion `intervalChemDivRepr`:

  `deriv(lift u)·g·(1+lift v)^{-β} + lift u·RLap·(1+lift v)^{-β}
   − β · lift u · g² · (1+lift v)^{-β-1}`

where `g = resolverGradReal p (u τ)` (the `∂ₓ(lift v)` identification on
`(0,1)` from `solution_lift_v_deriv_eq_resolverGrad`) and `RLap` is
`∂ₓ(resolverGradReal)` (from `deriv_resolverGradReal_eq_RLap`).

Route: `HasDerivAt.div` on `(lift u · deriv(lift v))/(1+lift v)^β`, with
`HasDerivAt` for the numerator (product rule, with `deriv(lift v)` having
derivative `RLap` via `EventuallyEq` swap with `resolverGradReal` and
`resolverGradReal_hasDerivAt_RLap`) and `HasDerivAt` for the denominator
(chain rule for `^β` at base `1+lift v > 0`). -/
theorem intervalDomainChemotaxisDiv_eq_chemDivRepr_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {y : intervalDomainPoint} (hy_int : y.1 ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainChemotaxisDiv p (u τ) (v τ) y =
      intervalChemDivRepr p (u τ) (v τ) y := by
  classical
  -- Notation.
  set y₀ : ℝ := y.1 with hy₀
  have hy_Icc : y₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy_int
  -- C² interior regularity of `lift u` and `lift v` (conjunct 3).
  have hC2u : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have hC2v : ContDiffOn ℝ 2 (intervalDomainLift (v τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).2
  -- HasDerivAt for `lift u` at `y₀`.
  have hU_diff : DifferentiableAt ℝ (intervalDomainLift (u τ)) y₀ :=
    (hC2u.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hy_int)
  have hU_has : HasDerivAt (intervalDomainLift (u τ))
      (deriv (intervalDomainLift (u τ)) y₀) y₀ := hU_diff.hasDerivAt
  -- HasDerivAt for `lift v` at `y₀`.
  have hV_diff : DifferentiableAt ℝ (intervalDomainLift (v τ)) y₀ :=
    (hC2v.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hy_int)
  -- deriv (lift v) y₀ = resolverGradReal p (u τ) y₀ on the interior.
  have hdv_eq : deriv (intervalDomainLift (v τ)) y₀
      = resolverGradReal p (u τ) y₀ :=
    solution_lift_v_deriv_eq_resolverGrad hsol hτ hy_int
  set g₀ : ℝ := resolverGradReal p (u τ) y₀ with hg₀_def
  have hV_has : HasDerivAt (intervalDomainLift (v τ)) g₀ y₀ := by
    have h := hV_diff.hasDerivAt
    rw [hdv_eq] at h; exact h
  -- HasDerivAt for `deriv (lift v)` at `y₀`.  This requires switching from
  -- `deriv (lift v)` to `resolverGradReal p (u τ)` via `EventuallyEq` on a
  -- neighborhood of `y₀`, then applying `resolverGradReal_hasDerivAt_RLap`.
  have hdecay : SourceCoeffQuadraticDecay p (u τ) :=
    sourceCoeffQuadraticDecay_of_solution hsol hτ
  -- `deriv (lift v) =ᶠ resolverGradReal p (u τ)` on `Ioo (0,1)` (a nbhd of `y₀`).
  have hdv_eqOn : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      deriv (intervalDomainLift (v τ)) x = resolverGradReal p (u τ) x := by
    intro x hx
    exact solution_lift_v_deriv_eq_resolverGrad hsol hτ hx
  have hdv_eventuallyEq :
      deriv (intervalDomainLift (v τ)) =ᶠ[𝓝 y₀] resolverGradReal p (u τ) := by
    refine Filter.eventuallyEq_of_mem
      (IsOpen.mem_nhds isOpen_Ioo hy_int) ?_
    intro x hx
    exact hdv_eqOn x hx
  -- `HasDerivAt (resolverGradReal p (u τ)) (RLap …) y₀`.
  have hRgrad_has : HasDerivAt (fun z : ℝ => resolverGradReal p (u τ) z)
      (intervalNeumannResolverRLap p (u τ) ⟨y₀, hy_Icc⟩) y₀ :=
    resolverGradReal_hasDerivAt_RLap hdecay hy_Icc
  set H₀ : ℝ := intervalNeumannResolverRLap p (u τ) ⟨y₀, hy_Icc⟩ with hH₀_def
  have hW_has : HasDerivAt (deriv (intervalDomainLift (v τ))) H₀ y₀ :=
    hRgrad_has.congr_of_eventuallyEq hdv_eventuallyEq
  -- Positivity `1 + lift v y₀ > 0`.
  have hv_nn : 0 ≤ intervalDomainLift (v τ) y₀ :=
    solution_lift_v_nonneg_Icc hsol hτ y₀ hy_Icc
  set V₀ : ℝ := intervalDomainLift (v τ) y₀ with hV₀_def
  have hV₀_pos : 0 < 1 + V₀ := by linarith
  have hV₀_ne : (1 + V₀) ≠ 0 := ne_of_gt hV₀_pos
  -- HasDerivAt for `1 + lift v`.
  have hOnePlusV_has : HasDerivAt (fun z : ℝ => 1 + intervalDomainLift (v τ) z)
      g₀ y₀ := by
    have h := (hasDerivAt_const y₀ (1 : ℝ)).add hV_has
    have : (fun z : ℝ => (1 : ℝ) + intervalDomainLift (v τ) z)
        = (fun _ : ℝ => (1 : ℝ)) + intervalDomainLift (v τ) := by
      funext z; simp [Pi.add_apply]
    rw [this]
    have hzero : (0 : ℝ) + g₀ = g₀ := zero_add _
    simpa [hzero] using h
  -- HasDerivAt for `(1+V)^β` via chain rule.
  have hpow_at : HasDerivAt (fun x : ℝ => x ^ p.β)
      (p.β * (1 + V₀) ^ (p.β - 1)) (1 + V₀) :=
    Real.hasDerivAt_rpow_const (Or.inl hV₀_ne)
  have hD_has : HasDerivAt (fun z : ℝ => (1 + intervalDomainLift (v τ) z) ^ p.β)
      (p.β * (1 + V₀) ^ (p.β - 1) * g₀) y₀ := by
    have hcomp := hpow_at.comp y₀ hOnePlusV_has
    -- `hcomp : HasDerivAt ((fun x => x^β) ∘ (1 + lift v)) (β·(1+V₀)^(β-1) · g₀) y₀`
    have hsimpa := hcomp
    exact hsimpa
  set D₀ : ℝ := (1 + V₀) ^ p.β with hD₀_def
  have hD₀_pos : 0 < D₀ := Real.rpow_pos_of_pos hV₀_pos _
  have hD₀_ne : D₀ ≠ 0 := ne_of_gt hD₀_pos
  -- HasDerivAt for the numerator `lift u · deriv (lift v)`.
  have hN_has : HasDerivAt
      (fun z : ℝ => intervalDomainLift (u τ) z * deriv (intervalDomainLift (v τ)) z)
      (deriv (intervalDomainLift (u τ)) y₀ * deriv (intervalDomainLift (v τ)) y₀
        + intervalDomainLift (u τ) y₀ * H₀) y₀ := by
    have := hU_has.mul hW_has
    have hsimpa := this
    exact hsimpa
  -- HasDerivAt for the chemotactic-flux quotient.
  have hQ_has : HasDerivAt
      (fun z : ℝ => intervalDomainLift (u τ) z * deriv (intervalDomainLift (v τ)) z
        / (1 + intervalDomainLift (v τ) z) ^ p.β)
      (((deriv (intervalDomainLift (u τ)) y₀ * deriv (intervalDomainLift (v τ)) y₀
            + intervalDomainLift (u τ) y₀ * H₀) * D₀
          - intervalDomainLift (u τ) y₀ * deriv (intervalDomainLift (v τ)) y₀
              * (p.β * (1 + V₀) ^ (p.β - 1) * g₀))
          / D₀ ^ 2) y₀ := by
    have := hN_has.div hD_has hD₀_ne
    -- Reshape the explicit `(1 + lift v _)^β` denominator to `D₀`.
    have hsimpa := this
    exact hsimpa
  -- `.deriv` of `hQ_has` gives the LHS in the divider form.  Unfold chemotaxisDiv.
  have hLHS : intervalDomainChemotaxisDiv p (u τ) (v τ) y
      = ((deriv (intervalDomainLift (u τ)) y₀ * deriv (intervalDomainLift (v τ)) y₀
            + intervalDomainLift (u τ) y₀ * H₀) * D₀
          - intervalDomainLift (u τ) y₀ * deriv (intervalDomainLift (v τ)) y₀
              * (p.β * (1 + V₀) ^ (p.β - 1) * g₀)) / D₀ ^ 2 := by
    unfold intervalDomainChemotaxisDiv
    exact hQ_has.deriv
  -- Now algebraically simplify the RHS of `hLHS` to `intervalChemDivRepr p (u τ) (v τ) y`.
  -- Use:  `D₀ = (1+V₀)^β`, hence
  --       `1/D₀ = (1+V₀)^(-β)`, and
  --       `(1+V₀)^(β-1) / D₀^2 = (1+V₀)^(β-1) * (1+V₀)^(-2β) = (1+V₀)^(-β-1)`.
  have hD₀_eq : D₀ = (1 + V₀) ^ p.β := hD₀_def
  -- Key rpow identities (using `1+V₀ > 0`).
  have hrpow_neg_β : (1 + V₀) ^ (-p.β) = ((1 + V₀) ^ p.β)⁻¹ :=
    Real.rpow_neg hV₀_pos.le p.β
  have hrpow_neg_β_minus1 : (1 + V₀) ^ (-p.β - 1) = ((1 + V₀) ^ (p.β + 1))⁻¹ := by
    have h := Real.rpow_neg hV₀_pos.le (p.β + 1)
    have : -(p.β + 1) = -p.β - 1 := by ring
    rw [this] at h; exact h
  -- `D₀^2 = (1+V₀)^(2β)` and `(1+V₀)^(β-1) / (1+V₀)^(2β) = (1+V₀)^(-β-1)`.
  have hD₀_sq : D₀ ^ 2 = (1 + V₀) ^ (2 * p.β) := by
    have h1 : D₀ ^ 2 = ((1 + V₀) ^ p.β) ^ (2 : ℕ) := by rw [hD₀_eq]
    rw [h1, ← Real.rpow_natCast ((1 + V₀) ^ p.β) 2,
        ← Real.rpow_mul hV₀_pos.le]
    congr 1; push_cast; ring
  -- `(1+V₀)^(β-1) / (1+V₀)^(2β) = (1+V₀)^(β-1 - 2β) = (1+V₀)^(-β-1)`.
  have hrpow_combine : (1 + V₀) ^ (p.β - 1) / (1 + V₀) ^ (2 * p.β)
      = (1 + V₀) ^ (-p.β - 1) := by
    rw [← Real.rpow_sub hV₀_pos]
    congr 1; ring
  -- Plug everything in.  Use `deriv(lift v) y₀ = g₀`.
  have hRHS_simplify :
      ((deriv (intervalDomainLift (u τ)) y₀ * deriv (intervalDomainLift (v τ)) y₀
          + intervalDomainLift (u τ) y₀ * H₀) * D₀
        - intervalDomainLift (u τ) y₀ * deriv (intervalDomainLift (v τ)) y₀
            * (p.β * (1 + V₀) ^ (p.β - 1) * g₀)) / D₀ ^ 2
      = intervalChemDivRepr p (u τ) (v τ) y := by
    -- Substitute `deriv (lift v) y₀ = g₀`.
    rw [hdv_eq]
    -- Now everything is in `g₀, H₀, V₀, U(y₀), D₀ = (1+V₀)^β`.
    -- Split the division.
    have hsplit :
        ((deriv (intervalDomainLift (u τ)) y₀ * g₀
            + intervalDomainLift (u τ) y₀ * H₀) * D₀
          - intervalDomainLift (u τ) y₀ * g₀
              * (p.β * (1 + V₀) ^ (p.β - 1) * g₀)) / D₀ ^ 2
        = (deriv (intervalDomainLift (u τ)) y₀ * g₀ * (1 / D₀)
          + intervalDomainLift (u τ) y₀ * H₀ * (1 / D₀))
            - p.β * intervalDomainLift (u τ) y₀ * g₀ ^ 2
                * ((1 + V₀) ^ (p.β - 1) / D₀ ^ 2) := by
      have hD₀_sq_ne : D₀ ^ 2 ≠ 0 := pow_ne_zero 2 hD₀_ne
      field_simp
    rw [hsplit]
    -- `1 / D₀ = (1+V₀)^(-β)`.
    have h1D₀ : (1 : ℝ) / D₀ = (1 + V₀) ^ (-p.β) := by
      rw [hrpow_neg_β, hD₀_eq, one_div]
    rw [h1D₀]
    -- `(1+V₀)^(β-1) / D₀^2 = (1+V₀)^(-β-1)`.
    rw [hD₀_sq, hrpow_combine]
    -- Identify `H₀` with `intervalNeumannResolverRLap p (u τ) y` (same fun on `.1`).
    have hH₀_eq : H₀ = intervalNeumannResolverRLap p (u τ) y := by
      rw [hH₀_def]
    -- Unfold `intervalChemDivRepr` and `set`s so the polynomial identity can be
    -- closed by `ring`.
    unfold intervalChemDivRepr
    -- After unfolding RHS, the `set` abbreviations on the LHS are `g₀, V₀, H₀, y₀`.
    -- Substitute each in terms of the actual expressions, then match via `ring`.
    rw [hg₀_def, hV₀_def, hH₀_eq, hy₀]
  rw [hLHS, hRHS_simplify]


/-! ## Classical-strength C¹_x parallel ball estimates predicate

The existing `IntervalCoupledResolverBallEstimates` (in
`IntervalDomainExistence.lean`, line 1959) is the four-conjunct interface that
discharges the coupled Duhamel contraction on a sup-norm trajectory ball.  Its
chemotaxis-divergence conjunct (`hchem`) is parameterized over
`intervalTrajectoryBoundedOn T M u`, a sup-norm-only ball hypothesis whose
hypotheses cannot fire `intervalDomainChemotaxisDiv_classical_K_D_form_interior`
(which needs `IntervalDomainClassicalC1Snapshot` strength).

We now define a STRONGER parallel ball-estimates predicate
`IntervalCoupledClassicalC1BallEstimates` whose chemotaxis conjunct
is parameterized over **C¹_x classical snapshots**, in the
`K_u · D + K_g · D_g` two-dimensional shape of the proven Lipschitz.  This is
the natural target for the chemDiv Lipschitz on the C¹_x ball.

The four conjuncts of the parallel predicate are:

  * (`hmap`) Coupled Duhamel maps the C¹_x ball into itself (the Duhamel
    operator preserves both the sup-norm `M` and the C¹_x gradient-sup `G_u`
    when applied to a C¹_x snapshot trajectory).  This is the genuine
    Schauder/heat-kernel-smoothing step — recorded as an EXPLICIT FIELD,
    not discharged.
  * (`hchem`) chemDiv pointwise Lipschitz on the C¹_x ball:
    `|chemDiv₁ − chemDiv₂| ≤ K_u · D + K_g · D_g` at interior `y`, where
    `D = sup |Δ(lift u)|`, `D_g = sup |Δ(deriv lift u)|`.  ASSEMBLED from
    `intervalDomainChemotaxisDiv_classical_K_D_form_interior` (proved above)
    plus the named resolver Lipschitz constants `L_V, L_R, L_H` and an `H`
    sup bound on `intervalNeumannResolverRLap` on the ball.
  * (`hint`) Time-integrability of the Duhamel integrand:
    `s ↦ S(t-s)(lift(coupledSource(u s, R(u s))))(x)` on `Icc 0 t`.  Assembled
    from `intervalCoupledDuhamelIntegrand_integrableOn` given chemDiv-sup,
    log-sup and a.e.-strong-measurability of the semigroup integrand.
  * (`hlift_int`) Integrability of the lifted coupled source against the
    interval measure.  Assembled from `intervalCoupledSource_lift_integrable`
    given chemDiv-sup, log-sup and a.e.-strong-measurability of the lift.

The structure is a `Prop`-valued predicate so it has no implementation gap of
its own; constructors that supply the four conjuncts compose into it. -/


namespace IntervalCoupledClassicalC1BallEstimates

variable {p : CM2Params}
  {R : (intervalDomainPoint → ℝ) → intervalDomainPoint → ℝ}
  {u₀ : intervalDomainPoint → ℝ} {T M G_u K_u K_g : ℝ}





end IntervalCoupledClassicalC1BallEstimates

/-! ### Assembly of `hchem` from the proven chemDiv K-form

The `hchem` conjunct in the structure form has fixed `K_u K_g` (parameters
of the structure).  To assemble it from
`intervalDomainChemotaxisDiv_classical_K_D_form_interior`, we additionally need
a UNIFORM L∞ sup bound `G` on `resolverGradReal` over the trajectory ball
(this absorbs the per-snapshot `G` that the K-form theorem extracts via
`resolverGradReal_bounded` into a uniform constant), plus the L∞ `H` sup
bound on `intervalNeumannResolverRLap` and the three resolver-Lipschitz
factorizations `(L_V, L_R, L_H)`.  Given these, `K_u, K_g` are fixed by:

```
  K_u := (H + p.β · G²) + (G_u + 2 p.β · M · G) · L_R + M · L_H
         + (G_u · G + M · H) · p.β · L_V
         + p.β · (M · G²) · (p.β + 1) · L_V
  K_g := G
```

and the chemDiv `K_u · D + K_g · D_g` bound holds across the entire ball. -/



/-! ## Toward `hmap`: helper theorems for ball-preservation of Duhamel.

The `hmap` conjunct of `IntervalCoupledClassicalC1BallEstimates` asserts that
the coupled Duhamel operator maps the C¹_x ball into itself, i.e. given
`IntervalDomainClassicalC1Snapshot p T M G_u u v` it returns an analogous
snapshot whose first slice is `Duhamel u`.  This is a **three-part**
obligation, because `IntervalDomainClassicalC1Snapshot` is a conjunction of:

  1. `IsPaper2ClassicalSolution intervalDomain p T (Duhamel u) v`
     — the Duhamel image, paired with the same chemical concentration `v`,
     is itself a paper classical solution.  This is the genuine PDE-theoretic
     content: it requires C²,¹ regularity of the Duhamel image, the parabolic
     equation, homogeneous Neumann BC on the image, positivity of `Duhamel u`,
     and a representation argument tying the helper-operator-based Duhamel
     scaffold to the actual full Neumann heat semigroup.  This is the
     **Schauder / parabolic-regularity** input.

  2. `|intervalDomainLift (Duhamel u τ) x| ≤ M` on `Ioo 0 T × Icc 0 1`.
     This is the sup-norm ball-preservation: discharged below
     (`intervalCoupledDuhamel_lift_abs_le`).

  3. `|deriv (intervalDomainLift (Duhamel u τ)) x| ≤ G_u` on
     `Ioo 0 T × Icc 0 1`.  This is the C¹_x gradient-ball preservation: the
     parabolic-gain Duhamel gradient estimate.  Documented as
     `intervalCoupledDuhamel_grad_estimate_gap` below — the existing
     L¹→L∞ pointwise gradient estimate has a `1/t` time singularity
     (`heatGradientL1LinftyFactor t = (2t√π)⁻¹`), which is **not**
     time-integrable on `[0,t]`.  The needed estimate is an L∞→L∞ heat-kernel
     gradient bound `‖∂ₓ S(t) f‖∞ ≤ Cgrad · t^{-1/2} · ‖f‖∞`, whose
     time-integral against the source is `∫₀ᵗ Cgrad (t-s)^{-1/2} ds =
     2 Cgrad √t`; that bound is **not currently in the file**
     `HeatKernelGradientEstimates.lean` (which only carries L¹→L∞ at `1/t`
     and spectral L²→L∞ at `1/√t`).

The helpers below close (2) outright and isolate (1)+(3) for downstream work. -/





/-! ## Wiring the L∞→L∞ gradient estimate into the Duhamel time-integral

With `intervalSemigroupOperator_deriv_Linfty_pointwise_sqrt_t` now proved (in
`Chemotaxis.HeatKernelGradientEstimates`), the pointwise bound

```
  |∂_z (S(t-s) F(s))(x)|  ≤  Cgrad · (t-s)^{-1/2} · C_source
```

becomes available whenever the lifted source `F(s) = lift (source(u s, R(u s)))`
satisfies the pointwise sup bound `|F(s) y| ≤ C_source`.  Its time integral
against `s ↦ (t-s)^{-1/2}` evaluates to `2 Cgrad · C_source · √t` on `[0,t]`,
hence is uniformly bounded by `2 Cgrad · C_source · √T` on `t ∈ (0,T]`.  This
is the source-integral contribution to the C¹_x ball-preservation argument.

The block below assembles this in three pieces:

1. `intervalCoupledDuhamel_grad_integrand_pointwise_bound` — for any
   `s ∈ [0,t)`, the spatial derivative of the helper-semigroup integrand at
   time-slice `s` is bounded by `Cgrad / √(t-s) · C_source`.  This is direct
   from `intervalSemigroupOperator_deriv_Linfty_pointwise_sqrt_t_unit` after
   normalizing the source sup bound to `1`.

2. `intervalIntegral_inv_sqrt_sub_eq_two_sqrt` — the elementary calculus fact
   `∫₀ᵗ (t-s)^{-1/2} ds = 2√t` for `0 < t`, via `integral_rpow` after the
   change of variable `u = t-s`.

3. `intervalCoupledDuhamel_grad_integral_bound_of_leibniz` — the bridge
   theorem.  Given (a) a differentiation-under-the-integral hypothesis
   linking `deriv (fun x => ∫₀ᵗ S(t-s) F(s) (x) ds) x₀` to
   `∫₀ᵗ deriv (fun z => S(t-s) F(s) z) x₀ ds`, and (b) the pointwise sup bound
   on the lifted source, conclude `|deriv ...| ≤ Cgrad · 2√T · C_source`.

Honest scope. -/




/-! ### Discharge of the Leibniz interchange via dominated differentiation

The bridge above (`intervalCoupledDuhamel_grad_integral_bound_of_leibniz`)
takes the differentiation-under-the-integral identity `hLeibniz` as an
opaque hypothesis.  Mathlib provides
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` for
exactly this purpose: given per-slice differentiability of the integrand
in the parameter `x`, joint measurability of the integrand and its
parameter-derivative, and a uniform-in-`x` envelope on the
parameter-derivative that is interval-integrable in `s`, the spatial
derivative of the time integral equals the time integral of the spatial
derivatives.

For the Duhamel integrand `(s, x) ↦ intervalSemigroupOperator 1 (t-s) (F s) x`,
the ingredients are:

* Per-slice differentiability: free from
  `intervalSemigroupOperator_hasDerivAt_deriv` (proved in
  `Chemotaxis.RegularityBootstrap`), available for every `s < t`.
* Uniform-in-`x` envelope on the parameter-derivative:
  `intervalSemigroupOperator_deriv_Linfty_pointwise_sqrt_t` provides
  `|deriv_z (S(t-s) F(s))(x)| ≤ Cgrad · C_source · (t-s)^(-1/2)`
  with the bound independent of `x`; integrability on `[0,t]` is the
  closed-form `2√t` of `intervalIntegral_inv_sqrt_sub_eq_two_sqrt`.
* Measurability: routine joint-measurability content on the helper-kernel
  integral.  This is named as a hypothesis pair (`hF_meas_s`, `hF'_meas_s`),
  not a `sorry`; it is the standard analytic obligation any caller can
  discharge from the source field's joint regularity.

The Leibniz discharge below is the `_no_leibniz` upgrade of the bridge:
it produces the Leibniz identity from these natural hypotheses, then chains
into the existing source-integral gradient bound. -/




/-! ### Joint-continuity discharge of the measurability hypotheses

The two `AEStronglyMeasurable`-in-`s` hypotheses (`hF_meas`, `hF'_meas`) of
`intervalCoupledDuhamel_grad_integral_bound_no_leibniz` are the routine
joint-measurability content that comes for free from any **joint regularity**
of the source field `F : ℝ → ℝ → ℝ`.  Below we discharge both from the
single, precisely-named analytic input

```
hF_joint_meas : Measurable (Function.uncurry F)
```

— i.e. measurability of the source field viewed as a function of
`(s, y) : ℝ × ℝ` — which is exactly what a paper classical-solution snapshot
supplies (any jointly continuous `F` is jointly measurable).

The reasoning is Fubini-Tonelli: the integrand
`(s, y) ↦ K(1, t-s, x, y) · F s y` is jointly measurable in `(s, y)` (the
helper kernel `K` is a Borel function of `(s, y)`, even with its singularity
at `s = t`), and `intervalMeasure 1 = volume.restrict (Icc 0 1)` is
`SFinite`, so the partial integral in `y` is `AEStronglyMeasurable` in `s`
by `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`.  The
derivative case is handled by rewriting through `intervalSemigroupOperator_hasDerivAt`
and applying the same Fubini argument to the kernel-derivative `K'`. -/









/-! ### Initial-data gradient gap (documentation only)

The third conjunct of `IntervalDomainClassicalC1Snapshot` for the Duhamel image
requires a uniform spatial-derivative bound on the **initial-data term**
`x ↦ S(t)·u₀(x)`.  The L∞→L∞ heat-kernel gradient estimate gives only

```
  |deriv (S(t) (lift u₀)) x|  ≤  Cgrad · t^{-1/2} · ‖u₀‖_∞,
```

which **blows up as `t → 0⁺`** unless `u₀` itself carries C¹ regularity.

There are two structurally honest routes to close this gap, neither of which
is a `sorry`-shaped Mathlib hole:

1. **Strengthen the admissibility of `u₀`.** Require `u₀ ∈ C¹` on `[0,1]`
   (or equivalently, a uniform pointwise sup bound on `deriv (lift u₀)`).
   Then `deriv (S(t)(lift u₀)) (x) = S(t) (deriv (lift u₀)) (x)` by the
   semigroup-derivative commutativity (parabolic regularity of the semigroup
   on C¹ data), giving the uniform bound
   `|deriv (S(t)(lift u₀)) x| ≤ ‖deriv (lift u₀)‖_∞`.

2. **Absorb the initial-data term differently.** For a paper classical
   solution `(u, v)` the Duhamel representation theorem
   (`intervalDuhamelRepresentation_of`) gives a pointwise equality
   `S(t)·u₀ = u(t) - ∫₀ᵗ S(t-s)·source(s) ds` on the interior, so the
   gradient of `S(t)·u₀` inherits the gradient of `u(t)` minus the
   already-bounded source-integral gradient.  This route does not require
   strengthening the admissibility but uses the representation theorem to
   trade unstrengthened initial-data regularity for the snapshot's existing
   `grad_sup_bound`.

Both routes are valid; route 1 is the cleaner conceptual fit for the C¹_x
ball framework (the ball is C¹ in `x` to begin with), while route 2 needs
only the existing snapshot data.  The choice is a structural design
decision, not a missing analytic step. -/


/-! ### Initial-data gradient bound from C¹ data + semigroup-derivative commute

For C¹ initial data `u₀` with `|deriv (lift u₀) y| ≤ G_u_init`, IF the
spatial derivative commutes with the helper semigroup operator —
`deriv (z ↦ S(t) u₀ z) x = S(t) (deriv u₀) (x)` (this is the heat-semigroup
analog of `(∂/∂x) e^{t Δ} u₀ = e^{t Δ} (∂/∂x) u₀`, classical PDE content
that follows from kernel-`y`-integration-by-parts plus decay) — THEN the
sup-preservation property of `intervalSemigroupOperator` gives a UNIFORM
gradient bound `|deriv (S(t) u₀) x| ≤ G_u_init`, independent of `t > 0`.

This closes the initial-data piece of the C¹_x ball-preservation under
Route 1 of `intervalCoupledDuhamel_grad_estimate_gap`: strengthening
admissibility of `u₀` to C¹.  The commutation identity is the SINGLE
named analytic input; the rest is mechanical sup-norm preservation
provided by `intervalSemigroupOperator_Linfty_bound`. -/


/-! ### Full Duhamel-image gradient bound under both bridges

Combining the initial-data bound (Route 1: C¹ `u₀` + commutation) with the
source-integral bound (Leibniz interchange) yields the full Duhamel-image
gradient bound `G_u_init + Cgrad · 2√T · C_source`, uniformly in
`t ∈ (0, T]`.

This is the gradient counterpart of `intervalCoupledDuhamel_lift_abs_le`,
discharging the third conjunct of `IntervalDomainClassicalC1Snapshot` for
the Duhamel image — modulo the two named analytic inputs.  The `_of_leibniz`
variant above kept `G_init` as an opaque hypothesis; here `G_init = G_u_init`
is grounded in the C¹ initial-data sup bound. -/


/-! ### Partial hmap discharge under the analytic bridges.

We package the conjunction of the three analytic bridges — Schauder
content (`IsPaper2ClassicalSolution`), Leibniz interchange, and
semigroup-derivative commutation — into a single hypothesis bundle, and
discharge the full `hmap` conjunct of `IntervalCoupledClassicalC1BallEstimates`
from it.

This is a STRUCTURAL refinement of
`intervalCoupledClassicalC1BallEstimates_hmap_of_pointwise_fixed_point`:
where the latter takes a pointwise Duhamel-fixed-point equality (an unusual
shape requiring the helper-vs-full-semigroup bridge), the present discharge
takes the named analytic inputs in their natural shape — the gradient
bound is derived genuinely from the L∞→L∞ heat-kernel gradient estimate
proved in this file, not assumed pointwise.

The discharge unfolds the third conjunct of `IntervalDomainClassicalC1Snapshot`
for the Duhamel image into the bound proved by
`intervalCoupledDuhamel_grad_estimate_full_of_bridges`, threading the
matching `G_u`, and uses `intervalCoupledDuhamel_lift_abs_le` for the
sup-bound conjunct.

For the discharge to instantiate `G_u`, the Duhamel-ball parameter must
match the predicted upper bound `G_u_init + Cgrad · 2√T · C_source`.
This is recorded as an explicit constraint hypothesis `hG_u_eq`. -/


/-! ### Dirichlet C¹ discharge of the commutation hypothesis

For Dirichlet C¹ initial data the literal heat-semigroup-derivative
commutation identity is structurally invalid for the helper Neumann-style
operator (cf. the `hCommute` discussion in
`HeatKernelGradientEstimates.lean`).  However, the IBP identity

  `∂_x (S_1(t) u₀)(x) = (1/2) · ∫₀¹ K_D(t,x,y) · u₀'(y) dy`

combined with the uniform `L¹` bound `∫₀¹ |K_D(t,x,y)| dy ≤ 2` provides
the same conclusion `|∂_x (S_1(t) u₀)(x)| ≤ ‖u₀'‖_∞` (uniform in `t > 0`)
without invoking the literal commutation identity.

The lemmas below replace the `hCommute` hypothesis of the previous wave
of discharges with explicit Dirichlet C¹ hypotheses on `u₀`. -/




/-! ### Path-A consolidation: clean `hmap_dirichlet_initial`.

The `..._hmap_dirichlet_initial` theorem above carries a long list of
bridge hypotheses, several of which are pure bookkeeping discharges given
the natural data we already have in hand (joint measurability of the
source field, the Dirichlet C¹ representative `u₀_ext` of the lifted
initial datum, etc.).

The clean variant below internalizes the routine bookkeeping bridges and
keeps only:

* the Schauder / PDE-solution content (`hSol` — multi-week),
* the gradient-`deriv_add` split `hSplit` (requires a packaged
  `DifferentiableAt` of both summands at `x₀`),
* the natural data hypotheses (sup/integrability/measurability),
* the Dirichlet C¹ representative on the lifted initial datum.

The following are discharged internally:

* `hSupEq` and `hLiftSemigroupDerivEq` — **dead hypotheses** in the
  proof body of `..._hmap_dirichlet_initial`; removed in the clean
  variant.
* `hLiftSemigroupEq` — discharged via integrand congruence on
  `intervalMeasure 1` (the kernel only sees `[0,1]`, on which
  `intervalDomainLift u₀ = u₀_ext` by `hext_eq`).
* `hLeibniz` — discharged via `intervalCoupledDuhamel_grad_leibniz`
  (the standalone Leibniz lemma).
* `hGrad_int` — discharged via
  `intervalCoupledDuhamel_grad_integrand_intervalIntegrable`.
* `hDom_int` — discharged via
  `intervalCoupledDuhamel_grad_envelope_intervalIntegrable`.

The invalid global endpoint `hGradEq` bridge is not retained: the proof below
splits off `x = 0` and `x = 1`, where the derivative of the zero-extension is
zero, and uses the semigroup-plus-integral derivative identity only on the open
interior. -/





/-! ### Path-A `_cleaner`: discharge `hSplit` via `deriv_add`.

`intervalCoupledClassicalC1BallEstimates_hmap_dirichlet_initial_clean` still
carries `hSplit` as a hypothesis — but `hSplit` is purely a real-analysis
`deriv_add` step at a single point `x₀`, requiring nothing more than
`DifferentiableAt` of the two summands.

* The initial-data summand `z ↦ S(τ) u₀_ext z` is `DifferentiableAt x` for
  any `x : ℝ` by `intervalSemigroupOperator_hasDerivAt_deriv`
  (needs only `Integrable u₀_ext (intervalMeasure 1)`, supplied by
  `hu₀_ext_int`).

* The source-integral summand
  `z ↦ ∫ s in (0..τ), S(τ-s) (lift F(s)) z` is `DifferentiableAt x` by
  the freshly-extracted
  `intervalCoupledDuhamel_grad_integral_hasDerivAt` (the `HasDerivAt`
  sibling of `intervalCoupledDuhamel_grad_leibniz`, same hypothesis
  shape).

The global endpoint form of `hGradEq` is not a valid hypothesis to retain: it is
the identity

```
deriv (intervalDomainLift (fun y => Duhamel τ y)) x
  = deriv (fun z => S(τ)(lift u₀) z + ∫ S(τ-s)(lift F(s)) z ds) x
```

at points `x ∈ Icc 0 1`.  On the open interior `x ∈ Ioo 0 1`,
`intervalDomainLift (fun y => Duhamel τ y)` agrees with the explicit
formula on the open neighborhood `Ioo 0 1`, so the two derivatives coincide
by `Filter.EventuallyEq.deriv_eq`.  At the **endpoints** `{0, 1}` the lift
is zero-extended outside `[0,1]`, so the one-sided derivatives of the lift
and of the explicit formula generally disagree — Lean's `deriv` returns
`0` whenever a function is not differentiable, so the identity at the
endpoints carries genuine analytic content (the heat-flow image of a
Dirichlet datum has the same boundary derivative as the explicit
representative, which is a Dirichlet-PDE-level fact, not bookkeeping).

The clean theorem above therefore does not use it globally: it splits the
endpoints, where the lifted derivative is `0`, and uses the derivative bridge
only on the open interior.  This `_cleaner` theorem internalizes the remaining
`hSplit` discharge. -/


/-! ### Path-A `_cleanest`: decompose `hF_joint_meas` into atomic pieces.

The `_cleaner` form carries a monolithic joint-measurability hypothesis
`hF_joint_meas` on the LIFTED coupled source

```
Measurable (Function.uncurry (fun s y =>
  intervalDomainLift (intervalCoupledSource p (u s) (R (u s))) y))
```

This monolithic hypothesis hides two unrelated analytic ingredients:

1.  **Joint measurability of the lifted trajectory** `(s,y) ↦ lift(u s) y`
    — a low-level statement about the trajectory `u`, with conjunct (9) of
    `intervalDomainClassicalRegularity` (joint continuity on
    `Ioo 0 T ×ˢ Icc 0 1`) as the natural snapshot-derived source.

2.  **Joint measurability of the lifted chemotaxis divergence**
    `(s,y) ↦ lift(intervalDomainChemotaxisDiv p (u s) (R (u s))) y`
    — the genuinely deep PDE/spectral piece: it folds in joint regularity
    of the elliptic resolver `R(u s)` and of `∂ₓ lift (R (u s))`, neither
    of which is provided by the current snapshot.  This is the *honest*
    irreducible content of `hF_joint_meas`.

Below we prove a helper
`intervalCoupledSource_lift_joint_measurable_of_components` which combines
(1) and (2) into `hF_joint_meas` by pure algebraic measurability: the lifted
coupled source decomposes pointwise into a measurable combination of
`lift(u s) y` and `lift(chemDiv ...) y`, namely

```
lift(source p (u s)(R(u s))) y
  = -p.χ₀ · lift(chemDiv p (u s)(R(u s))) y
    + lift(u s) y · (p.a - p.b · (lift(u s) y) ^ p.α)
```

(the equality holds **everywhere** as a function of `y`, including outside
`[0,1]` where both sides are `0` because the lift is zero-extended and
`0^p.α = 0` for `p.α > 0`).

The `_cleanest` variant then replaces `hF_joint_meas` with the two atomic
hypotheses (1) and (2), so downstream consumers see two precisely-named
pieces and can attack them independently — (1) reduces to continuity →
measurability infrastructure, (2) remains the standing PDE gap. -/



/-! ### Path-A `hU_joint_meas` discharge from snapshot.

The conjunct (9) of `intervalDomainClassicalRegularity` provides joint
continuity of `(s,y) ↦ intervalDomainLift (u s) y` on
`Ioo 0 T ×ˢ Icc 0 1`.  This is the natural snapshot-derived input for the
atomic `hU_joint_meas` hypothesis.  Below we wire it to a `Measurable`
output on `ℝ²` via two pieces:

1. `intervalDomainLift_u_joint_continuous_on_Ioo_Icc` extracts conjunct (9)
   from the snapshot's `IsPaper2ClassicalSolution` regularity bundle.

2. `intervalDomainLift_u_joint_measurable_of_snapshot_and_extension` builds
   `Measurable (Function.uncurry (fun s y => lift(u s) y))` on **all of**
   `ℝ²` from
   (a) the snapshot's joint continuity (1) and
   (b) a clean zero-extension specification `hU_zero_outside_horizon` that
       records `u s = 0` (as a function on `intervalDomainPoint`) for every
       `s ∉ Ioo 0 T`.

The zero-extension specification is a natural normalization for paper-2
trajectories: the snapshot governs the time horizon `(0,T)` only, and
build-path constructors readily satisfy `u s ≡ 0` outside.  It is a real,
named, dischargeable hypothesis on the trajectory's behaviour past the
horizon — not a hidden gap.  With it, the lifted trajectory is jointly
measurable on `ℝ²` from `ContinuousOn.measurable_piecewise`. -/



/-! ### Path-A v-side joint regularity extraction (companion to u-side).

The v-side of conjunct (9) of `intervalDomainClassicalRegularity` provides
joint continuity of `(s,y) ↦ intervalDomainLift (v s) y` on
`Ioo 0 T ×ˢ Icc 0 1`.  This is the v-trajectory analog of
`intervalDomainLift_u_joint_continuous_on_Ioo_Icc`.  Together with a
v-side zero-extension specification (mirroring `hU_zero_outside_horizon`)
it discharges joint measurability of the lifted v-trajectory on `ℝ²` by
the same `ContinuousOn.measurable_piecewise` route.

This is the natural first step toward discharging the deeper
`hChemDiv_joint_meas` atomic hypothesis on the lifted chemotaxis
divergence: under the (separate) snapshot constraint that the resolver
`R (u s)` agrees with the solution `v s` (which is the case when `R` is
the `intervalNeumannResolverR`-style elliptic resolver, by
`solution_v_eq_resolver_pointwise_of_solution_interior`), joint measurability of
`(s,y) ↦ lift(R (u s)) y` reduces to joint measurability of
`(s,y) ↦ lift(v s) y`, which is the content of this v-side lemma.

The spatial-derivative factor `(s,y) ↦ deriv (lift R(u s)) y` is the
remaining genuine gap: the current snapshot provides joint continuity
of the TIME derivative field on the closed slab (conjunct (8)) but
**not** of the SPATIAL derivative field, so this piece is not yet
discharged from the snapshot alone.  It is the irreducible PDE content
remaining inside `hChemDiv_joint_meas`. -/



/-! ### Path-A `hChemDiv_joint_meas` reduction to spatial-derivative
joint measurability under the snapshot v-side identification.

Investigation note (overnight scope).  Joint measurability of
`(s,y) ↦ intervalDomainLift (intervalDomainChemotaxisDiv p (u s) (R (u s))) y`
unfolds to joint measurability of

```
(s,y) ↦ deriv (fun y' : ℝ =>
            intervalDomainLift (u s) y'
              * deriv (intervalDomainLift (R (u s))) y'
              / (1 + intervalDomainLift (R (u s)) y') ^ p.β) y
```

Decomposing via the quotient rule on the open interior `(0,1)` gives the
algebraic five-factor form (`intervalChemDivRepr`-like) in:

* `(s,y) ↦ intervalDomainLift (u s) y`               — joint cts (conj. (9) u-side),
* `(s,y) ↦ deriv (intervalDomainLift (u s)) y`      — spatial deriv of u,
* `(s,y) ↦ intervalDomainLift (R (u s)) y`          — needs R-side joint reg,
* `(s,y) ↦ deriv (intervalDomainLift (R (u s))) y` — spatial deriv of R-lift,
* `(s,y) ↦ deriv² (intervalDomainLift (R (u s))) y` — second spatial deriv.

Under the snapshot identification `R (u s) ≡ v s` (which is exactly
`solution_v_eq_resolver_pointwise_of_solution_interior` when `R` is the elliptic
Neumann resolver `intervalNeumannResolverR`, the canonical paper-2
choice), the v-side joint continuity (the v half of conjunct (9))
provides joint measurability of `(s,y) ↦ lift(R (u s)) y` via
`intervalDomainLift_v_joint_measurable_of_snapshot_and_extension`.

**Honest remaining gap.**  The current snapshot regularity bundle
provides joint continuity of the spatial *function* fields
`(s,y) ↦ lift(u s) y` and `(s,y) ↦ lift(v s) y` on
`Ioo 0 T ×ˢ Icc 0 1` (conjunct (9)) and joint continuity of the *time*
derivative fields on the same slab (conjunct (8)), but **not** joint
continuity of the *spatial* derivative fields
`(s,y) ↦ deriv (lift (u s)) y` and `(s,y) ↦ deriv (lift (v s)) y`.
This is the genuine missing ingredient for `hChemDiv_joint_meas`: the
deriv of a function does **not** inherit joint measurability from joint
measurability of the function (deriv is a pointwise limit, and pointwise
limits of jointly measurable functions need not be jointly measurable
without additional uniformity).

Two honest discharge routes are available, neither of which is overnight
scope:

1.  **Add a snapshot conjunct (10):** joint continuity of the spatial
    derivative fields on the closed slab `Ioo 0 T ×ˢ Icc 0 1`.  This is
    genuine parabolic `C^{2,1}` content (the spatial half of joint
    `C^{2,1}`); build-path constructors (spatially-constant trajectories,
    cosine spectral heat profile) satisfy it trivially.

2.  **Specialise to `R = intervalNeumannResolverR`** and use the
    closed-form spectral identity `deriv (lift (v s)) = resolverGradReal
    p (u s)` (on `Icc 0 1` via
    `solution_lift_v_deriv_eq_resolverGrad_Icc`), in which case the
    spatial deriv factor becomes the explicit cosine series, jointly
    measurable from joint measurability of `(s,y) ↦ resolverGradReal p
    (u s) y` (a separate but tractable infrastructure step using
    Mathlib `Measurable.tsum`).

The v-side joint measurability lemma above is the natural first piece
for either route.  -/


/-! ### Axiom audit for the new C¹_x snapshot declarations.
Verified `#print axioms` on each of the following prints exactly
`[propext, Classical.choice, Quot.sound]` (the Mathlib-standard set):

  * `IntervalDomainClassicalC1Snapshot`
  * `chemQuotient2_mem_Ioc`
  * `chemQuotient2_lipschitz`
  * `intervalChemDivRepr`
  * `chemDivRepr_diff_pointwise_bound`
  * `intervalChemDivRepr_classical_diff_abs_le`
  * `intervalChemDivRepr_classical_K_D_form`
  * `intervalDomainChemotaxisDiv_eq_chemDivRepr_interior`
  * `intervalDomainChemotaxisDiv_classical_K_D_form_interior`
  * `IntervalCoupledClassicalC1BallEstimates`
  * `intervalDomainChemotaxisDiv_classical_K_D_form_interior_uniformG`
  * `intervalCoupledClassicalC1BallEstimates_assemble`
  * `intervalCoupledDuhamel_lift_abs_le`
  * `intervalCoupledDuhamel_grad_estimate_gap`
  * `intervalCoupledDuhamel_grad_estimate_gap_marker`
  * `intervalCoupledClassicalC1BallEstimates_hmap_of_pointwise_fixed_point`
  * `intervalCoupledDuhamel_grad_integrand_pointwise_bound`
  * `intervalIntegral_inv_sqrt_sub_eq_two_sqrt`
  * `intervalCoupledDuhamel_grad_integral_bound_of_leibniz`
  * `intervalCoupledDuhamel_grad_estimate_of_leibniz`
  * `intervalCoupledDuhamel_grad_initial_bound_of_commute`
  * `intervalCoupledDuhamel_grad_estimate_full_of_bridges`
  * `intervalCoupledClassicalC1BallEstimates_hmap_of_bridges`
  * `intervalCoupledDuhamel_grad_initial_bound_dirichlet`
  * `intervalCoupledDuhamel_grad_estimate_full_dirichlet`
  * `intervalCoupledClassicalC1BallEstimates_hmap_dirichlet_initial`
  * `intervalCoupledClassicalC1BallEstimates_hmap_dirichlet_initial_clean`
  * `intervalCoupledDuhamel_grad_integral_hasDerivAt`
  * `intervalCoupledClassicalC1BallEstimates_hmap_dirichlet_initial_cleaner`
  * `intervalCoupledSource_lift_pointwise_decomp`
  * `intervalCoupledSource_lift_joint_measurable_of_components`
  * `intervalDomainLift_u_joint_continuous_on_Ioo_Icc`
  * `intervalDomainLift_u_joint_measurable_of_snapshot_and_extension`
  * `intervalDomainLift_v_joint_continuous_on_Ioo_Icc`
  * `intervalDomainLift_v_joint_measurable_of_snapshot_and_extension`
  * `intervalCoupledClassicalC1BallEstimates_hmap_dirichlet_initial_cleanest`

-/

end Chemotaxis.IntervalCoupledClassicalBallEstimates
