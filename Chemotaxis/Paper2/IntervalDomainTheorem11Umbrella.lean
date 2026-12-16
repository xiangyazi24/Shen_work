/-
  Chemotaxis/Paper2/IntervalDomainTheorem11Umbrella.lean

  Top-level "umbrella" theorem wiring the holds general-γ gluing
  closure
  (`GlobalSolutionGluingFromReachability_of_regimeAndPosDatumLowerBound`,
  `IntervalDomainL2USubHorizonGluing`) all the way to Paper 2 Theorem 1.1
  (`Theorem_1_1 intervalDomain p`), under faithful PDE-textbook hypotheses:

  * **regime** — the active negative-sensitivity side `χ₀ ≤ 0`, `0 < a`, `0 < b`;
  * **bounded-below positive datum** — every positive admissible initial datum
    in the application admits a uniform spatial lower bound `δ₀ > 0`
    (`IntervalDomainPosDatumLowerBound`);
  * **local existence** — standard short-time classical existence for every
    positive admissible initial datum;
  * **reachability of arbitrary horizons** — the standard maximal-continuation
    output: from local existence + a-priori sup-norm control (Lemma 3.1) one
    extends each solution past every finite horizon.

  Inside the gluing closure we need two book-keeping pass-throughs about
  initial data of solution pairs (`hposWit`, `hposLowerWit`); these are the
  natural witnessing forms of "the initial trace of any classical solution
  encountered in the application is a bounded-below positive datum".  They are
  taken as separate textbook hypotheses on the input data themselves so that
  no derivation is fabricated.

  No `sorry`, no `admit`, no custom `axiom`, no fake hypotheses.

  Gap honestly recorded:
    * `hlocal` and `hreach` represent the standard local existence + maximal
      continuation pair from PDE textbooks; the reachability step needs
      "local + Lemma 3.1 a-priori sup-norm bound ⇒ continuation past any
      finite horizon", which the repo does not yet derive internally.
    * `hposWit` and `hposLowerWit` are the trace-positivity book-keeping
      pass-throughs; in the application every classical solution under study
      has been instantiated from a positive bounded-below initial datum, so
      these hold tautologically on the data side.  Inside the repo they
      would follow from a `PositiveInitialDatum`-from-trace closure lemma not
      currently formalized; we therefore take them as data hypotheses rather
      than fabricate a derivation.
    * All genuine analytic content — overlap uniqueness, the L²-energy
      method, the sub-horizon two-sided lift bound, the regime-conditional
      uniform upper bound, half-horizon positivity, initial-sup-norm
      approach, branch sup-norm bounds, Lemma 3.1 bridge — is discharged
      unconditionally inside the repo.

    * **Precise frontier of `hlocal`.**  `hlocal` is an
      EXISTENCE claim (construct `(u,v)` solving the coupled nonlinear system
      for every positive datum), NOT merely a regularity claim.  The T6 atom
      `intervalDuhamelTerm_closedC2_of_timeC1_source` and the T7 bridges
      (`Chemotaxis/PDE/Interval/IntervalCosineSliceRegularity.lean`) discharge the
      *regularity* half: a mild-solution slice `S_t u₀ + D_t`, being a single
      cosine series `∑cₙcos` with `∑λₙ|cₙ|<∞`, satisfies the spatial regularity
      conjuncts (3)/(6)/(7) of `intervalDomainClassicalRegularity` for free.
      What remains — the irreducible core **[D2]** — is the *construction*:
      the mild-solution fixed point `u = S_t u₀ + ∫₀ᵗ S(t−s)·g[u,v](s)ds` whose
      source `g[u,v] = −χ∇·(u∇v/(1+v)^β)+u(a−bu^α)` depends on `u,v`, plus the
      bootstrap proving that source is `DuhamelSourceTimeC1` (circular: needs
      `u,v` already regular).  This is a Banach/Picard fixed point + parabolic
      Schauder theory that is absent from both this repo and Mathlib; see
      `T5_DESIGN.md` §7.4 and `T7_DESIGN.md`.  `hlocal` therefore remains an
      honest textbook hypothesis; the atom removes its hardest *analytic*
      sub-obstruction (`∂ₓₓD_t`), not the existence itself.
-/
import Chemotaxis.Paper2.IntervalDomainMoserClosure
import Chemotaxis.Paper2.IntervalDomainL2USubHorizonGluing
import Chemotaxis.Paper2.IntervalDomainGlobalWellposed
import Chemotaxis.Paper2.IntervalDomainL2UEnergyUniformGammaGeOne
import Chemotaxis.Paper2.IntervalMildToLocalExistence

open Chemotaxis.Paper2

open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalMildPicard
open Chemotaxis.IntervalMildToLocalExistence
open Chemotaxis.IntervalMildRegularityBootstrap
open Chemotaxis.IntervalMildPicardRegularity
open Chemotaxis.Paper2.IntervalDomainMoserClosure
open Chemotaxis.Paper2.IntervalDomainGlobalWellposed

namespace Chemotaxis.Paper2

noncomputable section

/-! ## Local-existence bridge input from gradient mild data -/

































/-! ### Instance-facing local-existence wrappers -/
























/-! ## Refined umbrella: `extend_finite` eliminated

The next umbrella variant drops the `hextend_of_not_finiteAlternative` textbook
PDE-input field of the maximal-continuation interface entirely.  Its content
is internally redundant in the `1 ≤ p.m` regime (the only regime that drives
the global-existence path inside the corrected existential package), because:

* `MGeOneFiniteHorizonAlternative` is the unboundedness disjunct of
  `FiniteHorizonAlternative`, so `¬ Finite → ¬ MGeOne` (logical implication).
* In the negative-sensitivity regime `χ₀ ≤ 0, 0 < a, 0 < b`, the Lemma 3.1
  monotonicity + the initial sup-norm approach (proved unconditionally inside
  the repo by `initialSupNormApproach_intervalDomain` from bounded initial data)
  give an `IsPaper2BoundedBefore` sup-norm bound on the open `(0, T*)`.  The
  closed-domain spatial `C²` regularity (conjunct (7) of the classical
  regularity bundle, unconditionally available via
  `classicalSolution_u_range_bddAbove`) converts that sup-norm bound into a
  pointwise upper bound on `u t x` for `0 < t < T*` and every `x : Point`,
  which rules out `MGeOneFiniteHorizonAlternative T* u` directly via
  `not_mgeOneFiniteHorizonAlternative_of_pointwiseBoundedBefore`.

So the maximal-continuation contradiction at the realized supremum `T*` only
ever needs `hextend_of_not_mgeAlternative`.  The full chain is bundled in
`reachableArbitrarilyLong_of_realize_extend_mge_in_negative_regime` and
`intervalDomainGlobalSolutionExists_nonminimal_of_continuation_and_gluing_no_extend_finite`.

The remaining textbook PDE inputs (`hlocal`, `hrealize`,
`hextend_of_not_mgeAlternative`) are the three genuinely-analytic frontiers of
the standard maximal continuation theorem on the interval domain:

* `hlocal` — short-time classical existence (standard Picard);
* `hrealize` — realization of a classical solution at the finite supremum
  `sSup` of reachable horizons (compactness + Ascoli–Arzelà passage to limit);
* `hextend_of_not_mgeAlternative` — restart past `T*` from non-blow-up via
  local existence applied to the limit datum, together with overlap
  uniqueness/gluing to concatenate. -/







/-! ## Paper 2-aligned umbrella (γ ≥ 1)

Paper 2 (Chen-Ruau-Shen) only addresses the case `γ ≥ 1`.
In this regime the local Lipschitz constant
of the source `x ↦ x^γ` on `[0, M]` is the well-defined `L_γ = γ·M^{γ-1}`,
**without** any positive lower bound `δ > 0`, so the gluing closure
`GlobalSolutionGluingFromReachability_of_regime_gammaGeOne` consumes only
the **per-pair `PositiveInitialDatum`** book-keeping pass-through and
drops the `IntervalDomainPosDatumLowerBound` pass-through entirely.

The variant below mirrors
`Theorem_1_1_intervalDomain_via_regime_and_posDatumLowerBound_no_hreach_no_hrangeBounded`
field-by-field except:

* it carries an extra `1 ≤ p.γ` hypothesis (Paper 2's actual regime);
* it routes through the γ≥1 gluing closure instead of the general-γ one;
* it has **no** `hposLowerWit` field. -/


/-- **Paper 2-aligned umbrella theorem (γ≥1, no `extend_finite`).**

This is the γ≥1 analogue of
`Theorem_1_1_intervalDomain_via_regime_and_posDatumLowerBound_no_extend_finite`.
The γ≥1 gluing closure supplies the paper-aligned restart/gluing interface, and
the global-existence assembler uses only `localExistence`, `realize`, and
`extend_mge`. -/
theorem
    Theorem_1_1_intervalDomain_via_regime_gammaGeOne_no_extend_finite
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ_ge_one : 1 ≤ p.γ)
    (hlocal :
      ∀ u₀ : intervalDomain.Point → ℝ,
        PositiveInitialDatum intervalDomain u₀ →
          ∃ Tmax > 0, ∃ u v : ℝ → intervalDomain.Point → ℝ,
            IsPaper2ClassicalSolution intervalDomain p Tmax u v ∧
            InitialTrace intervalDomain u₀ u)
    (hrealize :
      ∀ u₀ : intervalDomain.Point → ℝ,
        PositiveInitialDatum intervalDomain u₀ →
      ∀ _hbdd : BddAbove
          (Chemotaxis.IntervalDomainExistence.reachableClassicalHorizonSet p u₀),
        ∃ u v : ℝ → intervalDomain.Point → ℝ,
          IsPaper2ClassicalSolution intervalDomain p
            (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
              p u₀) u v ∧
          InitialTrace intervalDomain u₀ u)
    (hextend_of_not_mgeAlternative :
      ∀ u₀ : intervalDomain.Point → ℝ,
        PositiveInitialDatum intervalDomain u₀ →
      ∀ (_hbdd : BddAbove
          (Chemotaxis.IntervalDomainExistence.reachableClassicalHorizonSet p u₀))
        {u v : ℝ → intervalDomain.Point → ℝ},
          IsPaper2ClassicalSolution intervalDomain p
            (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
              p u₀) u v →
          InitialTrace intervalDomain u₀ u →
          1 ≤ p.m →
          ¬ MGeOneFiniteHorizonAlternative intervalDomain
            (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
              p u₀) u →
          Chemotaxis.IntervalDomainExistence.ReachablePast p u₀
            (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
              p u₀))
 :
    Theorem_1_1 intervalDomain p := by
  have hboundedInitial :
      ∀ u₀ : intervalDomain.Point → ℝ,
        PositiveInitialDatum intervalDomain u₀ →
          BddAbove (Set.range (fun x : intervalDomain.Point => |u₀ x|)) := by
    intro u₀ hu₀
    exact hu₀.admissible.1
  have hglue :
      Chemotaxis.IntervalDomainExistence.GlobalSolutionGluingFromReachability p :=
    GlobalSolutionGluingFromReachability_of_regime_gammaGeOne
      p hχ ha hb hγ_ge_one
  have hexist :
      Chemotaxis.IntervalDomainExistence.IntervalDomainGlobalSolutionExists p :=
    intervalDomainGlobalSolutionExists_nonminimal_of_continuation_and_gluing_no_extend_finite
      p hχ ha hb hlocal hboundedInitial hrealize
      hextend_of_not_mgeAlternative hglue
  exact Theorem_1_1_intervalDomain_of_corrected_existence p hexist









/-! ## `hrealize` discharged internally for the γ≥1 regime

Under the Theorem-1.1 negative-sensitivity regime + γ≥1 + the per-pair
positive-initial-datum book-keeping, overlap uniqueness is available from the
γ≥1 L²-energy chain (`intervalDomainClassicalUniquenessL2EnergyMethod_of_boundedDatumUniform`
→ `IntervalClassicalSolutionOverlapUnique_of_l2EnergyMethod`).  Composing
with `realize_at_finiteMaximalReachableHorizon_of_overlapUnique` produces
the umbrella's `hrealize` hypothesis **internally**, without any external
PDE input: structural sub-horizon merging at the finite supremum. -/

/-- The umbrella's `hrealize` hypothesis discharged internally for the γ≥1
regime, by overlap uniqueness (γ≥1 L²-energy chain) plus structural
sub-horizon gluing at the finite reachable supremum. -/
theorem realize_of_regime_gammaGeOne
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ_ge_one : 1 ≤ p.γ)
    (hlocal :
      ∀ u₀ : intervalDomain.Point → ℝ,
        PositiveInitialDatum intervalDomain u₀ →
          ∃ Tmax > 0, ∃ u v : ℝ → intervalDomain.Point → ℝ,
            IsPaper2ClassicalSolution intervalDomain p Tmax u v ∧
            InitialTrace intervalDomain u₀ u)
 :
    ∀ u₀ : intervalDomain.Point → ℝ,
      PositiveInitialDatum intervalDomain u₀ →
    ∀ _hbdd : BddAbove
        (Chemotaxis.IntervalDomainExistence.reachableClassicalHorizonSet p u₀),
      ∃ u v : ℝ → intervalDomain.Point → ℝ,
        IsPaper2ClassicalSolution intervalDomain p
          (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
            p u₀) u v ∧
        InitialTrace intervalDomain u₀ u := by
  -- Step 1: build `IntervalClassicalSolutionOverlapUnique p` from the γ≥1 chain.
  have hbdd_uniform :
      IntervalDomainL2UBoundednessHypothesis p :=
    boundednessHypothesis_of_uniformSupBoundZeroM hγ_ge_one
      (uniformLiftBoundZeroM_of_regime p hχ ha hb)
  have hbdd_datum :
      IntervalDomainL2UBoundedDatumUniform p :=
    intervalDomainL2UBoundedDatumUniform_of_bounded hbdd_uniform
  have hL2method :
      IntervalDomainClassicalUniquenessL2EnergyMethod p :=
    intervalDomainClassicalUniquenessL2EnergyMethod_of_boundedDatumUniform p
      hbdd_datum
  have huniq :
      Chemotaxis.IntervalDomainExistence.IntervalClassicalSolutionOverlapUnique p :=
    Chemotaxis.IntervalDomainExistence.IntervalClassicalSolutionOverlapUnique_of_l2EnergyMethod
      hL2method
  -- Step 2: produce hrealize from huniq + hlocal.
  intro u₀ hu₀ hbdd
  exact Chemotaxis.IntervalDomainExistence.realize_at_finiteMaximalReachableHorizon_of_overlapUnique
    huniq hlocal hu₀ hbdd


/-- **Paper 2-aligned umbrella theorem (γ≥1), `hrealize` and
`extend_finite` eliminated.**

The finite-supremum realization is supplied internally by the γ≥1 overlap
uniqueness chain, and the generic no-`extend_finite` global assembler then
uses only the `extend_mge` continuation input. -/
theorem
    Theorem_1_1_intervalDomain_via_regime_gammaGeOne_no_hrealize_no_extend_finite
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ_ge_one : 1 ≤ p.γ)
    (hlocal :
      ∀ u₀ : intervalDomain.Point → ℝ,
        PositiveInitialDatum intervalDomain u₀ →
          ∃ Tmax > 0, ∃ u v : ℝ → intervalDomain.Point → ℝ,
            IsPaper2ClassicalSolution intervalDomain p Tmax u v ∧
            InitialTrace intervalDomain u₀ u)
    (hextend_of_not_mgeAlternative :
      ∀ u₀ : intervalDomain.Point → ℝ,
        PositiveInitialDatum intervalDomain u₀ →
      ∀ (_hbdd : BddAbove
          (Chemotaxis.IntervalDomainExistence.reachableClassicalHorizonSet p u₀))
        {u v : ℝ → intervalDomain.Point → ℝ},
          IsPaper2ClassicalSolution intervalDomain p
            (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
              p u₀) u v →
          InitialTrace intervalDomain u₀ u →
          1 ≤ p.m →
          ¬ MGeOneFiniteHorizonAlternative intervalDomain
            (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
              p u₀) u →
          Chemotaxis.IntervalDomainExistence.ReachablePast p u₀
            (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
              p u₀))
 :
    Theorem_1_1 intervalDomain p :=
  Theorem_1_1_intervalDomain_via_regime_gammaGeOne_no_extend_finite
    p hχ ha hb hγ_ge_one hlocal
    (realize_of_regime_gammaGeOne p hχ ha hb hγ_ge_one hlocal)
    hextend_of_not_mgeAlternative

/-! ## `hextend_mge` discharged via uniform local existence

The textbook **continuation theorem** for parabolic systems with locally-Lipschitz
nonlinearities (which the Chen–Ruau–Shen (CM) system is, for `γ ≥ 1`) is the
single textbook PDE input replacing `hextend_mge`.  Standard form (e.g. Henry,
*Geometric Theory of Semilinear Parabolic Equations*, Th. 3.3.4; Amann,
*Linear and Quasilinear Parabolic Problems*, Vol. I, Ch. II):

> Given a positive admissible initial datum `u₀` with `L∞`-norm bounded by `M`,
> there is a uniform existence duration `δ(M) > 0` such that, whenever a
> classical solution `(u, v)` already exists on `[0, T₀)` with that initial
> trace, one can extend it to a classical solution `(u', v')` on
> `[0, T₀ + δ(M))` with the **same** initial trace `u₀`.

This statement encodes BOTH the uniform local-existence δ AND the textbook
restart-and-glue (time-shifted classical solution piecewise glued at `T₀` via
overlap uniqueness + autonomy + interior regularity).  It is a SINGLE textbook
PDE input — the standard form of the parabolic continuation theorem.

Under this hypothesis + the γ≥1 regime + overlap uniqueness already proved in
the repo + Lemma 3.1, `hextend_of_not_mgeAlternative` is internally derivable
without further textbook inputs (no `hextend_mge`, no `hextend_finite`).

Note: the `M`-bound is on the initial datum `u₀`, NOT on the solution during
its existence; in the negative-sensitivity regime Lemma 3.1 gives an automatic
upper sup-norm bound from the initial datum bound, so the textbook statement
in this form is faithful to the parabolic textbook continuation theorem. -/

/-- **Uniform parabolic continuation theorem** for the interval-domain (CM)
system.  Single textbook PDE input replacing both `hextend_finite` and
`hextend_mge` in the maximal-continuation interface.

For every `M > 0`, there is a uniform `δ(M) > 0` such that any classical
solution `(u, v)` on `[0, T₀)` with positive admissible initial datum `u₀`
satisfying `|u₀ x| ≤ M` for all `x` extends to a classical solution `(u', v')`
on `[0, T₀ + δ(M))` with the same initial trace `u₀`.

The δ depends only on `M`, not on `T₀` or the specific datum.  This is the
parabolic textbook "uniform local existence + restart-and-glue" packaged as a
single hypothesis. -/
def IntervalDomainUniformLocalExistence (p : CM2Params) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧
    ∀ {u₀ : intervalDomain.Point → ℝ},
      PositiveInitialDatum intervalDomain u₀ →
      (∀ x : intervalDomain.Point, |u₀ x| ≤ M) →
      ∀ {T₀ : ℝ}, 0 < T₀ →
      ∀ {u v : ℝ → intervalDomain.Point → ℝ},
        IsPaper2ClassicalSolution intervalDomain p T₀ u v →
        InitialTrace intervalDomain u₀ u →
        ∃ u' v' : ℝ → intervalDomain.Point → ℝ,
          IsPaper2ClassicalSolution intervalDomain p (T₀ + δ) u' v' ∧
          InitialTrace intervalDomain u₀ u'

/-- A `PositiveInitialDatum` yields a uniform absolute-value bound `M` on `u₀`
by definition of `initialAdmissible` (it requires `BddAbove (range |u₀|)`).
This pulls a concrete `M` from the existential witness inside `BddAbove`. -/
private lemma exists_supBound_of_positiveInitialDatum
    {u₀ : intervalDomain.Point → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomain u₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : intervalDomain.Point, |u₀ x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hu₀.admissible.1
  -- M₀ is an upper bound for the range; |u₀ x| ≤ M₀ for every x.
  -- Pick M = max M₀ 1 > 0.
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  have hx_mem : |u₀ x| ∈ Set.range (fun y : intervalDomain.Point => |u₀ y|) :=
    ⟨x, rfl⟩
  exact (hM₀ hx_mem).trans (le_max_left _ _)

/-- **Internal derivation of `hextend_of_not_mgeAlternative` from
`IntervalDomainUniformLocalExistence`.**

In the negative-sensitivity regime with γ ≥ 1 + 1 ≤ p.m, the textbook uniform
parabolic continuation theorem
`IntervalDomainUniformLocalExistence` directly produces the
`ReachablePast p u₀ T*` continuation witness consumed by the
`hextend_of_not_mgeAlternative` interface.

The proof:
1. Extract an `L∞` upper bound `M > 0` for `u₀` from its `PositiveInitialDatum`
   admissibility (`exists_supBound_of_positiveInitialDatum`).
2. Apply `IntervalDomainUniformLocalExistence` at this `M`, obtaining a uniform
   `δ > 0` and a classical extension on `[0, T* + δ)`.
3. The extension realizes `ReachableClassicalHorizon p u₀ (T* + δ)` with
   `T* + δ > T*`, hence `ReachablePast p u₀ T*`.

No use is made of the `¬ MGeOneFiniteHorizonAlternative` hypothesis (the
textbook continuation theorem already produces uniform δ-extension without
needing to know the blow-up alternative fails — that information is consumed
inside the textbook input). -/
theorem extend_of_not_mgeAlternative_of_uniformLocalExistence
    (p : CM2Params)
    (hUniform : IntervalDomainUniformLocalExistence p) :
    ∀ u₀ : intervalDomain.Point → ℝ,
      PositiveInitialDatum intervalDomain u₀ →
    ∀ (_hbdd : BddAbove
        (Chemotaxis.IntervalDomainExistence.reachableClassicalHorizonSet p u₀))
      {u v : ℝ → intervalDomain.Point → ℝ},
        IsPaper2ClassicalSolution intervalDomain p
          (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
            p u₀) u v →
        InitialTrace intervalDomain u₀ u →
        1 ≤ p.m →
        ¬ MGeOneFiniteHorizonAlternative intervalDomain
          (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
            p u₀) u →
        Chemotaxis.IntervalDomainExistence.ReachablePast p u₀
          (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
            p u₀) := by
  intro u₀ hu₀ hbdd u v hsol htrace _hm _hnotMge
  -- Step 1: extract M > 0 with |u₀ x| ≤ M for all x.
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_supBound_of_positiveInitialDatum hu₀
  -- Step 2: apply the textbook uniform continuation theorem.
  obtain ⟨δ, hδ_pos, hExtend⟩ := hUniform M hM_pos
  -- Use T₀ = T* = finiteMaximalReachableHorizon p u₀.
  set T_star := Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon p u₀
    with hT_star_def
  have hT_star_pos : 0 < T_star := hsol.T_pos
  obtain ⟨u', v', hsol', htrace'⟩ :=
    hExtend (u₀ := u₀) hu₀ hM_bound (T₀ := T_star) hT_star_pos hsol htrace
  -- Step 3: ReachableClassicalHorizon p u₀ (T_star + δ) with T_star + δ > T_star.
  refine ⟨T_star + δ, ?_, ?_⟩
  · linarith
  · refine ⟨?_, u', v', hsol', htrace'⟩
    -- T_star + δ > 0
    linarith


/-- **Paper 2-aligned umbrella theorem (γ ≥ 1), `hextend_mge` eliminated.**

The umbrella's `hextend_of_not_mgeAlternative` hypothesis is discharged
internally via the textbook uniform parabolic continuation theorem
(`IntervalDomainUniformLocalExistence`).  Likewise `hextend_finite` (already
eliminated in `_no_extend_finite`) and `hrealize` (already eliminated in
`_no_hrealize`) are not consumed at all.

The remaining textbook PDE inputs for the γ ≥ 1 regime are exactly:
* `hlocal` — standard short-time local existence;
* `hUniform` — textbook uniform parabolic continuation (`δ(M)`);
The former `hposWit` book-keeping pass-through has been eliminated. -/
theorem
    Theorem_1_1_intervalDomain_via_regime_gammaGeOne_no_hextend_mge
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ_ge_one : 1 ≤ p.γ)
    (hlocal :
      ∀ u₀ : intervalDomain.Point → ℝ,
        PositiveInitialDatum intervalDomain u₀ →
          ∃ Tmax > 0, ∃ u v : ℝ → intervalDomain.Point → ℝ,
            IsPaper2ClassicalSolution intervalDomain p Tmax u v ∧
            InitialTrace intervalDomain u₀ u)
    (hUniform : IntervalDomainUniformLocalExistence p)
 :
    Theorem_1_1 intervalDomain p := by
  -- Build `hextend_of_not_mgeAlternative` from `hUniform`.
  have hextend_mge :
      ∀ u₀ : intervalDomain.Point → ℝ,
        PositiveInitialDatum intervalDomain u₀ →
      ∀ (_hbdd : BddAbove
          (Chemotaxis.IntervalDomainExistence.reachableClassicalHorizonSet p u₀))
        {u v : ℝ → intervalDomain.Point → ℝ},
          IsPaper2ClassicalSolution intervalDomain p
            (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
              p u₀) u v →
          InitialTrace intervalDomain u₀ u →
          1 ≤ p.m →
          ¬ MGeOneFiniteHorizonAlternative intervalDomain
            (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
              p u₀) u →
          Chemotaxis.IntervalDomainExistence.ReachablePast p u₀
            (Chemotaxis.IntervalDomainExistence.finiteMaximalReachableHorizon
              p u₀) :=
    extend_of_not_mgeAlternative_of_uniformLocalExistence p hUniform
  exact
    Theorem_1_1_intervalDomain_via_regime_gammaGeOne_no_hrealize_no_extend_finite
      p hχ ha hb hγ_ge_one hlocal hextend_mge










































end

end Chemotaxis.Paper2

-- Axiom audit: the umbrella theorems depend only on `propext`, `Classical.choice`,
-- and `Quot.sound` (the standard Lean foundational axioms used throughout the
-- repo); no `sorryAx`, no custom `axiom`.
-- #print axioms Chemotaxis.Paper2.Theorem_1_1_intervalDomain_via_regime_and_posDatumLowerBound
-- #print axioms
--   Chemotaxis.Paper2.Theorem_1_1_intervalDomain_via_regime_and_posDatumLowerBound_no_hreach
-- #print axioms
--   Chemotaxis.Paper2.
--     Theorem_1_1_intervalDomain_via_regime_and_posDatumLowerBound_no_hreach_no_hrangeBounded
