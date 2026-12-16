# A Lean formalization of the chemotaxis–logistic trilogy

This repository formalizes three papers on parabolic–elliptic chemotaxis models with
logistic sources in Lean 4 and Mathlib. It contains the paper-level results, corrected
versions of several overstated statements, and machine-checked results that sharpen or
delimit the original theorems.

The project is pinned to **Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`**
(see `lean-toolchain`, the lakefile and the manifest).

## Source papers

| Part | Paper | Local copy |
|---|---|---|
| 1 | Wenxian Shen, [*Existence, uniqueness, stability, and monotonicity of traveling waves for repulsion/attraction chemotaxis models with logistic type source*](https://arxiv.org/abs/2605.04401) | [`papers/shen-traveling-waves.pdf`](papers/shen-traveling-waves.pdf) |
| 2 | Le Chen, Ian Ruau, and Wenxian Shen, [*Chemotaxis models with signal-dependent sensitivity and a logistic-type source, I: Boundedness and global existence*](https://arxiv.org/abs/2512.14858) | [`papers/chen-ruau-shen-boundedness-global-existence.pdf`](papers/chen-ruau-shen-boundedness-global-existence.pdf) |
| 3 | Le Chen, Ian Ruau, and Wenxian Shen, [*Chemotaxis models with signal-dependent sensitivity and a logistic-type source, II: Persistence and stabilization*](https://arxiv.org/abs/2604.02599) | [`papers/chen-ruau-shen-persistence-stabilization.pdf`](papers/chen-ruau-shen-persistence-stabilization.pdf) |

## Integrity

- The tracked Lean sources contain no `sorry`, custom `axiom`, `admit`, or
  `native_decide`.
- Root-imported headline theorems use exactly the standard classical axioms
  `[propext, Classical.choice, Quot.sound]`; they do not use `sorryAx` or
  `Lean.ofReduceBool`.
- `lake build` checks both libraries.

To reproduce the build:

```bash
lake exe cache get
lake build
```

To build a single library, use `lake build Chemotaxis` or `lake build ShiftingHabitat`.
The second target imports two modules from the first.

The public PDFs are generated directly from the committed LaTeX sources.
With [Tectonic](https://tectonic-typesetting.github.io/), rebuild them from
the repository root with:

```bash
tectonic ERRATA.tex --outdir .
tectonic docs/shifting-habitat/CORRECTED_THEOREMS.tex --outdir docs/shifting-habitat
tectonic ERRATA_MATHEMATICAL.tex --outdir .
tectonic research_notes/FARLEFT_CHI4_RESOLUTION.tex --outdir research_notes
tectonic research_notes/FARLEFT_CHI4_MATHEMATICAL.tex --outdir research_notes
tectonic research_notes/GENERAL_M_STABILITY_RESOLUTION.tex --outdir research_notes
tectonic research_notes/GENERAL_M_STABILITY_MATHEMATICAL.tex --outdir research_notes
```

## Formalized results

### Part 1: traveling waves on the whole line

- Theorem 1.1: traveling-front construction by the Schauder and Rothe routes. The wave
  predicate `IsTravelingWave` states the profile ODEs but not differentiability of U, V,
  and the regularity of the construction is not part of the conclusion.
- Theorem 1.2: co-moving stability for χ ≤ 0 and for 0 < χ < min(1/2, χ*) with
  α = m + γ − 1; the printed range 1/2 ≤ χ < χ* is not covered. The rows that quantify
  over all waves (χ ≤ 0, and 0 < χ < 1/2) take the regularity of the wave as a
  hypothesis; the other rows give one constructed regular wave per speed above a
  threshold. The asymptotic c** − γ − γ⁻¹ = O(|χ|^{1/6}) does not constrain the
  threshold used when χ ≠ 0.
- Theorem 1.3: uniqueness within the regular traveling-wave class (common tail exponent
  κ₁ > κ⁻), for χ ≤ 0 and 0 < χ < 1/2; the same remark on the O(|χ|^{1/6}) asymptotic applies.
- Proposition 1.1: global Cauchy existence and a priori bounds for χ ≤ 0 and, for χ > 0,
  on the committed positive-critical window, which is never wider than the printed one
  and is empty at γ = 1; the printed critical window is not fully covered.
- Proposition 1.2 without a carried hypothesis; Lemma 2.1 only as the L¹→L∞ smoothing of
  the undamped heat semigroup (outside the printed range 1 < p ≤ q < ∞) and as a
  satisfiability witness for an abstract package, so the printed Lᵖ→L^q estimates are not
  stated; Lemmas 2.2–2.5 ((2.6) of Lemma 2.2 holds by definition); Lemma 4.1 in a modified
  form (frozen operator, away from the interface), not as printed; Lemma 4.2 part (1) in
  restricted regimes with the extra hypothesis D ≥ 1; Lemma 5.1 with parts (3) and (4) as
  existential constants and U′ → 0 carried as a hypothesis; Lemma 5.3. Lemma 5.2 is not
  formalized (trivial under the carried hypothesis U′ ≤ 0).

The principal stability entry points are
`paper1_Theorem_1_2_chi_pos_of_stable_regime_lt_half_lt_chiStar_critical`,
`paper1_Theorem_1_2_chi_zero_of_stable_regime`, and
`paper1_Theorem_1_2_chi_neg_of_stable_regime`.

### Part 2: bounded-interval linear-flux theory

- Theorem 1.1 for χ₀ ≤ 0 on the linear-flux `intervalDomain` (the exponent m enters only through the guard 1 ≤ m), for a, b > 0 and α, γ ≥ 1, with the bound (1.21) asserted on an initial time interval only (see the table below).
- The corrected Theorem 1.2 on `intervalDomainM`, unconditionally.
- Theorem 1.3: the corrected form (exponent guard in alternative (iv)) on `intervalDomainM` for
  N = 1 and χ₀ > 0, and χ₀ ≤ 0 for `m ≥ 1`. For `m < 1` the legacy form asserts only a bounded
  classical solution on some positive time interval (local existence), not (1.23) for the
  maximal solution.
- The analytic stack behind the headline results, including the full-exponent
  Neumann semigroup estimates obtained by subordination. The printed spectral-gap decay
  is stated only in the q = 2 cosine model (see the table below).

Several printed statements require corrected formulations for the paper's data class.
For a standalone mathematical treatment, see
[`ERRATA_MATHEMATICAL.pdf`](ERRATA_MATHEMATICAL.pdf)
([LaTeX source](ERRATA_MATHEMATICAL.tex)). The companion
[`ERRATA.pdf`](ERRATA.pdf) ([source](ERRATA.tex), [index](ERRATA.md))
also records the formalization audit.

### Part 3: bounded-interval nonlinear-flux theory

- Theorem 2.1 in corrected form and Theorems 2.2–2.5 in eventual form on `intervalDomainM`,
  with orbit-dependent constant, rate and time t₀ (printed: C and λ uniform over orbits).
- Theorem 2.5 for `1 ≤ m < 2` (and `m = 2` under an admissibility condition) under the general-m
  condition `MinimalGlobalStabilityFormulaConditionFullM`; this goes beyond the printed
  `m = 1` and is not the printed χ**,1, χ**,2. The small-sensitivity route for `m > 1`
  below is conditional on a basin radius δ (a hypothesis on all solutions starting δ-close to u*);
  the radius is discharged existentially only in
  `intervalDomainM_supercritical_smallSensitivity_exists_threshold`.
- The small-sensitivity route for every `m > 1`.
- A mechanized `m = 3` subcritical steady-pattern counterexample. The
  paper-relevant headline is the parabolic–elliptic form
  `minimal_equilibrium_global_stability_false_m3_elliptic` (signal equation
  `0 = V_xx - V + U`); `minimal_equilibrium_global_stability_false_m3` concerns
  the fully parabolic system (`V_t = V_xx - V + U`).

The formalization distinguishes the valid eventual statements from the printed
all-time `C¹` claims, which are too strong for merely continuous initial data.

## Paper statements and errata evidence

The [root inventory](docs/refactor/ROOTS.md) records hypotheses, corrections and source locations.
Each row identifies a formal statement or a witness to a limitation of the printed claim.
A row whose label starts with `not formalized:` carries no content (its hypothesis is its conclusion, the hypothesis is false, or the statement is a tautology), so the printed item is not formalized by it.

### Traveling waves

| Item | Lean declaration | Scope |
|---|---|---|
| Proposition 1.1 | [`Chemotaxis.Paper1.paper1_Proposition_1_1_quotient_threshold`](Chemotaxis/Paper1/WholeLineChiLargeContinuationBootstrap.lean) | unconditional for the committed encoding `Proposition_1_1`, whose positive-critical threshold min((m+γ−1)/(2m−1), (m+γ−1)/(γ−1)) is never wider than the printed min((2m−1)/(m−1), (m+γ−1)/(γ−1)) and is often strictly narrower: the first ratio is mis-transcribed (m = γ = 2 gives χ < 1, printed χ < 3) and the window is empty at γ = 1. The printed critical window is not fully covered. |
| Proposition 1.1 | [`Chemotaxis.Paper1.proposition11_quotient_threshold_vacuous_at_gamma_one`](Chemotaxis/Paper1/Proposition11PositiveErrata.lean) | encoding audit: committed threshold differs from the printed one at m = 2, γ = 1 |
| Proposition 1.1 | [`Chemotaxis.Paper1.paper1PositiveCriticalThreshold_iff_exists_admissible_exponent`](Chemotaxis/Paper1/Proposition11PositiveErrata.lean) | printed (division-free) threshold, characterization |
| Proposition 1.2 | [`Chemotaxis.Paper1.Proposition_1_2.holds`](Chemotaxis/Paper1/Proposition12BothSigns.lean) | faithful, no carried hypothesis |
| Theorem 1.1 | [`Chemotaxis.Paper1.Theorem_1_1.holds`](Chemotaxis/Paper1/Theorem11TravelingWaves.lean) | faithful up to the wave predicate: `IsTravelingWave` states the profile ODEs with `deriv`/`iteratedDeriv` but not differentiability of U, V, and the construction's `TravelingWaveRegularity` is dropped from the conclusion; both sign branches constructed |
| Theorem 1.1 | [`Chemotaxis.Paper1.Theorem_1_1.exists_positive_wave`](Chemotaxis/Paper1/Theorem11TravelingWaves.lean) | non-vacuity witness (constructed wave positive at 0) |
| Theorem 1.2 | [`Chemotaxis.Paper1.paper1_Theorem_1_2_chi_neg_of_stable_regime`](Chemotaxis/Paper1/Theorem12NegativeChiStability.lean) | corrected per ERRATA E1 (weight window from `weightRootMinus`, co-moving weight); χ < 0; existence form only: above a threshold raised to max(·, `cStarLower p`), one constructed regular wave per speed is stable. Stability of every wave satisfying (1.19) is not stated, and the O(\|χ\|^{1/6}) asymptotic does not constrain the threshold used. |
| Theorem 1.2 | [`Chemotaxis.Paper1.paper1_Theorem_1_2_chi_zero_of_stable_regime`](Chemotaxis/Paper1/Theorem12ZeroChiStability.lean) | corrected per ERRATA E1; χ = 0, critical exponent α = m + γ − 1; existence form only: for each speed above the threshold, one constructed regular wave is stable. Stability of every wave satisfying (1.19) is not stated. |
| Theorem 1.2 | [`Chemotaxis.Paper1.paper1_Theorem_1_2_chi_pos_of_stable_regime_lt_half_lt_chiStar_critical`](Chemotaxis/Paper1/Theorem12PositiveChiBelowHalfCritical.lean) | corrected per ERRATA E1; 0 < χ < min(1/2, chiStar p), α = m + γ − 1 (printed 1/2 ≤ χ < χ* not covered); existence form only: one constructed regular wave per speed is stable, not every wave satisfying (1.19); the O(\|χ\|^{1/6}) asymptotic does not constrain the threshold used |
| Theorem 1.2 | [`Chemotaxis.Paper1.paper1_Theorem_1_2_paperDatum_of_chi_lt_half`](Chemotaxis/Paper1/WholeLineChiPosStabilityForPaperData.lean) | corrected per ERRATA E1, paper's phase space; union χ ≤ 0 or (0 < χ < 1/2 ∧ α = m + γ − 1); waves carry `TravelingWaveRegularity`; the O(\|χ\|^{1/6}) asymptotic does not constrain the threshold used when χ ≠ 0 |
| Theorem 1.3 | [`Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half`](Chemotaxis/Paper1/Theorem13ChiPosNatural.lean) | corrected (regular wave class, κ₁ > κ⁻); union χ ≤ 0 or 0 < χ < 1/2; the O(\|χ\|^{1/6}) asymptotic of c** does not constrain the threshold used when χ ≠ 0 |
| Theorem 1.3 | [`Chemotaxis.Paper1.Theorem_1_3_amended.of_bounded_stability`](Chemotaxis/Paper1/Theorem13Corrected.lean) | bridge: corrected stability ⇒ corrected uniqueness |
| Lemma 2.1 | [`Chemotaxis.Paper1.Lemma_2_1_concrete_heatSemigroupEstimateData`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | satisfiability witness for the abstract package only. In this package the 'Lᵖ norm' is the L¹ norm, the 'L^q' and 'L∞' norms are \|u(0)\|, the gradient norm is identically 0 (so (2.2) is trivial), and the semigroup is rescaled by √(4πt)·e^{−t}. None of (2.1)–(2.3) is stated. |
| Lemma 2.1 | [`Chemotaxis.Paper1.Lemma_2_1_boundedMeasurable_heatSemigroupEstimateData`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | satisfiability witness for the abstract package only. In this package the 'Lᵖ norm' is a chosen sup bound, the 'L^q' and 'L∞' norms are \|u(0)\|, the gradient norm is identically 0, and the semigroup carries an extra e^{−t}. None of (2.1)–(2.3) is stated. |
| Lemma 2.1 | [`Chemotaxis.Paper1.heatSemigroup_paper1_L1_Linfty_smoothing_abs`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | L¹→L∞ smoothing of the undamped e^{tΔ}; p = 1, q = ∞ lies outside the printed range 1 < p ≤ q < ∞, so this is a supporting estimate, not a case of Lemma 2.1 |
| Lemma 2.1 | [`Chemotaxis.Paper1.deriv_modifiedSemigroup_paper1_L1_Linfty_smoothing_abs`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | L¹→L∞ gradient smoothing of e^{t(Δ−1)} |
| Lemma 2.2 | [`Chemotaxis.Paper1.Lemma_2_2_direct`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | (2.7) faithful; (2.6) holds by definition: `Psi` is defined as the kernel integral, so its identification with (2.5) and with the solution of (2.4) is not part of this row |
| Lemma 2.2 | [`Chemotaxis.Paper1.Lemma_2_2_embedding_estimate`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | supplementary bound ∃ C, \|Ψ(·;u,λ,μ)\| ≤ C for bounded u; printed Lemma 2.2 states only (2.6)–(2.7) |
| Lemma 2.3 | [`Chemotaxis.Paper1.Lemma_2_3_direct`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | faithful |
| Lemma 2.4 | [`Chemotaxis.Paper1.Lemma_2_4_direct`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | faithful |
| Lemma 2.5 | [`Chemotaxis.Paper1.lemma_2_5`](Chemotaxis/Paper1/Lemma25Estimates.lean) | same statement, direct proof |
| Lemma 4.1 | [`Chemotaxis.Paper1.Lemma_4_1_strengthened_away_from_interface_direct`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | modified form, not the printed statement. It uses the true frozen operator `frozenWaveOperator`, not the paper's A(W;u) (`paperWaveOperator`), and asserts the min-barrier inequality only off the interface, so W = M is covered only on x < −ln M/κ, not on ℝ. The χ ≤ 0 branch carries the plateau source bound V ≤ u^γ and replaces 'c > c*, M ≤ M_{χ,κ,m,γ}' by γκ < 1, κm ≤ 1 and an explicit M-bound. The χ ≥ 0 branch adds mκ ≤ 1. The Lean `Lemma_4_1` Prop over-states the paper and is refuted (`not_Lemma_4_1`, interface finding). |
| Lemma 4.2 | [`Chemotaxis.Paper1.PaperLemma_4_2_paperWaveOperator_of_conditions`](Chemotaxis/Paper1/WaveLemma42Paper.lean) | printed part (1), the exponential lower barrier for the paper operator A, restricted to χ ≤ 0 and α ≤ m + γ − 1 with the extra hypothesis D ≥ 1; part (2), the E2 erratum, is not covered here |
| Lemma 4.2 | [`Chemotaxis.Paper1.PaperLemma_4_2_positive_paperWaveOperator_of_conditions`](Chemotaxis/Paper1/WaveLemma42Paper.lean) | printed part (1), the exponential lower barrier for the paper operator A, restricted to 0 ≤ χ < min(1/2, χ*) and α = m + γ − 1 with the extra hypothesis D ≥ 1; part (2) not covered |
| Lemma 4.2 | [`Chemotaxis.Paper1.constant_subsolution_frozenWaveOperator_nonneg_of_half_bound_trap`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | corrected per ERRATA E2: constant branch under abs(χ)·M^γ ≤ 1/2, 0 < d ≤ 1/2 |
| Lemma 4.2 | [`Chemotaxis.Paper1.Lemma_4_2_chi_zero_subsolutions_of_D_ge_one`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | χ = 0 slice of both parts, with the extra hypothesis D ≥ 1 |
| Lemma 5.1 | [`Chemotaxis.Paper1.Lemma_5_1_arbitrary_wave_full_conclusion`](Chemotaxis/Paper1/Lemma51ArbitraryWaveFull.lean) | (1) faithful. (2) U′ → 0 at ±∞ is carried by the hypothesis `TravelingWaveRegularity.deriv_U_tendszero`, not proved. (3) and (4) appear only as existential constants (∃ B; ∃ B1 B2), not the explicit printed bounds (5.3)–(5.4), and the proof of (3) uses the regularity hypothesis alone. Arbitrary regular wave with identified resolver. |
| Lemma 5.2 | [`Chemotaxis.Paper1.Lemma_5_2_arbitrary_monotone_wave`](Chemotaxis/Paper1/Lemma52ArbitraryMonotoneWave.lean) | not formalized: trivial as stated: the carried hypothesis U′ ≤ 0 (absent from the paper) gives U′/U ≤ 0 < B for every B > 0. The printed bound U_x/U ≤ M̂ for arbitrary stationary solutions is not stated. |
| Lemma 5.3 | [`Chemotaxis.Paper1.Lemma_5_3.holds`](Chemotaxis/Paper1/Lemma53Full.lean) | same, Green-kernel proof |

### Boundedness and global existence

| Item | Lean declaration | Scope |
|---|---|---|
| Proposition 1.1 | [`Chemotaxis.Paper2.IntervalDomainMContinuation.correctedProposition_1_1_intervalDomainM`](Chemotaxis/Paper2/IntervalDomainMMaximalContinuationAlternative.lean) | corrected per ERRATA E5 (alternative on the maximal continuation), interval, general m |
| Proposition 1.1 | [`Chemotaxis.Paper2.IntervalDomainCorrectedProposition11.correctedProposition_1_1_local_part_allExponents`](Chemotaxis/Paper2/IntervalDomainCorrectedProposition11.lean) | local-existence part on the linear-flux `intervalDomain` (m does not enter the equation), all α, γ > 0 |
| Theorem 1.1 | [`Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic`](Chemotaxis/Paper2/IntervalNonpositiveChiGlobalExistence.lean) | weaker than printed, on the linear-flux `intervalDomain` (m enters only through the guard 1 ≤ m, not the equation) for χ₀ ≤ 0 with a, b > 0 and α, γ ≥ 1: `Tmax` is some positive time, not the maximal existence time, so the bound (1.21) is asserted only on (0, Tmax); for m ≥ 1 the solution is global but the bound is not asserted for all t > 0; the a = b = 0 branch is vacuous here |
| Theorem 1.2 | [`Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM`](Chemotaxis/Paper2/IntervalDomainMTheorem12GlobalBoundsAndExistence.lean) | corrected per ERRATA E3, same statement `CorrectedTheorem_1_2 intervalDomainM p` |
| Theorem 1.2 | [`Chemotaxis.Paper2.IntervalDomainTheorem12SlowBranchClosure.Theorem_1_2_intervalDomain_of_logistic_guard`](Chemotaxis/Paper2/IntervalDomainTheorem12SlowBranchClosure.lean) | legacy `Theorem_1_2` under the guard a = 0 ∨ b > 0 on the linear-flux interval: the m = 1 branch is the printed global bounded statement; the 0 < m < 1 branch asserts only a bounded classical solution on some positive time interval (local existence), not (1.23) for the maximal solution |
| Theorem 1.3 | [`Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM`](Chemotaxis/Paper2/IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence.lean) | corrected per ERRATA E4 (exponent guard in alternative (iv)), general-m interval `intervalDomainM`, N = 1, χ₀ > 0 only (χ₀ ≤ 0 is covered for m ≥ 1 by the separate χ₀ ≤ 0 row) |
| Theorem 1.3 | [`Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_of_m_lt_one`](Chemotaxis/Paper2/IntervalDomainTheorem13MLtOneClosure.lean) | m < 1 branch of the legacy `Theorem_1_3` form, for every constant record: only a bounded classical solution on some positive time interval (local existence), not (1.23) for the maximal solution |
| Theorem 1.3 | [`Chemotaxis.Paper2.IntervalDomainMChiNonpos.Theorem_1_3_intervalDomainM_chiNonpos_m_ge_one`](Chemotaxis/Paper2/IntervalDomainMChiNonposGlobalExistence.lean) | χ₀ ≤ 0, m ≥ 1 |
| Lemma 2.1 | [`Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_1`](Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean) | degenerate first conjunct: the semigroup is the zeroth-reflection helper operator (not e^{-tA}, A = −Δ + µ) and its fractional norm is the plain `L^q` norm, so (2.1) reduces to a σ-free `L^q` bound with no t^{-σ} smoothing and no decay; (2.2) and the exponential decay are stated only in the `L²` cosine-coefficient model |
| Lemma 2.1 | [`Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData.Lemma_2_1_intervalDomain_sharp`](Chemotaxis/Paper2/IntervalDomainSharpSemigroupEstimateData.lean) | sharp q = 2 form |
| Lemma 2.1 | [`Chemotaxis.Paper2.IntervalFullKernelFullQSmoothing.Lemma_2_1_interval_full_q_sigma_zero`](Chemotaxis/Paper2/IntervalFullKernelFullQSmoothing.lean) | full-q, σ = 0 branch |
| Lemma 2.2 | [`Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_2`](Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean) | not formalized: degenerate: embedding and fractional norms of the concrete data are both the plain `L^q` norm, so the statement is `‖u‖_q ≤ C‖u‖_q` (trivially true); not the printed Sobolev/Hölder embedding |
| Lemma 2.2 | [`Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData.Lemma_2_2_intervalDomain_sharp`](Chemotaxis/Paper2/IntervalDomainSharpSemigroupEstimateData.lean) | sharp q = 2 Hölder branch |
| Lemma 2.3 | [`Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_3`](Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean) | weaker than printed: an `L^q` bound for the derivative of the half-line reflected (zeroth-reflection helper) heat operator with factor `heatGradientL1LinftyFactor t` = 1/(2√π t), no exponential decay; printed (2.4) has (1 + t^{-1/2}) e^{-(λ₁+µ)t} for e^{-tA}∇· |
| Lemma 2.3 | [`Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_3_interval_full_q`](Chemotaxis/Paper2/IntervalFullKernelFullQGradient.lean) | full-q form with the shift carried by the operator: the e^{-ωt} factor on both sides cancels, so this is ‖∂ₓS(t)f‖_q ≤ C(1 + t^{-1/2})‖f‖_q; the printed spectral-gap gain e^{-λ₁t} is not asserted |
| Lemma 2.4 | [`Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_4`](Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean) | degenerate: the fractional norm of the concrete data is the plain `L^q` norm, so σ does not enter; this is an `L^q` bound for the derivative of the half-line reflected heat operator, not the printed `A^σ` estimate |
| Lemma 2.5 | [`Chemotaxis.Paper2.Lemma_2_5_full_statement`](Chemotaxis/Paper2/GlobalExistenceCriteria.lean) | faithful (sharp constant, equality at v = 1/β) |
| Lemma 2.6 | [`Chemotaxis.Paper2.IntervalDomainLemma26ContinuousLp.Lemma_2_6_intervalDomain_from_continuous_lp_bounds`](Chemotaxis/Paper2/IntervalDomainLemma26ContinuousLpBounds.lean) | not formalized: vacuous: the carried hypothesis (closed-[0, T] continuity of every Lᵖ mass map, for every u satisfying the abstract bootstrap and energy hypotheses) is false, e.g. u(t,x) = 1 for t ≥ T/2 and 0 before; even if granted, the conclusion follows from it alone by the extreme value theorem (seed and energy inequality unused) |
| Lemma 2.6 | [`Chemotaxis.Paper2.Lemma_2_6_intervalDomain_concrete_terminal`](Chemotaxis/Paper2/IntervalDomainLem26ConcreteTerminal.lean) | classical solutions of the linear-flux interval system, terminal windows [s, T) only, conditional on bootstrap and energy hypotheses |
| Lemma 2.7 | [`Chemotaxis.Paper2.IntervalDomainLemma27Counterexample.Lemma_2_7_intervalDomain_from_continuous_bound`](Chemotaxis/Paper2/IntervalDomainLemma27CounterexampleAndMass.lean) | trivial form: carries continuity of the Lᵖ mass on the closed [0, T], including the terminal endpoint T, so the bound follows by the extreme value theorem and the differential inequality is unused (and is encoded with the C₃ term on the left, i.e. −C₃ instead of the printed +C₃) |
| Corollary 2.1 | [`Chemotaxis.Paper2.IntervalDomainCorollary21.intervalDomain_Corollary_2_1_terminalWindow`](Chemotaxis/Paper2/IntervalDomainCorollary21.lean) | terminal-window form on the linear-flux interval (m = 1 flux); the cross-term hypothesis bounds the absolute term ∫u^{p−1}\|uₓ\|\|vₓ\|/(1+v)^β (no χ₀, no sign), stronger than the printed (2.30) with u^{p+m−2} |
| Proposition 2.1 | [`Chemotaxis.Paper2.intervalDomain_Proposition_2_1`](Chemotaxis/Paper2/IntervalDomainProposition21.lean) | faithful on the linear-flux interval `intervalDomain` (m = 1 system), for 1 ≤ p < ∞ (the p = ∞ case of (2.33) is not stated) |
| Proposition 2.2 | [`Chemotaxis.Paper2.intervalDomain_Proposition_2_2`](Chemotaxis/Paper2/IntervalDomainWeightedGradientEstimate.lean) | on the linear-flux interval (m = 1 system), with an existential constant M* > 0 chosen after the solution (it may depend on T, u, v), not the explicit M*(N, p, µ, ν) of (1.18) |
| Proposition 2.3 | [`Chemotaxis.Paper2.intervalDomain_Proposition_2_3`](Chemotaxis/Paper2/IntervalDomainProposition23.lean) | faithful on the linear-flux interval `intervalDomain` (m = 1 system) |
| Proposition 2.4 | [`Chemotaxis.Paper2.intervalDomain_Proposition_2_4`](Chemotaxis/Paper2/IntervalDomainMass.lean) | faithful on the linear-flux interval `intervalDomain` (m = 1 system) |
| Proposition 2.5 | [`Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.Proposition_2_5_intervalDomainM_of_restarted_affine_general`](Chemotaxis/Paper2/IntervalDomainMRestartedLpLinfGeneral.lean) | part (2) only (uniform L∞ bound of u before Tmax), general-m interval; part (1), the bound (2.48) on ‖v‖∞ + ‖∇v‖∞, is not stated |
| Proposition 2.5 | [`Chemotaxis.Paper2.IntervalDomainTheorem13MinimalHypotheses.Proposition_2_5_intervalDomain`](Chemotaxis/Paper2/IntervalDomainTheorem13MinimalHypothesesForCaseIV.lean) | linear-flux interval, part (2) only |
| Lemma 3.1 | [`Chemotaxis.Paper2.Lemma31Closure.Lemma_3_1_intervalDomain`](Chemotaxis/Paper2/IntervalLemma31Closure.lean) | faithful on the linear-flux interval `intervalDomain` (m = 1 system), both branches |
| Lemma 4.1 | [`Chemotaxis.Paper2.IntervalDomainLemma41Interpolation.Lemma_4_1_intervalDomain`](Chemotaxis/Paper2/IntervalDomainLemma41InterpolationEstimates.lean) | faithful on the linear-flux interval `intervalDomain` (m = 1 system) |

### Persistence and stabilization

| Item | Lean declaration | Scope |
|---|---|---|
| Proposition 1.1 | [`Chemotaxis.Paper2.IntervalDomainMContinuation.correctedProposition_1_1_intervalDomainM`](Chemotaxis/Paper2/IntervalDomainMMaximalContinuationAlternative.lean) | recalled Part I Prop. 1.1, corrected per ERRATA E5 (same root as Paper 2) |
| Proposition 1.2 | [`Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic`](Chemotaxis/Paper2/IntervalNonpositiveChiGlobalExistence.lean) | recalled Part I Thm 1.1 on the linear-flux `intervalDomain` (flux `u`, the exponent m enters only through the guard 1 ≤ m), a, b > 0 and α, γ ≥ 1 only; the sup bound is stated on (0, Tmax) for some Tmax > 0 (printed: Tmax = ∞, all t > 0); the a = b = 0 conjunct is vacuous |
| Proposition 1.3 | [`Chemotaxis.Paper3.paper3_Proposition_1_3_of_Paper2_Theorem_1_3`](Chemotaxis/Paper3/PersistenceFromBoundedness.lean) | recalled Part I Thm 1.3, bridge from Paper 2 Theorem 1.3 (conditional on it) |
| Proposition 1.4 | [`Chemotaxis.Paper3.intervalDomain_Proposition_1_4`](Chemotaxis/Paper3/IntervalDomainRecalledProposition14.lean) | recalled Part I Thm 1.2, unconditional on the interval |
| Proposition 1.4 | [`Chemotaxis.Paper3.paper3_Proposition_1_4_of_Paper2_Theorem_1_2`](Chemotaxis/Paper3/PersistenceFromBoundedness.lean) | bridge from Paper 2 Theorem 1.2 |
| Theorem 2.1 | [`Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM`](Chemotaxis/Paper3/IntervalDomainTheorem21CorrectedPersistence.lean) | corrected per ERRATA E7 (part (1) needs a > 0), full persistence, general-m interval |
| Theorem 2.2 | [`Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum`](Chemotaxis/Paper3/IntervalDomainMTheorem22MassConstraint.lean) | eventual form, for every constant package using the critical spectrum |
| Theorem 2.3 | [`Chemotaxis.Paper3.intervalDomainM_Theorem_2_3_EventualGlobalStability`](Chemotaxis/Paper3/IntervalDomainMTheorem23Eventual.lean) | corrected per ERRATA E8: eventual form with orbit-dependent C, rate and t₀ (printed C, λ uniform over orbits), general-m interval |
| Theorem 2.4 | [`Chemotaxis.Paper3.intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula`](Chemotaxis/Paper3/IntervalDomainMTheorem24Eventual.lean) | corrected per ERRATA E8: eventual form with orbit-dependent C, rate, t₀, all four branches, general-m interval |
| Theorem 2.5 | [`Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula`](Chemotaxis/Paper3/IntervalDomainMMinimalSignalEnergyGlobal.lean) | beyond the printed m = 1: eventual form (E8, orbit-dependent C, rate, t₀) for 1 ≤ m < 2 under the general-m condition `MinimalGlobalStabilityFormulaConditionFullM` (each disjunct: min of the linear-stability bound and a general-m entropy or signal-energy bound, at the canonical eventual-box constants); not the printed χ**,1, χ**,2 |
| Theorem 2.5 | [`Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_critical_EventualGlobalStabilityFormula`](Chemotaxis/Paper3/IntervalDomainMMinimalCriticalGlobal.lean) | beyond paper: eventual form (orbit-dependent constants), m = 2, general-m condition `…FullM` plus `CriticalMinimalLpAdmissibility` |
| Theorem 2.5 | [`Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_supercritical_smallSensitivity`](Chemotaxis/Paper3/IntervalDomainMSupercriticalSmallSensitivity.lean) | beyond paper: eventual form, every m > 1, conditional on a basin radius δ (`IntervalDomainMMinimalSupBasinRadius`, a hypothesis about all solutions starting δ-close to u*) and χ₀ below the δ-dependent threshold; the radius is discharged existentially only in `intervalDomainM_supercritical_smallSensitivity_exists_threshold` |
| Theorem 2.5 | [`Chemotaxis.Paper3.intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula`](Chemotaxis/Paper3/IntervalDomainTheorem25Eventual.lean) | eventual form with orbit-dependent C, rate, t₀, m = 1 `intervalDomain`; printed threshold shape with λ* replaced by 1 (< π², so a smaller threshold) and u₀(u*), v₀(u*) replaced by the canonical eventual-box constants (`Classical.choose`) |
| Lemma 3.1 | [`Chemotaxis.Paper3.Lemma_3_1.holds`](Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean) | not formalized: tautological: the conclusion `∀ T > 0, D.classicalRegularity T u v` is a field of the solution predicate; the printed uniform Hölder and C^{k,ℓ} bounds on [1, ∞) × Ω are not stated |
| Lemma 3.2 | [`Chemotaxis.Paper3.intervalDomain_paper3_Lemma_3_2_of_concreteCompactnessData`](Chemotaxis/Paper3/IntervalDomainPersistenceCriteria.lean) | not formalized: assumed, not proved: the package field `compact : TimeTranslateCompactnessRaw` is the lemma's conclusion; linear-flux `intervalDomain` |
| Lemma 3.3 | [`Chemotaxis.Paper3.intervalDomain_Lemma_3_3_for_concreteStabilityNorms_of_initialContinuityRaw`](Chemotaxis/Paper3/IntervalDomainStabilityChain.lean) | not formalized: assumed, not proved: the hypothesis `IntervalDomainInitialContinuityRaw` unfolds to the conclusion (proof is `simpa` with the definitions) |
| Lemma 3.4 | [`Chemotaxis.Paper3.intervalDomain_Lemma_3_4_of_upperEnvelope_eq_supNorm`](Chemotaxis/Paper3/IntervalDomainStabilityChain.lean) | for every compactness package whose envelope is the sup norm; linear-flux `intervalDomain`, stated only for positive global bounded solutions (printed: every solution on (0, Tmax)) |
| Lemma 3.5 | [`Chemotaxis.Paper3.intervalDomain_paper3_Lemma_3_5_of_concreteCompactnessData`](Chemotaxis/Paper3/IntervalDomainPersistenceCriteria.lean) | not formalized: assumed, not proved: the package field `minimalUpper` is the lemma's conclusion |
| Corollary 5.1 | [`Chemotaxis.Paper3.Corollary_5_1_nonminimal_exponential_formula_unitInterval_of_raw`](Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean) | not formalized: part (2) only, assumed: the hypothesis `ConvergenceToExponentialNonminimalRaw` is part (2)'s conclusion for every orbit; parts (1) and (3) not stated |
| Lemma 7.1 | [`Chemotaxis.Paper3.intervalDomain_paper3_Lemma_7_1_of_concreteCompactnessData`](Chemotaxis/Paper3/IntervalDomainPersistenceCriteria.lean) | not formalized: assumed, not proved: the package field `resolvent` is the lemma's conclusion, about the abstract field `K.neumannResolventGradientBound`, not the concrete Neumann resolvent |
| Lemma A.1 | [`Chemotaxis.Paper3.intervalDomain_Lemma_A_1_of_spectralSemigroupOrbitBound`](Chemotaxis/Paper3/IntervalDomainSectorial.lean) | near-identity: the hypothesis is the conclusion with `C·exp(−rate·t)` replaced by `C·‖P₀ᶜ e^{tΔ}‖`; a specialization to the chemotaxis system, not the printed abstract sectorial theorem (Henry 5.1.1); all-time C¹ bound from `N.xpSigmaDistance`-small data for an arbitrary norm package `N` |
| Lemma A.2 | [`Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.intervalDomain_CorrectedLemma_A_2`](Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean) | corrected, same content as Part I Lemma 2.1 |
| Lemma A.3 | [`Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.intervalDomain_CorrectedLemma_A_3`](Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean) | corrected, same content as Part I Lemma 2.2 |
| Lemma A.4 | [`Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.intervalDomain_CorrectedLemma_A_4`](Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean) | corrected, same content as Part I Lemma 2.3 |
| Lemma A.5 | [`Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_4`](Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean) | no separate Paper 3 statement; the same degenerate L^q bound as the Part I Lemma 2.4 row (the fractional norm of the concrete data is the plain L^q norm, so σ does not enter), not the printed fractional estimate |
| Lemma A.6 | [`Chemotaxis.Paper3.Lemma_A_6_direct`](Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean) | faithful |
| Lemma A.7 | [`Chemotaxis.Paper3.Lemma_A_7_of_raw_threshold_comparisons`](Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean) | not formalized: identity (proof `:= hraw`): the hypothesis is the conclusion, for an abstract constants package; the concrete comparisons are `chiStrong{1,2,3,4}Formula_le_paperCriticalSensitivity` (not roots) |
| Lemma A.8 | [`Chemotaxis.Paper3.Lemma_A_8_of_raw_threshold_comparisons`](Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean) | not formalized: identity (proof `:= hraw`): the hypothesis is the conclusion, for an abstract constants package |

### Errata evidence

| Item | Lean declaration | Scope |
|---|---|---|
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.Theorem_1_2_amended`](Chemotaxis/Paper1/Theorem12Corrected.lean) | corrected statement (definition) |
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.Theorem_1_3_amended`](Chemotaxis/Paper1/Theorem13Corrected.lean) | corrected statement (definition) |
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.Theorem_1_2_amended_bounded`](Chemotaxis/Paper1/Theorem13Corrected.lean) | corrected bounded-class statement (definition) |
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.weight_kappa_not_between_perturbed_roots`](Chemotaxis/Paper1/Theorem12RootObstruction.lean) | proof gap: root-window obstruction |
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.weight_kappa_lt_rootMinus`](Chemotaxis/Paper1/Theorem12RootObstruction.lean) | proof gap: κ < κ⁻ |
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.weight_positive_inside_stated_weight_window`](Chemotaxis/Paper1/Theorem12RootObstruction.lean) | proof gap inside the stated window |
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.weightRootMinus`](Chemotaxis/Paper1/Theorem12RootObstruction.lean) | corrected lower root (definition) |
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.weight_printed_decay_factor_tendsto_atTop`](Chemotaxis/Paper1/Theorem12RootObstruction.lean) | printed decay factor has the wrong sign |
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.weight_corrected_decay_factor_tendsto_zero`](Chemotaxis/Paper1/Theorem12RootObstruction.lean) | corrected decay factor |
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.laboratoryWeightedL2Energy_eq_exp_mul_coMoving`](Chemotaxis/Paper1/Theorem12LaboratoryWeightedEnergy.lean) | laboratory vs co-moving weight differ by exp(2ηct) |
| TW Thm 1.2–1.3 (E1) | [`Chemotaxis.Paper1.coordinate_weight_mismatch_nonvacuous`](Chemotaxis/Paper1/Theorem12LaboratoryWeightedEnergy.lean) | concrete coordinate-mismatch witness |
| TW Lemma 4.2 (E2) | [`Chemotaxis.Paper1.not_Lemma_4_2`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | refutation of the Lean `Lemma_4_2` Prop. That Prop uses the true frozen operator `frozenWaveOperator` and the older D-threshold constant `subsolutionK`, not the printed A(W;u) and K. The printed part (2) fails by the same mechanism (ERRATA.tex:246-276), but the printed statement is not the Lean statement. |
| TW Lemma 4.1 (interface) | [`Chemotaxis.Paper1.not_Lemma_4_1`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | refutation of an over-strong Lean interface, not a paper erratum |
| TW Lemma 4.1 (interface) | [`Chemotaxis.Paper1.not_differentiableAt_upperBarrier_of_interface`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | interface finding, not a paper erratum |
| TW Lemma 2.1 (interface) | [`Chemotaxis.Paper1.not_forall_Lemma_2_1`](Chemotaxis/Paper1/TravelingWaveEstimates.lean) | interface finding, not a paper erratum |
| CRS-I Thm 1.2 (E3) | [`Chemotaxis.Paper2.not_Theorem_1_2_intervalDomain_of_a_pos_b_zero`](Chemotaxis/Paper2/IntervalDomainTheorem12Refutation.lean) | refutation for a > 0, b = 0 |
| CRS-I Thm 1.2 (E3) | [`Chemotaxis.Paper2.CorrectedTheorem_1_2`](Chemotaxis/Paper2/GlobalExistenceCriteria.lean) | corrected statement (definition) |
| CRS-I Thm 1.3 (E4) | [`Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.CorrectedTheorem_1_3_OneDimensional`](Chemotaxis/Paper2/IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence.lean) | corrected statement (definition), χ₀ > 0 only, on `intervalDomainM` |
| CRS-I Thm 1.3 (interface) | [`Chemotaxis.Paper2.IntervalDomainTheorem13MinimalHypotheses.not_IntervalDomainTheorem13CriterionData_of_real_regime`](Chemotaxis/Paper2/IntervalDomainTheorem13MinimalHypothesesForCaseIV.lean) | interface finding, not a paper erratum |
| CRS-I Prop 1.1 (E5) | [`Chemotaxis.Paper2.IntervalDomainCorrectedProposition11.not_finiteHorizonAlternativeForAllSolutions_of_positive_equilibrium`](Chemotaxis/Paper2/IntervalDomainCorrectedProposition11.lean) | witness against the over-literal producer |
| CRS-I Prop 1.1 (E5) | [`Chemotaxis.Paper2.IntervalDomainMContinuation.CorrectedProposition_1_1_intervalDomainM`](Chemotaxis/Paper2/IntervalDomainMMaximalContinuationAlternative.lean) | corrected statement (definition) |
| CRS-I Lemma 2.7 (E6) | [`Chemotaxis.Paper2.IntervalDomainLemma27Counterexample.not_Lemma_2_7_intervalDomain`](Chemotaxis/Paper2/IntervalDomainLemma27CounterexampleAndMass.lean) | refutation (u = t⁻¹) |
| CRS-II Thm 2.1(1) (E7) | [`Chemotaxis.Paper3.not_Theorem_2_1_part1_intervalDomain_pureDecay`](Chemotaxis/Paper3/IntervalDomainPersistencePart1StatementObstruction.lean) | refutation for a = 0 < b |
| CRS-II Thm 2.1(1) (E7) | [`Chemotaxis.Paper3.Theorem_2_1_part1_corrected`](Chemotaxis/Paper3/IntervalDomainPersistencePart1StatementObstruction.lean) | corrected statement (definition) |
| CRS-II Thms 2.2–2.5 (E8) | [`Chemotaxis.Paper3.not_intervalDomain_Theorem_2_5_original_allTime`](Chemotaxis/Paper3/IntervalDomainSectorialCorrectedObstruction.lean) | concrete instance of the interface refutation above (re-anchored v(0)), not of the printed rough-data obstruction |
| CRS-II Thms 2.2–2.5 (E8) | [`Chemotaxis.Paper3.not_intervalDomain_Theorem_2_5_of_stabilityCondition`](Chemotaxis/Paper3/IntervalDomainSectorialCorrectedObstruction.lean) | interface refutation: the Lean all-time predicate fails because the solution predicate leaves the stored slice v(0) unconstrained (orbit u ≡ u* with v(0) re-anchored to v* + A + 2), not the printed rough-data mechanism u₀,N = u* + N^{-1/2} cos(Nπx) |
| CRS-II Thms 2.2–2.5 (E8) | [`Chemotaxis.Paper3.EventualExponentialC1ConvergenceWith`](Chemotaxis/Paper3/EventualExponentialStability.lean) | eventual C¹ convergence predicate used by the headlines (definition) |
| CRS-II Thm 2.5 (counterexample) | [`Chemotaxis.M3Counterexample.minimal_equilibrium_global_stability_false_m3_elliptic`](Chemotaxis/Paper3/MinimalSteadyWACounterexample.lean) | counterexample for the parabolic–elliptic system (headline): global stability fails for an m = 3 tuple below the linear threshold |
| CRS-II Thm 2.5 (counterexample) | [`Chemotaxis.M3Counterexample.minimal_equilibrium_global_stability_false_m3`](Chemotaxis/Paper3/MinimalSteadyWACounterexample.lean) | the same counterexample for the fully parabolic system (`V_t = V_xx - V + U`) |
| CRS-II Thm 2.5 (counterexample) | [`Chemotaxis.M3Counterexample.exists_nonconstant_minimal_steady_below_threshold_m3`](Chemotaxis/Paper3/MinimalSteadyWACounterexample.lean) | the nonconstant steady state behind it |

### Implied statements

Each declaration below is implied by another row of the tables above (or by a kept root), checked by a short `example` in [`docs/refactor/dominance/checks.lean`](docs/refactor/dominance/checks.lean), and therefore has no row of its own. The [root inventory](docs/refactor/ROOTS.md) gives the one-line argument for each.

- `Chemotaxis.Paper1.Proposition_1_1_negative_branch` is implied by `Chemotaxis.Paper1.paper1_Proposition_1_1_quotient_threshold`.
- `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_nonpos_paperDatum` is implied by `Chemotaxis.Paper1.paper1_Theorem_1_2_paperDatum_of_chi_lt_half`.
- `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical` is implied by `Chemotaxis.Paper1.paper1_Theorem_1_2_paperDatum_of_chi_lt_half`.
- `Chemotaxis.Paper1.Theorem_1_3_amended_chi_nonpos` is implied by `Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half`.
- `Chemotaxis.Paper1.Theorem_1_3_amended_chi_neg` is implied by `Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half`.
- `Chemotaxis.Paper1.Theorem_1_3_amended_chi_pos_of_lt_half` is implied by `Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half`.
- `Chemotaxis.Paper1.modifiedSemigroup_paper1_L1_Linfty_smoothing_abs` is implied by `Chemotaxis.Paper1.heatSemigroup_paper1_L1_Linfty_smoothing_abs`.
- `Chemotaxis.Paper1.paper1_Lemma_2_5` is implied by `Chemotaxis.Paper1.lemma_2_5`.
- `Chemotaxis.Paper1.Lemma_4_2_chi_zero_strengthened_direct` is implied by `Chemotaxis.Paper1.Lemma_4_2_chi_zero_subsolutions_of_D_ge_one`.
- `Chemotaxis.Paper1.Lemma_5_1_arbitrary_wave` is implied by `Chemotaxis.Paper1.Lemma_5_1_arbitrary_wave_full_conclusion`.
- `Chemotaxis.Paper1.paper1_Lemma_5_3` is implied by `Chemotaxis.Paper1.Lemma_5_3.holds`.
- `Chemotaxis.Paper1.Lemma_5_3_arbitrary_profiles` is implied by `Chemotaxis.Paper1.Lemma_5_3.holds`.
- `Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNeg_of_positive_logistic` is implied by `Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic`.
- `Chemotaxis.Paper2.paper2_theorem_1_1_intervalDomain_chiZero_strictLogistic` is implied by `Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic`.
- `Chemotaxis.Paper2.IntervalDomainTheorem12SlowBranchClosure.correctedTheorem12_intervalDomainM_model` is implied by `Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM`.
- `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_caseIV_all_m` is implied by `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM` and `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_of_m_lt_one` (jointly).
- `Chemotaxis.Paper2.IntervalSharpSemigroupLogisticConditions.Theorem_1_3_intervalDomainM_caseIV_with_paperConstants` is implied by `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM`.
- `Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_4_interval_full_q_sigma_zero` is implied by `Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_3_interval_full_q`.
- `Chemotaxis.Paper2.Lemma_2_5_sharp_bound` is implied by `Chemotaxis.Paper2.Lemma_2_5_full_statement`.
- `Chemotaxis.Paper3.Theorem_2_1_part1_corrected_intervalDomainM` is implied by `Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM`.
- `Chemotaxis.Paper3.Theorem_2_1_part2_intervalDomainM` is implied by `Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM`.
- `Chemotaxis.Paper3.Theorem_2_1_part3_intervalDomainM` is implied by `Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM`.
- `Chemotaxis.Paper3.Theorem_2_1_part4_intervalDomainM_physicalMass` is implied by `Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM`.
- `Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_concrete` is implied by `Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum`.
- `Chemotaxis.Paper3.intervalDomain_Theorem_2_3_EventualGlobalStability` is implied by `Chemotaxis.Paper3.intervalDomainM_Theorem_2_3_EventualGlobalStability`.
- `Chemotaxis.Paper3.intervalDomain_Theorem_2_4_EventualGlobalStabilityFormula` is implied by `Chemotaxis.Paper3.intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula`.
- `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_minimal1_EventualGlobalStabilityFormula` is implied by `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula`.
- `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_minimal2_EventualGlobalStabilityFormula` is implied by `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula`.
- `Chemotaxis.Paper1.paper1_lower_subsolution_gap_not_Lemma_4_2` is implied by `Chemotaxis.Paper1.not_Lemma_4_2`.
- `Chemotaxis.Paper2.not_Theorem_1_2_intervalDomain_when_a_pos_b_zero` is implied by `Chemotaxis.Paper2.not_Theorem_1_2_intervalDomain_of_a_pos_b_zero`.
- `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_caseIVGuardCounter` is implied by `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_of_m_lt_one`.
- `Chemotaxis.Paper1.farLeft_floor_arbitraryFrame_false_chi_zero` is implied by `Chemotaxis.Paper1.exists_genuine_convectiveEscape_counterexample_chi_zero`.
- `Chemotaxis.M3Counterexample.minimalSensitivitySecondJet_neg` is implied by `Chemotaxis.M3Counterexample.minimalSensitivitySecondJet_eq`.
- `Chemotaxis.SlowChemotaxis.exists_datum_liminf_infValue_eq_zero` is implied by `Chemotaxis.SlowChemotaxis.exists_datum_finite_time_vanishing`.
- `Chemotaxis.HigherDim.finite_time_vanishing` is implied by `Chemotaxis.HigherDim.no_solution_past`.

## Beyond the papers

The [`research_notes/`](research_notes/) directory records two sharp-limit results.
Each has a standalone mathematical edition and a formalization companion:

- Far-left threshold `χ = 4`:
  [`mathematical PDF`](research_notes/FARLEFT_CHI4_MATHEMATICAL.pdf),
  [`formalization PDF`](research_notes/FARLEFT_CHI4_RESOLUTION.pdf), and
  [`summary`](research_notes/FARLEFT_CHI4_RESOLUTION.md).
- General-`m` stability and the exact `m = 3` subcritical steady obstruction:
  [`mathematical PDF`](research_notes/GENERAL_M_STABILITY_MATHEMATICAL.pdf),
  [`formalization PDF`](research_notes/GENERAL_M_STABILITY_RESOLUTION.pdf), and
  [`summary`](research_notes/GENERAL_M_STABILITY_RESOLUTION.md).

## Repository layout

- `Chemotaxis/Paper1/`, `Chemotaxis/Paper2/`, `Chemotaxis/Paper3/`: paper-specific
  formalizations.
- `Chemotaxis/Analysis/` and `Chemotaxis/PaperOne/` contain dispersal and whole-line estimates.
- `Chemotaxis/SlowChemotaxis/` and `Chemotaxis/HigherDim/` cover vanishing and local existence.
- `Chemotaxis/PDE/`, `Chemotaxis/Wiener/`: shared analytic infrastructure.
- [Chemotaxis.lean](Chemotaxis.lean) imports the trilogy, shared estimates and slow chemotaxis results.
- [ShiftingHabitat.lean](ShiftingHabitat.lean) imports the 16 modules in
  [ShiftingHabitat/](ShiftingHabitat/) on competition in a shifting habitat.
  They use the dispersal kernel and convolution results from `Chemotaxis`.
  See the [model and theorem guide](docs/shifting-habitat/README.md).
- `ERRATA_MATHEMATICAL.pdf`, `ERRATA_MATHEMATICAL.tex`: standalone mathematical
  errata.
- `ERRATA.pdf`, `ERRATA.tex`, `ERRATA.md`: formalization-aware statement audit
  and public index.
- `research_notes/`: detailed PDF/LaTeX notes and summaries for results beyond the papers.
- `papers/`: the three source papers.
