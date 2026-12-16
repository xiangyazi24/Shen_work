# Roots of the refactor

Names and paths use the current libraries. Import status refers to the original umbrella.

Baseline commit `26bc8cb2` (branch `refactor`). Charter: `docs/refactor/PLAN.md` lines 9–14, `README.md`, `ERRATA.md`, `ERRATA.tex`, `research_notes/`, and the three papers in `papers/`.

Paper abbreviations in the source column: TW = `papers/shen-traveling-waves.pdf`, CRS-I = `papers/chen-ruau-shen-boundedness-global-existence.pdf`, CRS-II = `papers/chen-ruau-shen-persistence-stabilization.pdf` (page numbers of the PDF). Lean paths are relative to the repository root. Line numbers refer to the baseline. Error codes E1–E8 are the section labels of `ERRATA.tex`.

Every name below was checked against its `theorem`/`def`/`structure` line and the enclosing `namespace` blocks. Each paper item lists the headline declaration(s) only; route lemmas and conditional wrappers are not roots, except where they are the only statement of a paper item.

Roots whose module is outside the original umbrella import closure at `26bc8cb2` are marked "(outside the baseline import closure)".

Status labels were audited against the Lean statements and the printed items (`docs/refactor/dominance/AUDIT.md`, section "Label audit"). A label starting `not formalized:` marks a root whose statement carries no content (its hypothesis is its conclusion, the hypothesis is false, or the statement is a tautology). Every root of an item with more than one root ends with `class: headline | dominated-by X | distinct | auxiliary`. Every `dominated-by X` claim was compiled (`docs/refactor/dominance/checks.lean`, 2026-12-15); the dominated roots are no longer rows of the tables above and are listed in the final section "Demoted roots".

## Paper 1: Shen, traveling waves (`papers/shen-traveling-waves.pdf`, Lean `Chemotaxis/Paper1`)

| Paper item | Lean declaration | File:baseline line | Status | Charter source |
|---|---|---|---|---|
| Proposition 1.1 | `Chemotaxis.Paper1.paper1_Proposition_1_1_quotient_threshold` | `Chemotaxis/Paper1/WholeLineChiLargeContinuationBootstrap.lean:28` | unconditional for the committed encoding `Proposition_1_1`, whose positive-critical threshold min((m+γ−1)/(2m−1), (m+γ−1)/(γ−1)) is never wider than the printed min((2m−1)/(m−1), (m+γ−1)/(γ−1)) and is often strictly narrower: the first ratio is mis-transcribed (m = γ = 2 gives χ < 1, printed χ < 3) and the window is empty at γ = 1. The printed critical window is not fully covered. class: headline | TW p.6; README.md:55 |
| Proposition 1.1 | `Chemotaxis.Paper1.proposition11_quotient_threshold_vacuous_at_gamma_one` | `Chemotaxis/Paper1/Proposition11PositiveErrata.lean:67` | encoding audit: committed threshold differs from the printed one at m = 2, γ = 1; class: auxiliary | TW p.6; README.md:55 |
| Proposition 1.1 | `Chemotaxis.Paper1.paper1PositiveCriticalThreshold_iff_exists_admissible_exponent` | `Chemotaxis/Paper1/Proposition11PositiveErrata.lean:125` | printed (division-free) threshold, characterization; class: auxiliary | TW p.6; README.md:55 |
| Proposition 1.2 | `Chemotaxis.Paper1.Proposition_1_2.holds` | `Chemotaxis/Paper1/Proposition12BothSigns.lean:20` | faithful, no carried hypothesis | TW p.7; README.md:57 |
| Theorem 1.1 | `Chemotaxis.Paper1.Theorem_1_1.holds` | `Chemotaxis/Paper1/Theorem11TravelingWaves.lean:12` | faithful up to the wave predicate: `IsTravelingWave` states the profile ODEs with `deriv`/`iteratedDeriv` but not differentiability of U, V, and the construction's `TravelingWaveRegularity` is dropped from the conclusion; both sign branches constructed; class: headline | TW p.7; README.md:51 |
| Theorem 1.1 | `Chemotaxis.Paper1.Theorem_1_1.exists_positive_wave` | `Chemotaxis/Paper1/Theorem11TravelingWaves.lean:29` | non-vacuity witness (constructed wave positive at 0); class: auxiliary | TW p.7; README.md:51 |
| Theorem 1.2 | `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_neg_of_stable_regime` | `Chemotaxis/Paper1/Theorem12NegativeChiStability.lean:79` | corrected per ERRATA E1 (weight window from `weightRootMinus`, co-moving weight); χ < 0; existence form only: above a threshold raised to max(·, `cStarLower p`), one constructed regular wave per speed is stable. Stability of every wave satisfying (1.19) is not stated, and the O(\|χ\|^{1/6}) asymptotic does not constrain the threshold used. class: distinct | TW p.8; README.md:62; ERRATA.tex:231 |
| Theorem 1.2 | `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_zero_of_stable_regime` | `Chemotaxis/Paper1/Theorem12ZeroChiStability.lean:42` | corrected per ERRATA E1; χ = 0, critical exponent α = m + γ − 1; existence form only: for each speed above the threshold, one constructed regular wave is stable. Stability of every wave satisfying (1.19) is not stated. class: distinct | TW p.8; README.md:61; ERRATA.tex:230 |
| Theorem 1.2 | `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_pos_of_stable_regime_lt_half_lt_chiStar_critical` | `Chemotaxis/Paper1/Theorem12PositiveChiBelowHalfCritical.lean:33` | corrected per ERRATA E1; 0 < χ < min(1/2, chiStar p), α = m + γ − 1 (printed 1/2 ≤ χ < χ* not covered); existence form only: one constructed regular wave per speed is stable, not every wave satisfying (1.19); the O(\|χ\|^{1/6}) asymptotic does not constrain the threshold used; class: distinct | TW p.8; README.md:60; ERRATA.tex:229 |
| Theorem 1.2 | `Chemotaxis.Paper1.paper1_Theorem_1_2_paperDatum_of_chi_lt_half` | `Chemotaxis/Paper1/WholeLineChiPosStabilityForPaperData.lean:75` | corrected per ERRATA E1, paper's phase space; union χ ≤ 0 or (0 < χ < 1/2 ∧ α = m + γ − 1); waves carry `TravelingWaveRegularity`; the O(\|χ\|^{1/6}) asymptotic does not constrain the threshold used when χ ≠ 0; class: headline | TW p.8; README.md:52 |
| Theorem 1.3 | `Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half` | `Chemotaxis/Paper1/Theorem13ChiPosNatural.lean:117` | corrected (regular wave class, κ₁ > κ⁻); union χ ≤ 0 or 0 < χ < 1/2; the O(\|χ\|^{1/6}) asymptotic of c** does not constrain the threshold used when χ ≠ 0; class: headline | TW p.8; README.md:54 |
| Theorem 1.3 | `Chemotaxis.Paper1.Theorem_1_3_amended.of_bounded_stability` | `Chemotaxis/Paper1/Theorem13Corrected.lean:125` | bridge: corrected stability ⇒ corrected uniqueness; class: auxiliary | TW p.8; README.md:54 |
| Lemma 2.1 | `Chemotaxis.Paper1.Lemma_2_1_concrete_heatSemigroupEstimateData` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:1739` | satisfiability witness for the abstract package only. In this package the 'Lᵖ norm' is the L¹ norm, the 'L^q' and 'L∞' norms are \|u(0)\|, the gradient norm is identically 0 (so (2.2) is trivial), and the semigroup is rescaled by √(4πt)·e^{−t}. None of (2.1)–(2.3) is stated. class: auxiliary | TW p.12; README.md:57 |
| Lemma 2.1 | `Chemotaxis.Paper1.Lemma_2_1_boundedMeasurable_heatSemigroupEstimateData` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:1987` | satisfiability witness for the abstract package only. In this package the 'Lᵖ norm' is a chosen sup bound, the 'L^q' and 'L∞' norms are \|u(0)\|, the gradient norm is identically 0, and the semigroup carries an extra e^{−t}. None of (2.1)–(2.3) is stated. class: auxiliary | TW p.12; README.md:57 |
| Lemma 2.1 | `Chemotaxis.Paper1.heatSemigroup_paper1_L1_Linfty_smoothing_abs` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:1189` | L¹→L∞ smoothing of the undamped e^{tΔ}; p = 1, q = ∞ lies outside the printed range 1 < p ≤ q < ∞, so this is a supporting estimate, not a case of Lemma 2.1; class: headline | TW p.12; README.md:57 |
| Lemma 2.1 | `Chemotaxis.Paper1.deriv_modifiedSemigroup_paper1_L1_Linfty_smoothing_abs` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:1435` | L¹→L∞ gradient smoothing of e^{t(Δ−1)}; class: distinct | TW p.12; README.md:57 |
| Lemma 2.2 | `Chemotaxis.Paper1.Lemma_2_2_direct` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:2047` | (2.7) faithful; (2.6) holds by definition: `Psi` is defined as the kernel integral, so its identification with (2.5) and with the solution of (2.4) is not part of this row; class: headline | TW p.12; README.md:57 |
| Lemma 2.2 | `Chemotaxis.Paper1.Lemma_2_2_embedding_estimate` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:2089` | supplementary bound ∃ C, \|Ψ(·;u,λ,μ)\| ≤ C for bounded u; printed Lemma 2.2 states only (2.6)–(2.7); class: distinct | TW p.12; README.md:57 |
| Lemma 2.3 | `Chemotaxis.Paper1.Lemma_2_3_direct` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:2099` | faithful | TW p.12; README.md:57 |
| Lemma 2.4 | `Chemotaxis.Paper1.Lemma_2_4_direct` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:2143` | faithful | TW p.12; README.md:57 |
| Lemma 2.5 | `Chemotaxis.Paper1.lemma_2_5` | `Chemotaxis/Paper1/Lemma25Estimates.lean:983` | same statement, direct proof; class: headline | TW p.13; README.md:57 |
| Lemma 4.1 | `Chemotaxis.Paper1.Lemma_4_1_strengthened_away_from_interface_direct` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:8490` | modified form, not the printed statement. It uses the true frozen operator `frozenWaveOperator`, not the paper's A(W;u) (`paperWaveOperator`), and asserts the min-barrier inequality only off the interface, so W = M is covered only on x < −ln M/κ, not on ℝ. The χ ≤ 0 branch carries the plateau source bound V ≤ u^γ and replaces 'c > c*, M ≤ M_{χ,κ,m,γ}' by γκ < 1, κm ≤ 1 and an explicit M-bound. The χ ≥ 0 branch adds mκ ≤ 1. The Lean `Lemma_4_1` Prop over-states the paper and is refuted (`not_Lemma_4_1`, interface finding). | TW p.24; README.md:57; ERRATA.tex:530 |
| Lemma 4.2 | `Chemotaxis.Paper1.PaperLemma_4_2_paperWaveOperator_of_conditions` | `Chemotaxis/Paper1/WaveLemma42Paper.lean:1852` | printed part (1), the exponential lower barrier for the paper operator A, restricted to χ ≤ 0 and α ≤ m + γ − 1 with the extra hypothesis D ≥ 1; part (2), the E2 erratum, is not covered here; class: headline | TW p.27; ERRATA.md:33-39; ERRATA.tex:294 |
| Lemma 4.2 | `Chemotaxis.Paper1.PaperLemma_4_2_positive_paperWaveOperator_of_conditions` | `Chemotaxis/Paper1/WaveLemma42Paper.lean:3338` | printed part (1), the exponential lower barrier for the paper operator A, restricted to 0 ≤ χ < min(1/2, χ*) and α = m + γ − 1 with the extra hypothesis D ≥ 1; part (2) not covered; class: distinct | TW p.27; ERRATA.md:33-39 |
| Lemma 4.2 | `Chemotaxis.Paper1.constant_subsolution_frozenWaveOperator_nonneg_of_half_bound_trap` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:6872` | corrected per ERRATA E2: constant branch under abs(χ)·M^γ ≤ 1/2, 0 < d ≤ 1/2; class: distinct | TW p.27; ERRATA.tex:295 |
| Lemma 4.2 | `Chemotaxis.Paper1.Lemma_4_2_chi_zero_subsolutions_of_D_ge_one` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:7147` | χ = 0 slice of both parts, with the extra hypothesis D ≥ 1; class: distinct | TW p.27; ERRATA.tex:296 |
| Lemma 5.1 | `Chemotaxis.Paper1.Lemma_5_1_arbitrary_wave_full_conclusion` | `Chemotaxis/Paper1/Lemma51ArbitraryWaveFull.lean:288` | (1) faithful. (2) U′ → 0 at ±∞ is carried by the hypothesis `TravelingWaveRegularity.deriv_U_tendszero`, not proved. (3) and (4) appear only as existential constants (∃ B; ∃ B1 B2), not the explicit printed bounds (5.3)–(5.4), and the proof of (3) uses the regularity hypothesis alone. Arbitrary regular wave with identified resolver. class: headline | TW p.34; README.md:57 |
| Lemma 5.2 | `Chemotaxis.Paper1.Lemma_5_2_arbitrary_monotone_wave` | `Chemotaxis/Paper1/Lemma52ArbitraryMonotoneWave.lean:9` | not formalized: trivial as stated: the carried hypothesis U′ ≤ 0 (absent from the paper) gives U′/U ≤ 0 < B for every B > 0. The printed bound U_x/U ≤ M̂ for arbitrary stationary solutions is not stated. | TW p.38; README.md:57 |
| Lemma 5.3 | `Chemotaxis.Paper1.Lemma_5_3.holds` | `Chemotaxis/Paper1/Lemma53Full.lean:1130` | same, Green-kernel proof; class: headline | TW p.40; README.md:57 |

Paper 1 items not stated as printed: Lemma 2.1 (the printed Lᵖ→L^q heat-semigroup estimates) appears only as instances of the abstract package `Lemma_2_1` and as the L¹→L∞ smoothing estimates above. Theorems 1.2 and 1.3 in the printed positive range 1/2 ≤ χ < χ* (paper (1.17)) have no Lean statement.

## Paper 2: Chen–Ruau–Shen I, boundedness and global existence (`papers/chen-ruau-shen-boundedness-global-existence.pdf`, Lean `Chemotaxis/Paper2`)

| Paper item | Lean declaration | File:baseline line | Status | Charter source |
|---|---|---|---|---|
| Proposition 1.1 | `Chemotaxis.Paper2.IntervalDomainMContinuation.correctedProposition_1_1_intervalDomainM` | `Chemotaxis/Paper2/IntervalDomainMMaximalContinuationAlternative.lean:374` | corrected per ERRATA E5 (alternative on the maximal continuation), interval, general m; class: headline | CRS-I p.6; ERRATA.md:59-62; ERRATA.tex:411 |
| Proposition 1.1 | `Chemotaxis.Paper2.IntervalDomainCorrectedProposition11.correctedProposition_1_1_local_part_allExponents` | `Chemotaxis/Paper2/IntervalDomainCorrectedProposition11.lean:100` | local-existence part on the linear-flux `intervalDomain` (m does not enter the equation), all α, γ > 0; class: distinct | CRS-I p.6; ERRATA.tex:411 |
| Theorem 1.1 | `Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic` | `Chemotaxis/Paper2/IntervalNonpositiveChiGlobalExistence.lean:50` | weaker than printed, on the linear-flux `intervalDomain` (m enters only through the guard 1 ≤ m, not the equation) for χ₀ ≤ 0 with a, b > 0 and α, γ ≥ 1: `Tmax` is some positive time, not the maximal existence time, so the bound (1.21) is asserted only on (0, Tmax); for m ≥ 1 the solution is global but the bound is not asserted for all t > 0; the a = b = 0 branch is vacuous here; class: headline | CRS-I p.7; README.md:66 |
| Theorem 1.2 | `Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM` | `Chemotaxis/Paper2/IntervalDomainMTheorem12GlobalBoundsAndExistence.lean:109` | corrected per ERRATA E3, same statement `CorrectedTheorem_1_2 intervalDomainM p`; class: headline | CRS-I p.8; README.md:67 |
| Theorem 1.2 | `Chemotaxis.Paper2.IntervalDomainTheorem12SlowBranchClosure.Theorem_1_2_intervalDomain_of_logistic_guard` | `Chemotaxis/Paper2/IntervalDomainTheorem12SlowBranchClosure.lean:108` | legacy `Theorem_1_2` under the guard a = 0 ∨ b > 0 on the linear-flux interval: the m = 1 branch is the printed global bounded statement; the 0 < m < 1 branch asserts only a bounded classical solution on some positive time interval (local existence), not (1.23) for the maximal solution; class: distinct | CRS-I p.8; ERRATA.md:52; ERRATA.tex:339 |
| Theorem 1.3 | `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM` | `Chemotaxis/Paper2/IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence.lean:143` | corrected per ERRATA E4 (exponent guard in alternative (iv)), general-m interval `intervalDomainM`, N = 1, χ₀ > 0 only (χ₀ ≤ 0 is covered for m ≥ 1 by the separate χ₀ ≤ 0 row); class: headline | CRS-I p.8; README.md:68 |
| Theorem 1.3 | `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_of_m_lt_one` | `Chemotaxis/Paper2/IntervalDomainTheorem13MLtOneClosure.lean:78` | m < 1 branch of the legacy `Theorem_1_3` form, for every constant record: only a bounded classical solution on some positive time interval (local existence), not (1.23) for the maximal solution; class: distinct | CRS-I p.8; ERRATA.tex:387 |
| Theorem 1.3 | `Chemotaxis.Paper2.IntervalDomainMChiNonpos.Theorem_1_3_intervalDomainM_chiNonpos_m_ge_one` | `Chemotaxis/Paper2/IntervalDomainMChiNonposGlobalExistence.lean:15` | χ₀ ≤ 0, m ≥ 1; class: distinct | CRS-I p.8; README.md:68 |
| Lemma 2.1 | `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_1` | `Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:89` | degenerate first conjunct: the semigroup is the zeroth-reflection helper operator (not e^{-tA}, A = −Δ + µ) and its fractional norm is the plain `L^q` norm, so (2.1) reduces to a σ-free `L^q` bound with no t^{-σ} smoothing and no decay; (2.2) and the exponential decay are stated only in the `L²` cosine-coefficient model; class: distinct | CRS-I p.14; README.md:70 |
| Lemma 2.1 | `Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData.Lemma_2_1_intervalDomain_sharp` | `Chemotaxis/Paper2/IntervalDomainSharpSemigroupEstimateData.lean:441` | sharp q = 2 form; class: headline | CRS-I p.14; README.md:70 |
| Lemma 2.1 | `Chemotaxis.Paper2.IntervalFullKernelFullQSmoothing.Lemma_2_1_interval_full_q_sigma_zero` | `Chemotaxis/Paper2/IntervalFullKernelFullQSmoothing.lean:610` | full-q, σ = 0 branch; class: distinct | CRS-I p.14; README.md:70 |
| Lemma 2.2 | `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_2` | `Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:123` | not formalized: degenerate: embedding and fractional norms of the concrete data are both the plain `L^q` norm, so the statement is `‖u‖_q ≤ C‖u‖_q` (trivially true); not the printed Sobolev/Hölder embedding; class: distinct | CRS-I p.14; README.md:70 |
| Lemma 2.2 | `Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData.Lemma_2_2_intervalDomain_sharp` | `Chemotaxis/Paper2/IntervalDomainSharpSemigroupEstimateData.lean:498` | sharp q = 2 Hölder branch; class: headline | CRS-I p.14; README.md:70 |
| Lemma 2.3 | `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_3` | `Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:139` | weaker than printed: an `L^q` bound for the derivative of the half-line reflected (zeroth-reflection helper) heat operator with factor `heatGradientL1LinftyFactor t` = 1/(2√π t), no exponential decay; printed (2.4) has (1 + t^{-1/2}) e^{-(λ₁+µ)t} for e^{-tA}∇·; class: distinct | CRS-I p.14; README.md:70 |
| Lemma 2.3 | `Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_3_interval_full_q` | `Chemotaxis/Paper2/IntervalFullKernelFullQGradient.lean:161` | full-q form with the shift carried by the operator: the e^{-ωt} factor on both sides cancels, so this is ‖∂ₓS(t)f‖_q ≤ C(1 + t^{-1/2})‖f‖_q; the printed spectral-gap gain e^{-λ₁t} is not asserted; class: headline | CRS-I p.14; README.md:70 |
| Lemma 2.4 | `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_4` | `Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:156` | degenerate: the fractional norm of the concrete data is the plain `L^q` norm, so σ does not enter; this is an `L^q` bound for the derivative of the half-line reflected heat operator, not the printed `A^σ` estimate; class: distinct | CRS-I p.14; README.md:70 |
| Lemma 2.5 | `Chemotaxis.Paper2.Lemma_2_5_full_statement` | `Chemotaxis/Paper2/GlobalExistenceCriteria.lean:2072` | faithful (sharp constant, equality at v = 1/β); class: headline | CRS-I p.20 |
| Lemma 2.6 | `Chemotaxis.Paper2.IntervalDomainLemma26ContinuousLp.Lemma_2_6_intervalDomain_from_continuous_lp_bounds` | `Chemotaxis/Paper2/IntervalDomainLemma26ContinuousLpBounds.lean:89` | not formalized: vacuous: the carried hypothesis (closed-[0, T] continuity of every Lᵖ mass map, for every u satisfying the abstract bootstrap and energy hypotheses) is false, e.g. u(t,x) = 1 for t ≥ T/2 and 0 before; even if granted, the conclusion follows from it alone by the extreme value theorem (seed and energy inequality unused); class: distinct (vacuous) | CRS-I p.20; ERRATA.tex:555 |
| Lemma 2.6 | `Chemotaxis.Paper2.Lemma_2_6_intervalDomain_concrete_terminal` | `Chemotaxis/Paper2/IntervalDomainLem26ConcreteTerminal.lean:43` | classical solutions of the linear-flux interval system, terminal windows [s, T) only, conditional on bootstrap and energy hypotheses; class: headline | CRS-I p.20 |
| Lemma 2.7 | `Chemotaxis.Paper2.IntervalDomainLemma27Counterexample.Lemma_2_7_intervalDomain_from_continuous_bound` | `Chemotaxis/Paper2/IntervalDomainLemma27CounterexampleAndMass.lean:143` | trivial form: carries continuity of the Lᵖ mass on the closed [0, T], including the terminal endpoint T, so the bound follows by the extreme value theorem and the differential inequality is unused (and is encoded with the C₃ term on the left, i.e. −C₃ instead of the printed +C₃) | CRS-I p.27; ERRATA.md:63-66 |
| Corollary 2.1 | `Chemotaxis.Paper2.IntervalDomainCorollary21.intervalDomain_Corollary_2_1_terminalWindow` | `Chemotaxis/Paper2/IntervalDomainCorollary21.lean:48` | terminal-window form on the linear-flux interval (m = 1 flux); the cross-term hypothesis bounds the absolute term ∫u^{p−1}\|uₓ\|\|vₓ\|/(1+v)^β (no χ₀, no sign), stronger than the printed (2.30) with u^{p+m−2} | CRS-I p.21 |
| Proposition 2.1 | `Chemotaxis.Paper2.intervalDomain_Proposition_2_1` | `Chemotaxis/Paper2/IntervalDomainProposition21.lean:383` | faithful on the linear-flux interval `intervalDomain` (m = 1 system), for 1 ≤ p < ∞ (the p = ∞ case of (2.33) is not stated) | CRS-I p.23 |
| Proposition 2.2 | `Chemotaxis.Paper2.intervalDomain_Proposition_2_2` | `Chemotaxis/Paper2/IntervalDomainWeightedGradientEstimate.lean:817` | on the linear-flux interval (m = 1 system), with an existential constant M* > 0 chosen after the solution (it may depend on T, u, v), not the explicit M*(N, p, µ, ν) of (1.18) | CRS-I p.23 |
| Proposition 2.3 | `Chemotaxis.Paper2.intervalDomain_Proposition_2_3` | `Chemotaxis/Paper2/IntervalDomainProposition23.lean:879` | faithful on the linear-flux interval `intervalDomain` (m = 1 system) | CRS-I p.24 |
| Proposition 2.4 | `Chemotaxis.Paper2.intervalDomain_Proposition_2_4` | `Chemotaxis/Paper2/IntervalDomainMass.lean:888` | faithful on the linear-flux interval `intervalDomain` (m = 1 system) | CRS-I p.26 |
| Proposition 2.5 | `Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.Proposition_2_5_intervalDomainM_of_restarted_affine_general` | `Chemotaxis/Paper2/IntervalDomainMRestartedLpLinfGeneral.lean:494` | part (2) only (uniform L∞ bound of u before Tmax), general-m interval; part (1), the bound (2.48) on ‖v‖∞ + ‖∇v‖∞, is not stated; class: headline | CRS-I p.26 |
| Proposition 2.5 | `Chemotaxis.Paper2.IntervalDomainTheorem13MinimalHypotheses.Proposition_2_5_intervalDomain` | `Chemotaxis/Paper2/IntervalDomainTheorem13MinimalHypothesesForCaseIV.lean:194` | linear-flux interval, part (2) only; class: distinct | CRS-I p.26 |
| Lemma 3.1 | `Chemotaxis.Paper2.Lemma31Closure.Lemma_3_1_intervalDomain` | `Chemotaxis/Paper2/IntervalLemma31Closure.lean:941` | faithful on the linear-flux interval `intervalDomain` (m = 1 system), both branches | CRS-I p.28 |
| Lemma 4.1 | `Chemotaxis.Paper2.IntervalDomainLemma41Interpolation.Lemma_4_1_intervalDomain` | `Chemotaxis/Paper2/IntervalDomainLemma41InterpolationEstimates.lean:41` | faithful on the linear-flux interval `intervalDomain` (m = 1 system) | CRS-I p.32 |

Paper 2 items not covered: the a = b = 0 branch of Theorem 1.1 on `intervalDomain` has no unconditional headline (`paper2_chiNonpos_of_positive_logistic` assumes a, b > 0, so that conjunct is vacuous there).

## Paper 3: Chen–Ruau–Shen II, persistence and stabilization (`papers/chen-ruau-shen-persistence-stabilization.pdf`, Lean `Chemotaxis/Paper3`)

| Paper item | Lean declaration | File:baseline line | Status | Charter source |
|---|---|---|---|---|
| Proposition 1.1 | `Chemotaxis.Paper2.IntervalDomainMContinuation.correctedProposition_1_1_intervalDomainM` | `Chemotaxis/Paper2/IntervalDomainMMaximalContinuationAlternative.lean:374` | recalled Part I Prop. 1.1; corrected per ERRATA E5 (same root as Paper 2) | CRS-II p.5 |
| Proposition 1.2 | `Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic` | `Chemotaxis/Paper2/IntervalNonpositiveChiGlobalExistence.lean:50` | recalled Part I Thm 1.1 on the linear-flux `intervalDomain` (flux `u`, the exponent m enters only through the guard 1 ≤ m), a, b > 0 and α, γ ≥ 1 only; the sup bound is stated on (0, Tmax) for some Tmax > 0 (printed: Tmax = ∞, all t > 0); the a = b = 0 conjunct is vacuous | CRS-II p.5 |
| Proposition 1.3 | `Chemotaxis.Paper3.paper3_Proposition_1_3_of_Paper2_Theorem_1_3` | `Chemotaxis/Paper3/PersistenceFromBoundedness.lean:108` | recalled Part I Thm 1.3; bridge from Paper 2 Theorem 1.3 (conditional on it) | CRS-II p.6 |
| Proposition 1.4 | `Chemotaxis.Paper3.intervalDomain_Proposition_1_4` | `Chemotaxis/Paper3/IntervalDomainRecalledProposition14.lean:46` | recalled Part I Thm 1.2; unconditional on the interval; class: headline | CRS-II p.6 |
| Proposition 1.4 | `Chemotaxis.Paper3.paper3_Proposition_1_4_of_Paper2_Theorem_1_2` | `Chemotaxis/Paper3/PersistenceFromBoundedness.lean:154` | bridge from Paper 2 Theorem 1.2; class: auxiliary | CRS-II p.6 |
| Theorem 2.1 | `Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM` | `Chemotaxis/Paper3/IntervalDomainTheorem21CorrectedPersistence.lean:30` | corrected per ERRATA E7 (part (1) needs a > 0), full persistence, general-m interval; class: headline | CRS-II p.10; README.md:82; ERRATA.md:74-77 |
| Theorem 2.2 | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum` | `Chemotaxis/Paper3/IntervalDomainMTheorem22MassConstraint.lean:302` | eventual form, for every constant package using the critical spectrum; class: headline | CRS-II p.10; README.md:82 |
| Theorem 2.3 | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_3_EventualGlobalStability` | `Chemotaxis/Paper3/IntervalDomainMTheorem23Eventual.lean:208` | corrected per ERRATA E8: eventual form with orbit-dependent C, rate and t₀ (printed C, λ uniform over orbits), general-m interval; class: headline | CRS-II p.11; README.md:82 |
| Theorem 2.4 | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula` | `Chemotaxis/Paper3/IntervalDomainMTheorem24Eventual.lean:85` | corrected per ERRATA E8: eventual form with orbit-dependent C, rate, t₀, all four branches, general-m interval; class: headline | CRS-II p.12; README.md:82 |
| Theorem 2.5 | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula` | `Chemotaxis/Paper3/IntervalDomainMMinimalSignalEnergyGlobal.lean:160` | beyond the printed m = 1: eventual form (E8, orbit-dependent C, rate, t₀) for 1 ≤ m < 2 under the general-m condition `MinimalGlobalStabilityFormulaConditionFullM` (each disjunct: min of the linear-stability bound and a general-m entropy or signal-energy bound, at the canonical eventual-box constants); not the printed χ**,1, χ**,2; class: headline | CRS-II p.13; README.md:83; research_notes/GENERAL_M_STABILITY_RESOLUTION.md:29 |
| Theorem 2.5 | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_critical_EventualGlobalStabilityFormula` | `Chemotaxis/Paper3/IntervalDomainMMinimalCriticalGlobal.lean:230` | beyond paper: eventual form (orbit-dependent constants), m = 2, general-m condition `…FullM` plus `CriticalMinimalLpAdmissibility`; class: distinct (regime) | CRS-II p.13; README.md:83; research_notes/GENERAL_M_STABILITY_RESOLUTION.md:30 |
| Theorem 2.5 | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_supercritical_smallSensitivity` | `Chemotaxis/Paper3/IntervalDomainMSupercriticalSmallSensitivity.lean:187` | beyond paper: eventual form, every m > 1, conditional on a basin radius δ (`IntervalDomainMMinimalSupBasinRadius`, a hypothesis about all solutions starting δ-close to u*) and χ₀ below the δ-dependent threshold; the radius is discharged existentially only in `intervalDomainM_supercritical_smallSensitivity_exists_threshold`; class: distinct (regime) | CRS-II p.13; README.md:84; research_notes/GENERAL_M_STABILITY_RESOLUTION.md:31 |
| Theorem 2.5 | `Chemotaxis.Paper3.intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula` | `Chemotaxis/Paper3/IntervalDomainTheorem25Eventual.lean:16` | eventual form with orbit-dependent C, rate, t₀, m = 1 `intervalDomain`; printed threshold shape with λ* replaced by 1 (< π², so a smaller threshold) and u₀(u*), v₀(u*) replaced by the canonical eventual-box constants (`Classical.choose`); class: distinct (encoding and threshold) | CRS-II p.13; README.md:82 |
| Lemma 3.1 | `Chemotaxis.Paper3.Lemma_3_1.holds` | `Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean:11069` | not formalized: tautological: the conclusion `∀ T > 0, D.classicalRegularity T u v` is a field of the solution predicate; the printed uniform Hölder and C^{k,ℓ} bounds on [1, ∞) × Ω are not stated | CRS-II p.17 |
| Lemma 3.2 | `Chemotaxis.Paper3.intervalDomain_paper3_Lemma_3_2_of_concreteCompactnessData` | `Chemotaxis/Paper3/IntervalDomainPersistenceCriteria.lean:1009` | not formalized: assumed, not proved: the package field `compact : TimeTranslateCompactnessRaw` is the lemma's conclusion; linear-flux `intervalDomain` | CRS-II p.18 |
| Lemma 3.3 | `Chemotaxis.Paper3.intervalDomain_Lemma_3_3_for_concreteStabilityNorms_of_initialContinuityRaw` | `Chemotaxis/Paper3/IntervalDomainStabilityChain.lean:181` | not formalized: assumed, not proved: the hypothesis `IntervalDomainInitialContinuityRaw` unfolds to the conclusion (proof is `simpa` with the definitions) | CRS-II p.18 |
| Lemma 3.4 | `Chemotaxis.Paper3.intervalDomain_Lemma_3_4_of_upperEnvelope_eq_supNorm` | `Chemotaxis/Paper3/IntervalDomainStabilityChain.lean:151` | for every compactness package whose envelope is the sup norm; linear-flux `intervalDomain`, stated only for positive global bounded solutions (printed: every solution on (0, Tmax)) | CRS-II p.19 |
| Lemma 3.5 | `Chemotaxis.Paper3.intervalDomain_paper3_Lemma_3_5_of_concreteCompactnessData` | `Chemotaxis/Paper3/IntervalDomainPersistenceCriteria.lean:1078` | not formalized: assumed, not proved: the package field `minimalUpper` is the lemma's conclusion | CRS-II p.19 |
| Corollary 5.1 | `Chemotaxis.Paper3.Corollary_5_1_nonminimal_exponential_formula_unitInterval_of_raw` | `Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean:6366` | not formalized: part (2) only, assumed: the hypothesis `ConvergenceToExponentialNonminimalRaw` is part (2)'s conclusion for every orbit; parts (1) and (3) not stated | CRS-II p.30 |
| Lemma 7.1 | `Chemotaxis.Paper3.intervalDomain_paper3_Lemma_7_1_of_concreteCompactnessData` | `Chemotaxis/Paper3/IntervalDomainPersistenceCriteria.lean:1103` | not formalized: assumed, not proved: the package field `resolvent` is the lemma's conclusion, about the abstract field `K.neumannResolventGradientBound`, not the concrete Neumann resolvent | CRS-II p.36 |
| Lemma A.1 | `Chemotaxis.Paper3.intervalDomain_Lemma_A_1_of_spectralSemigroupOrbitBound` | `Chemotaxis/Paper3/IntervalDomainSectorial.lean:361` | near-identity: the hypothesis is the conclusion with `C·exp(−rate·t)` replaced by `C·‖P₀ᶜ e^{tΔ}‖`; a specialization to the chemotaxis system, not the printed abstract sectorial theorem (Henry 5.1.1); all-time C¹ bound from `N.xpSigmaDistance`-small data for an arbitrary norm package `N` | CRS-II p.44 |
| Lemma A.2 | `Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.intervalDomain_CorrectedLemma_A_2` | `Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:176` | corrected; same content as Part I Lemma 2.1 | CRS-II p.45 |
| Lemma A.3 | `Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.intervalDomain_CorrectedLemma_A_3` | `Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:179` | corrected; same content as Part I Lemma 2.2 | CRS-II p.45 |
| Lemma A.4 | `Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.intervalDomain_CorrectedLemma_A_4` | `Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:182` | corrected; same content as Part I Lemma 2.3 | CRS-II p.45 |
| Lemma A.5 | `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_4` | `Chemotaxis/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:156` | no separate Paper 3 statement; the same degenerate L^q bound as the Part I Lemma 2.4 row (the fractional norm of the concrete data is the plain L^q norm, so σ does not enter), not the printed fractional estimate | CRS-II p.45 |
| Lemma A.6 | `Chemotaxis.Paper3.Lemma_A_6_direct` | `Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean:8002` | faithful | CRS-II p.45 |
| Lemma A.7 | `Chemotaxis.Paper3.Lemma_A_7_of_raw_threshold_comparisons` | `Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean:8125` | not formalized: identity (proof `:= hraw`): the hypothesis is the conclusion, for an abstract constants package; the concrete comparisons are `chiStrong{1,2,3,4}Formula_le_paperCriticalSensitivity` (not roots) | CRS-II p.46 |
| Lemma A.8 | `Chemotaxis.Paper3.Lemma_A_8_of_raw_threshold_comparisons` | `Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean:8234` | not formalized: identity (proof `:= hraw`): the hypothesis is the conclusion, for an abstract constants package | CRS-II p.48 |

Paper 3 items listed as not formalized (the hypothesis is the conclusion, or the statement is a tautology): Lemmas 3.1, 3.2, 3.3, 3.5, 7.1, A.7, A.8 and Corollary 5.1. Paper 3 items with only conditional statements: Proposition 1.2 (in Paper 3's own form) and Lemma A.1 (near-identity hypothesis). Lemma A.5 has no separate Lean statement; it is Part I Lemma 2.4.

## Errata evidence (declarations cited by ERRATA, README)

| Paper item | Lean declaration | File:baseline line | Status | Charter source |
|---|---|---|---|---|
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.Theorem_1_2_amended` | `Chemotaxis/Paper1/Theorem12Corrected.lean:34` | corrected statement (definition); class: auxiliary | ERRATA.md:26-32 |
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.Theorem_1_3_amended` | `Chemotaxis/Paper1/Theorem13Corrected.lean:103` | corrected statement (definition); class: auxiliary | ERRATA.md:26-32 |
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.Theorem_1_2_amended_bounded` | `Chemotaxis/Paper1/Theorem13Corrected.lean:76` | corrected bounded-class statement (definition); class: auxiliary | ERRATA.md:26-32 |
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.weight_kappa_not_between_perturbed_roots` | `Chemotaxis/Paper1/Theorem12RootObstruction.lean:308` | proof gap: root-window obstruction; class: auxiliary | ERRATA.tex:215 |
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.weight_kappa_lt_rootMinus` | `Chemotaxis/Paper1/Theorem12RootObstruction.lean:322` | proof gap: κ < κ⁻; class: auxiliary | ERRATA.tex:216 |
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.weight_positive_inside_stated_weight_window` | `Chemotaxis/Paper1/Theorem12RootObstruction.lean:441` | proof gap inside the stated window; class: auxiliary | ERRATA.tex:217 |
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.weightRootMinus` | `Chemotaxis/Paper1/Theorem12RootObstruction.lean:32` | corrected lower root (definition); class: auxiliary | ERRATA.tex:232 |
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.weight_printed_decay_factor_tendsto_atTop` | `Chemotaxis/Paper1/Theorem12RootObstruction.lean:540` | printed decay factor has the wrong sign; class: auxiliary | ERRATA.md:30 |
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.weight_corrected_decay_factor_tendsto_zero` | `Chemotaxis/Paper1/Theorem12RootObstruction.lean:551` | corrected decay factor; class: auxiliary | ERRATA.md:30 |
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.laboratoryWeightedL2Energy_eq_exp_mul_coMoving` | `Chemotaxis/Paper1/Theorem12LaboratoryWeightedEnergy.lean:36` | laboratory vs co-moving weight differ by exp(2ηct); class: auxiliary | ERRATA.tex:219 |
| TW Thm 1.2–1.3 (E1) | `Chemotaxis.Paper1.coordinate_weight_mismatch_nonvacuous` | `Chemotaxis/Paper1/Theorem12LaboratoryWeightedEnergy.lean:299` | concrete coordinate-mismatch witness; class: auxiliary | ERRATA.md:29 |
| TW Lemma 4.2 (E2) | `Chemotaxis.Paper1.not_Lemma_4_2` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:8582` | refutation of the Lean `Lemma_4_2` Prop. That Prop uses the true frozen operator `frozenWaveOperator` and the older D-threshold constant `subsolutionK`, not the printed A(W;u) and K. The printed part (2) fails by the same mechanism (ERRATA.tex:246-276), but the printed statement is not the Lean statement. class: auxiliary | ERRATA.md:37; ERRATA.tex:293 |
| TW Lemma 4.1 (interface) | `Chemotaxis.Paper1.not_Lemma_4_1` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:6531` | refutation of an over-strong Lean interface, not a paper erratum; class: auxiliary | ERRATA.md:41; ERRATA.tex:533 |
| TW Lemma 4.1 (interface) | `Chemotaxis.Paper1.not_differentiableAt_upperBarrier_of_interface` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:3795` | interface finding, not a paper erratum; class: auxiliary | ERRATA.md:41; ERRATA.tex:535 |
| TW Lemma 2.1 (interface) | `Chemotaxis.Paper1.not_forall_Lemma_2_1` | `Chemotaxis/Paper1/TravelingWaveEstimates.lean:971` | interface finding, not a paper erratum | ERRATA.md:42; ERRATA.tex:541 |
| CRS-I Thm 1.2 (E3) | `Chemotaxis.Paper2.not_Theorem_1_2_intervalDomain_of_a_pos_b_zero` | `Chemotaxis/Paper2/IntervalDomainTheorem12Refutation.lean:48` | refutation for a > 0, b = 0; class: auxiliary | ERRATA.md:51; ERRATA.tex:336 |
| CRS-I Thm 1.2 (E3) | `Chemotaxis.Paper2.CorrectedTheorem_1_2` | `Chemotaxis/Paper2/GlobalExistenceCriteria.lean:1254` | corrected statement (definition); class: auxiliary | ERRATA.md:52 |
| CRS-I Thm 1.3 (E4) | `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.CorrectedTheorem_1_3_OneDimensional` | `Chemotaxis/Paper2/IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence.lean:37` | corrected statement (definition), χ₀ > 0 only, on `intervalDomainM`; class: auxiliary | ERRATA.md:53-58 |
| CRS-I Thm 1.3 (interface) | `Chemotaxis.Paper2.IntervalDomainTheorem13MinimalHypotheses.not_IntervalDomainTheorem13CriterionData_of_real_regime` | `Chemotaxis/Paper2/IntervalDomainTheorem13MinimalHypothesesForCaseIV.lean:56` | interface finding, not a paper erratum | ERRATA.md:68; ERRATA.tex:546 |
| CRS-I Prop 1.1 (E5) | `Chemotaxis.Paper2.IntervalDomainCorrectedProposition11.not_finiteHorizonAlternativeForAllSolutions_of_positive_equilibrium` | `Chemotaxis/Paper2/IntervalDomainCorrectedProposition11.lean:45` | witness against the over-literal producer; class: auxiliary | ERRATA.tex:409 |
| CRS-I Prop 1.1 (E5) | `Chemotaxis.Paper2.IntervalDomainMContinuation.CorrectedProposition_1_1_intervalDomainM` | `Chemotaxis/Paper2/IntervalDomainMMaximalContinuationAlternative.lean:367` | corrected statement (definition); class: auxiliary | ERRATA.md:62 |
| CRS-I Lemma 2.7 (E6) | `Chemotaxis.Paper2.IntervalDomainLemma27Counterexample.not_Lemma_2_7_intervalDomain` | `Chemotaxis/Paper2/IntervalDomainLemma27CounterexampleAndMass.lean:87` | refutation (u = t⁻¹) | ERRATA.md:65; ERRATA.tex:437 |
| CRS-II Thm 2.1(1) (E7) | `Chemotaxis.Paper3.not_Theorem_2_1_part1_intervalDomain_pureDecay` | `Chemotaxis/Paper3/IntervalDomainPersistencePart1StatementObstruction.lean:271` | refutation for a = 0 < b; class: auxiliary | ERRATA.md:76; ERRATA.tex:476 |
| CRS-II Thm 2.1(1) (E7) | `Chemotaxis.Paper3.Theorem_2_1_part1_corrected` | `Chemotaxis/Paper3/IntervalDomainPersistencePart1StatementObstruction.lean:25` | corrected statement (definition); class: auxiliary | ERRATA.tex:477 |
| CRS-II Thms 2.2–2.5 (E8) | `Chemotaxis.Paper3.not_intervalDomain_Theorem_2_5_original_allTime` | `Chemotaxis/Paper3/IntervalDomainSectorialCorrectedObstruction.lean:421` | concrete instance of the interface refutation above (re-anchored v(0)), not of the printed rough-data obstruction; class: auxiliary | ERRATA.tex:515 |
| CRS-II Thms 2.2–2.5 (E8) | `Chemotaxis.Paper3.not_intervalDomain_Theorem_2_5_of_stabilityCondition` | `Chemotaxis/Paper3/IntervalDomainSectorialCorrectedObstruction.lean:353` | interface refutation: the Lean all-time predicate fails because the solution predicate leaves the stored slice v(0) unconstrained (orbit u ≡ u* with v(0) re-anchored to v* + A + 2), not the printed rough-data mechanism u₀,N = u* + N^{-1/2} cos(Nπx); class: auxiliary | ERRATA.md:78-84 |
| CRS-II Thms 2.2–2.5 (E8) | `Chemotaxis.Paper3.EventualExponentialC1ConvergenceWith` | `Chemotaxis/Paper3/EventualExponentialStability.lean:18` | eventual C¹ convergence predicate used by the headlines (definition); class: auxiliary | ERRATA.tex:518 |
| CRS-II Thm 2.5 (counterexample) | `Chemotaxis.M3Counterexample.minimal_equilibrium_global_stability_false_m3` | `Chemotaxis/Paper3/MinimalSteadyWACounterexample.lean:276` | counterexample for the fully parabolic system (V_t = V_xx − V + U), not Part II's parabolic–elliptic (1.1), for functions on ℝ with Neumann conditions at 0, 1 (not `intervalDomainM`); the parabolic–elliptic form is `minimal_equilibrium_global_stability_false_m3_elliptic` (being added in the working tree, not yet a root); class: auxiliary | README.md:86; research_notes/GENERAL_M_STABILITY_RESOLUTION.md:33 |
| CRS-II Thm 2.5 (counterexample) | `Chemotaxis.M3Counterexample.exists_nonconstant_minimal_steady_below_threshold_m3` | `Chemotaxis/Paper3/MinimalSteadyWACounterexample.lean:128` | the nonconstant steady state behind it; class: auxiliary | research_notes/GENERAL_M_STABILITY_RESOLUTION.md:32 |

## Beyond-paper results (research_notes, slow chemotaxis)

| Paper item | Lean declaration | File:baseline line | Status | Charter source |
|---|---|---|---|---|
| Far-left χ = 4: dispersion | `Chemotaxis.Paper1.dispersion_le_of_lt_turing` | `Chemotaxis/Paper1/WholeLineChiPosDispersionSharp.lean:20` | beyond paper; class: headline | research_notes/FARLEFT_CHI4_RESOLUTION.md:37 |
| Far-left χ = 4: dispersion | `Chemotaxis.Paper1.dispersion_pos_of_gt_turing` | `Chemotaxis/Paper1/WholeLineChiPosDispersionSharp.lean:84` | beyond paper; class: distinct | research_notes/FARLEFT_CHI4_RESOLUTION.md:38 |
| Far-left χ = 4: dispersion | `Chemotaxis.Paper1.dispersion_attains_at_sqrt` | `Chemotaxis/Paper1/WholeLineChiPosDispersionSharp.lean:51` | beyond paper; class: distinct | research_notes/FARLEFT_CHI4_RESOLUTION.md:39 |
| Far-left χ = 4: entropy | `Chemotaxis.Paper1.ChiOnePeriodicEntropySlice.sharp_entropy_production_le` | `Chemotaxis/Paper1/WholeLineChiPosSharpEntropyDissipation.lean:331` | beyond paper; class: distinct | research_notes/FARLEFT_CHI4_RESOLUTION.md:59 |
| Far-left χ = 4: entropy | `Chemotaxis.Paper1.ChiOneWeightedEntropySlice.weighted_resolver_le` | `Chemotaxis/Paper1/WholeLineChiPosWeightedEntropyDissipation.lean:78` | beyond paper; class: distinct | research_notes/FARLEFT_CHI4_RESOLUTION.md:60 |
| Far-left χ = 4: entropy | `Chemotaxis.Paper1.ChiOneWeightedEntropySlice.weighted_sharp_entropy_production_le` | `Chemotaxis/Paper1/WholeLineChiPosWeightedEntropyDissipation.lean:635` | beyond paper; class: distinct | research_notes/FARLEFT_CHI4_RESOLUTION.md:61 |
| Far-left χ = 4: entropy | `Chemotaxis.Paper1.wholeLineCauchyGlobalU_weighted_sharp_dissipation` | `Chemotaxis/Paper1/WholeLineChiPosWeightedEntropyOrbit.lean:210` | beyond paper; class: headline | research_notes/FARLEFT_CHI4_RESOLUTION.md:62 |
| Far-left χ = 4: convergence | `Chemotaxis.Paper1.uniformCoMovingLeftEquilibriumConvergence_chiPos_upto_four_basinConditional` | `Chemotaxis/Paper1/WholeLineChiPosEntropyFarLeftBasinConditional.lean:253` | beyond paper; conditional on the basin band and derivative compactness (structural, see next rows); class: headline | research_notes/FARLEFT_CHI4_RESOLUTION.md:73 |
| Far-left χ = 4: convergence | `Chemotaxis.Paper1.EventualCoMovingLeftBand` | `Chemotaxis/Paper1/WholeLineChiPosEntropyFarLeftNormalFamily.lean:141` | hypothesis of the theorem (definition); class: auxiliary | research_notes/FARLEFT_CHI4_RESOLUTION.md:69 |
| Far-left χ = 4: convergence | `Chemotaxis.Paper1.ChiOneFarLeftDerivativeCompactness` | `Chemotaxis/Paper1/WholeLineChiPosEntropyFarLeftBasinConditional.lean:233` | hypothesis of the theorem (structure); class: auxiliary | research_notes/FARLEFT_CHI4_RESOLUTION.tex:333 |
| Far-left χ = 4: convergence | `Chemotaxis.Paper1.UniformCoMovingLeftEquilibriumConvergence` | `Chemotaxis/Paper1/WholeLineCauchyLeftTailTransfer.lean:18` | conclusion predicate (definition); class: auxiliary | research_notes/FARLEFT_CHI4_RESOLUTION.tex:100 |
| Far-left χ = 4: obstruction | `Chemotaxis.Paper1.convectiveEscapeProfile_no_uniform_left_floor` | `Chemotaxis/Paper1/WholeLineChiPosFloorQuantifierObstruction.lean:250` | counterexample (quantifier obstruction); class: auxiliary | research_notes/FARLEFT_CHI4_RESOLUTION.md:89 |
| Far-left χ = 4: obstruction | `Chemotaxis.Paper1.IsTravelingWave.convectiveEscape_quantifier_obstruction` | `Chemotaxis/Paper1/WholeLineChiPosFloorQuantifierObstruction.lean:285` | counterexample; class: auxiliary | research_notes/FARLEFT_CHI4_RESOLUTION.md:90 |
| Far-left χ = 4: obstruction | `Chemotaxis.Paper1.exists_genuine_convectiveEscape_counterexample_chi_zero` | `Chemotaxis/Paper1/WholeLineConvectiveEscapePDE.lean:217` | counterexample, genuine PDE orbit at χ = 0; class: auxiliary | research_notes/FARLEFT_CHI4_RESOLUTION.md:91 |
| General-m stability | `Chemotaxis.Paper3.MinimalGlobalStabilityFormulaConditionFullM` | `Chemotaxis/Paper3/IntervalDomainMMinimalSignalEnergyGlobal.lean:151` | full-m formula condition (definition); class: auxiliary | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:182 |
| General-m stability | `Chemotaxis.Paper3.intervalDomainM_supercritical_smallSensitivity_exists_threshold` | `Chemotaxis/Paper3/IntervalDomainMSupercriticalSmallSensitivity.lean:242` | beyond paper (outside the baseline import closure); class: headline | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:304 |
| General-m stability | `Chemotaxis.Paper3.intervalDomainM_negativePower_oscillation_le` | `Chemotaxis/Paper3/IntervalDomainMNegativePowerBox.lean:152` | oscillation bound: \|u^{1−m}(x) − u^{1−m}(z)\| ≤ R(weighted dissipation) on a classical slice (outside the baseline import closure); class: distinct | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:300 |
| General-m stability | `Chemotaxis.Paper3.intervalDomainM_minimal_exists_late_supClose_smallSensitivity` | `Chemotaxis/Paper3/IntervalDomainMNegativePowerBox.lean:429` | good times for G(t) (outside the baseline import closure); class: distinct | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:301 |
| General-m stability (m = 3 branch) | `Chemotaxis.M3Counterexample.minimalSensitivityFirstJet_eq_zero` | `Chemotaxis/Paper3/MinimalSteadyWADirection.lean:987` | χ′(0) = 0; class: headline | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:540 |
| General-m stability (m = 3 branch) | `Chemotaxis.M3Counterexample.minimalSensitivitySecondJet_eq` | `Chemotaxis/Paper3/MinimalSteadyWADirection.lean:1518` | χ″(0) formula; class: headline | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:541 |
| Slow chemotaxis, interval | `Chemotaxis.SlowChemotaxis.exists_datum_with_bounded_lifespan` | `Chemotaxis/SlowChemotaxis/FiniteTimeVanishing.lean:311` | beyond paper (Part I Remarks 1.1(2), 1.5(4) list m < 1 as open); χ₀ > 0, 0 < m < 1, N = 1; class: distinct | docs/refactor/PLAN.md:11-12; commit ed469ff0 |
| Slow chemotaxis, interval | `Chemotaxis.SlowChemotaxis.exists_datum_finite_time_vanishing` | `Chemotaxis/SlowChemotaxis/FiniteTimeVanishing.lean:392` | finite-time vanishing, interval; class: headline | docs/refactor/PLAN.md:11-12; commit ed469ff0 |
| Slow chemotaxis, smooth domain | `Chemotaxis.HigherDim.no_solution_past` | `Chemotaxis/HigherDim/Vanishing.lean:278` | smooth bounded domain in ℝⁿ; class: headline | docs/refactor/PLAN.md:11-12; commit a3a8acef |
| Slow chemotaxis, smooth domain | `Chemotaxis.HigherDim.Existence.exists_datum_finite_time_vanishing` | `Chemotaxis/HigherDim/Existence/FiniteTimeVanishing.lean:61` | unconditional finite-time vanishing on smooth bounded domains (outside the baseline import closure); class: headline | docs/refactor/PLAN.md:11-12; commit 26bc8cb2 |
| Slow chemotaxis, smooth domain | `Chemotaxis.HigherDim.Existence.exists_maximal_solution` | `Chemotaxis/HigherDim/Existence/MaximalSolutionContinuation.lean:278` | local existence, maximal positive branch (outside the baseline import closure); class: distinct | docs/refactor/PLAN.md:12; commit 26bc8cb2 |
| Slow chemotaxis, smooth domain | `Chemotaxis.HigherDim.Existence.finite_mild_escape_limit` | `Chemotaxis/HigherDim/Existence/MaximalSolutionContinuation.lean:159` | continuation criterion for the positive mild class: max + 1/min → ∞ at a finite maximal mild time, for any Neumann heat family H (outside the baseline import closure); class: auxiliary | docs/refactor/PLAN.md:12; commit 26bc8cb2 |
| Slow chemotaxis, smooth domain | `Chemotaxis.HigherDim.Existence.maximal_branch_finite_of_bounded_lifespan` | `Chemotaxis/HigherDim/Existence/FiniteTimeVanishing.lean:35` | every maximal branch finite and vanishing, conditional on a lifespan cap and a uniform upper bound for every classical solution with the datum (outside the baseline import closure); class: auxiliary | docs/refactor/PLAN.md:12; commit 26bc8cb2 |

## Errata evidence, whole modules

Modules that ERRATA names as the location of the evidence.

| Module | Note | Charter source |
|---|---|---|
| `Chemotaxis.Paper1.Theorem12RootObstruction` |  | ERRATA.tex:218 |
| `Chemotaxis.Paper1.Theorem12LaboratoryWeightedEnergy` |  | ERRATA.tex:220 |
| `Chemotaxis.Paper1.Theorem12MeanCoefficients` |  | ERRATA.tex:222 |
| `Chemotaxis.Paper1.Theorem12WeightedEnergy` |  | ERRATA.tex:224 |
| `Chemotaxis.Paper1.Theorem12LogDerivative` |  | ERRATA.tex:226 |
| `Chemotaxis.Paper2.IntervalDomainTheorem12Refutation` |  | ERRATA.tex:338 |
| `Chemotaxis.Paper2.IntervalDomainMMaximalContinuationAlternative` |  | ERRATA.tex:412 |
| `Chemotaxis.Paper2.IntervalDomainLemma27CounterexampleAndMass` |  | ERRATA.tex:439 |
| `Chemotaxis.Paper3.IntervalDomainPersistencePart1StatementObstruction` |  | ERRATA.md:76 |
| `Chemotaxis.Paper3.IntervalDomainSectorialCorrectedObstruction` |  | ERRATA.tex:516 |

## Beyond-paper results, whole modules

Modules that the research notes name as the location of the formalization.

| Module | Note | Charter source |
|---|---|---|
| `Chemotaxis.Paper1.WholeLineChiPosDispersionSharp` |  | research_notes/FARLEFT_CHI4_RESOLUTION.md:41 |
| `Chemotaxis.Paper1.WholeLineChiPosSharpEntropyDissipation` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:253 |
| `Chemotaxis.Paper1.WholeLineChiPosWeightedEntropyDissipation` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:314 |
| `Chemotaxis.Paper1.WholeLineChiPosWeightedEntropyOrbitDeriv` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:318 |
| `Chemotaxis.Paper1.WholeLineChiPosEntropyFarLeftBasinConditional` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:371 |
| `Chemotaxis.Paper1.WholeLineConvectiveEscapePDE` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:438 |
| `Chemotaxis.Paper1.WholeLineChiPosL2SpectralCoercivity` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:475 |
| `Chemotaxis.Paper1.WholeLineChiPosL2DeficitEnergy` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:476 |
| `Chemotaxis.Paper1.WholeLineChiPosL2FarLeftDecay` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:477 |
| `Chemotaxis.Paper1.WholeLineChiPosDeepHoleRefill` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:485 |
| `Chemotaxis.Paper1.WholeLineChiPosWeightedEntropyOrbit` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:522 |
| `Chemotaxis.Paper1.WholeLineChiPosFloorQuantifierObstruction` |  | research_notes/FARLEFT_CHI4_RESOLUTION.tex:528 |
| `Chemotaxis.Paper3.IntervalDomainMMinimalSignalEnergyGlobal` |  | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:202 |
| `Chemotaxis.Paper3.IntervalDomainMMinimalCriticalGlobal` |  | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:235 |
| `Chemotaxis.Paper3.IntervalDomainMNegativePowerBox` | outside the baseline import closure | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:645 |
| `Chemotaxis.Paper3.IntervalDomainMSupercriticalSmallSensitivity` | outside the baseline import closure | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:648 |
| `Chemotaxis.Paper3.MinimalSteadyWABlowup` |  | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:513 |
| `Chemotaxis.Paper3.MinimalSteadyWALinearIso` |  | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:514 |
| `Chemotaxis.Paper3.MinimalSteadyWAImplicitBranch` |  | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:515 |
| `Chemotaxis.Paper3.MinimalSteadyWADirection` |  | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:543 |
| `Chemotaxis.Paper3.MinimalSteadyWABranchSelection` |  | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:550 |
| `Chemotaxis.Paper3.MinimalSteadyWACounterexample` |  | research_notes/GENERAL_M_STABILITY_RESOLUTION.tex:575 |

## In progress: slow chemotaxis (whole modules)

The modules listed below (finite-time vanishing for 0 < m < 1 on the interval and on smooth bounded domains; local existence and the continuation alternative on smooth bounded domains). The headline constants are listed in the beyond-paper table above.

| Module | Note | Charter source |
|---|---|---|
| `Chemotaxis.SlowChemotaxis.Barrier` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.SlowChemotaxis.Contact` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.SlowChemotaxis.FiniteTimeVanishing` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.SlowChemotaxis.FirstContact` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.SlowChemotaxis.FluxBounds` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.ConcaveCap` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.CoreGeometry` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Divergence` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.DomainGeometry` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.ApproximateBounds` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.ApproximateOperator` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.Base` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.ChartCoefficients` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.Duhamel` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.FiniteTimeVanishing` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.Geometry` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.HeatComparison` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.HeatEstimates` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.HeatInterface` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.HeatOperator` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.JetEstimates` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.MatrixGaussian` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.MaximalSolutionContinuation` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.MildClass` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.MildContinuation` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.MildSolution` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.Nonlinearity` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.NormalBoundaryCharts` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.ParametrixCorrection` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.Picard` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.ReflectedGaussian` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.Resolvent` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.SingularConvolution` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Existence.WeightedPaths` | outside the baseline import closure | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.FlatCore` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.FlatCoreProfile` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.InitialData` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.InteriorGradient` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Mass` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.NeumannLipschitz` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.NeumannSupBound` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.ReflectionTrace` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Signal` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.SmallSup` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.SmoothDomain` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Solution` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.UpperBound` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.HigherDim.Vanishing` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.SlowChemotaxis.MassLower` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.SlowChemotaxis.SignalBounds` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.SlowChemotaxis.SignalFloor` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.SlowChemotaxis.SmallNearZero` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.SlowChemotaxis.UpperBound` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |
| `Chemotaxis.SlowChemotaxis.VanishingBarrier` |  | docs/refactor/PLAN.md:11-12; commits ed469ff0, a3a8acef, 26bc8cb2 |

## Other project: Liang shifting-habitat competition (kept, not uploaded)

A different paper; kept in the repository as its own group and excluded from the upload. Whole modules.

| Module | Note | Charter source |
|---|---|---|
| `ShiftingHabitat.CorrectedModel` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.ExponentialSineLowerSolution` | outside the baseline import closure | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.FastHabitatExtinction` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.FiniteBlockSpreading` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.FavorableResponse` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.IDEComparison` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.IntermediateSpeedExclusion` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.LinearDeterminacy` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.LocalResponse` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.MovingCorridor` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.MultistepPersistence` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.ScalarPersistence` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.SeededEnvelope` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.SpatialCoexistence` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.StateSpace` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |
| `ShiftingHabitat.WeakCompetitionCoexistence` |  | docs/refactor/PLAN.md:13-14; docs/shifting-habitat/README.md:1-4 |

## Library API (whole modules)

Modules over arbitrary data that import only Mathlib or other modules of this list. Other modules under `Chemotaxis/PDE`, `Chemotaxis/Wiener` and `Chemotaxis/Analysis` are not listed here; they stay if a root reaches them.

| Module | Content | Charter source |
|---|---|---|
| `Chemotaxis.Analysis.UniformGronwall` | uniform Gronwall lemma (Temam) | README.md:109 |
| `Chemotaxis.Analysis.DispersalKernel` | dispersal kernels and exponential modes | README.md:109 |
| `Chemotaxis.PDE.HeatSemigroup` | heat semigroup on ℝ | README.md:109 |
| `Chemotaxis.PDE.HasDerivWithinAtIntegral` | within-set differentiation under an integral | README.md:109 |
| `Chemotaxis.PDE.HasDerivWithinAtTsum` | one-sided term-by-term differentiation of series | README.md:109 |
| `Chemotaxis.PDE.IntervalNeumannEllipticGreen` | explicit 1D Neumann elliptic Green kernel; outside the baseline import closure | README.md:109 |
| `Chemotaxis.PDE.IntervalTimeSoftClamp` | C¹ soft clamp | README.md:109 |
| `Chemotaxis.PDE.ParabolicMaxPrinciple` | 1D classical parabolic maximum principle | README.md:109 |
| `Chemotaxis.PDE.PoincareInequality` | 1D Poincaré inequality | README.md:109 |
| `Chemotaxis.PDE.SobolevEmbedding` | 1D Sobolev embedding | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1Convolution` | weighted ℓ¹ convolution on ℤ → ℂ | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1Operators` | multiplier operators on weighted ℓ¹ | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1Power` | convolution powers, heat contraction | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1RingLaws` | convolution ring laws | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1Algebra` | weighted Wiener algebra as a normed commutative ring | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1Complete` | completeness | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1Eval` | evaluation homomorphism to C(AddCircle 2) | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1EvalDeriv` | evaluation commutes with the derivative | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1Deriv` | Fourier derivative between weighted algebras | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1Decisive` | exponential bound (Wiener–Lévy core) | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1WienerLevy` | Wiener–Lévy for powers | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1HeatDeriv` | heat-derivative multiplier bound | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1Resolver` | resolvent multiplier | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1SelfMap` | Duhamel self-map bound; outside the baseline import closure | README.md:109 |
| `Chemotaxis.Wiener.WeightedL1CosineConversion` | cosine to bilateral coefficient adapter | README.md:109 |

## Counts

| Group | Rows |
|---|---|
| Paper 1: Shen, traveling waves | 29 |
| Paper 2: Chen–Ruau–Shen I, boundedness and global existence | 29 |
| Paper 3: Chen–Ruau–Shen II, persistence and stabilization | 28 |
| Errata evidence | 29 |
| Beyond-paper results | 27 |
| Errata evidence, whole modules | 10 |
| Beyond-paper results, whole modules | 22 |
| In progress (slow chemotaxis modules) | 54 |
| Liang modules | 16 |
| Library modules | 25 |

Distinct constant roots: 139 (174 before the 35 demoted roots were removed). Distinct module roots: 127. Both lists are in `roots.txt`.

## Demoted roots (implied by another root; verified by docs/refactor/dominance/checks.lean)

Each declaration below is implied by the root in the second column; the implication is an `example` in `docs/refactor/dominance/checks.lean` that compiled with no error, warning or `sorry` (cluster check, 2026-12-15). Rows 2.3 and 2.4 of Part III (m = 1, `intervalDomain`) follow from their general-m rows by the transport examples in the same file. They are not in `roots.txt`.

| declaration | implied by | how |
|---|---|---|
| `Chemotaxis.Paper1.Proposition_1_1_negative_branch` | `Chemotaxis.Paper1.paper1_Proposition_1_1_quotient_threshold` | literally the first conjunct of `Proposition_1_1` |
| `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_nonpos_paperDatum` | `Chemotaxis.Paper1.paper1_Theorem_1_2_paperDatum_of_chi_lt_half` | `Or.inl`, same conclusion |
| `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical` | `Chemotaxis.Paper1.paper1_Theorem_1_2_paperDatum_of_chi_lt_half` | `Or.inr`, same conclusion |
| `Chemotaxis.Paper1.Theorem_1_3_amended_chi_nonpos` | `Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half` | `Or.inl` |
| `Chemotaxis.Paper1.Theorem_1_3_amended_chi_neg` | `Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half` | `Or.inl hchi.le` |
| `Chemotaxis.Paper1.Theorem_1_3_amended_chi_pos_of_lt_half` | `Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half` | `Or.inr` |
| `Chemotaxis.Paper1.modifiedSemigroup_paper1_L1_Linfty_smoothing_abs` | `Chemotaxis.Paper1.heatSemigroup_paper1_L1_Linfty_smoothing_abs` | `modifiedSemigroup = exp(−t)·heatSemigroup` by definition |
| `Chemotaxis.Paper1.paper1_Lemma_2_5` | `Chemotaxis.Paper1.lemma_2_5` | same statement; it is defined as `lemma_2_5` |
| `Chemotaxis.Paper1.Lemma_4_2_chi_zero_strengthened_direct` | `Chemotaxis.Paper1.Lemma_4_2_chi_zero_subsolutions_of_D_ge_one` | κ̃ ≤ 2κ gives D ≥ 1 at χ = 0 (three existing lemmas) |
| `Chemotaxis.Paper1.Lemma_5_1_arbitrary_wave` | `Chemotaxis.Paper1.Lemma_5_1_arbitrary_wave_full_conclusion` | first two conjuncts, same hypotheses |
| `Chemotaxis.Paper1.paper1_Lemma_5_3` | `Chemotaxis.Paper1.Lemma_5_3.holds` | same statement (wrapper) |
| `Chemotaxis.Paper1.Lemma_5_3_arbitrary_profiles` | `Chemotaxis.Paper1.Lemma_5_3.holds` | same statement (wrapper) |
| `Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNeg_of_positive_logistic` | `Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic` | χ₀ < 0 ⇒ χ₀ ≤ 0; identical conclusion |
| `Chemotaxis.Paper2.paper2_theorem_1_1_intervalDomain_chiZero_strictLogistic` | `Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic` | χ₀ = 0 ⇒ χ₀ ≤ 0; identical conclusion |
| `Chemotaxis.Paper2.IntervalDomainTheorem12SlowBranchClosure.correctedTheorem12_intervalDomainM_model` | `Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM` | literally the same statement; its proof is the alias |
| `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_caseIV_all_m` | `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM` and `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_of_m_lt_one` (jointly) | case split on 1 ≤ m with an existential constant record, jointly (the m ≥ 1 case through `Theorem_1_3_intervalDomainM_caseIV_with_paperConstants`, itself implied by `correctedTheorem13_intervalDomainM`) |
| `Chemotaxis.Paper2.IntervalSharpSemigroupLogisticConditions.Theorem_1_3_intervalDomainM_caseIV_with_paperConstants` | `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM` | paper K is definitionally `theorem13CriticalK p`; for m ≥ 1 the (iv) guard holds; the legacy conclusion is a projection of the corrected one |
| `Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_4_interval_full_q_sigma_zero` | `Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_3_interval_full_q` | weakens `e^{-ωt}` to `e^{-(ω/2)t}` in the Lemma 2.3 row |
| `Chemotaxis.Paper2.Lemma_2_5_sharp_bound` | `Chemotaxis.Paper2.Lemma_2_5_full_statement` | its conjuncts 1 and 2, the latter instantiated at v = 1/β |
| `Chemotaxis.Paper3.Theorem_2_1_part1_corrected_intervalDomainM` | `Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM` | first conjunct (`.1`) |
| `Chemotaxis.Paper3.Theorem_2_1_part2_intervalDomainM` | `Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM` | second conjunct (`.2.1`) |
| `Chemotaxis.Paper3.Theorem_2_1_part3_intervalDomainM` | `Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM` | third conjunct (`.2.2.1`) |
| `Chemotaxis.Paper3.Theorem_2_1_part4_intervalDomainM_physicalMass` | `Chemotaxis.Paper3.Theorem_2_1_corrected_intervalDomainM` | fourth conjunct (`.2.2.2`), same constants `intervalDomainMPhysicalPart4Constants p` |
| `Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_concrete` | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum` | instance at `intervalDomainMSectorialPaper3Constants p M0 uBar vLower`, whose critical-spectrum proof is `rfl` |
| `Chemotaxis.Paper3.intervalDomain_Theorem_2_3_EventualGlobalStability` | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_3_EventualGlobalStability` | `intervalDomain` with `p.m = 1`: transport of solutions by `isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one` (example in checks.lean; the library does not state it) |
| `Chemotaxis.Paper3.intervalDomain_Theorem_2_4_EventualGlobalStabilityFormula` | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula` | `intervalDomain` with `p.m = 1`, same formula condition and `M0`: the same transport (example in checks.lean) |
| `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_minimal1_EventualGlobalStabilityFormula` | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula` | identical binders, `hcond` is the left disjunct (`Or.inl`) |
| `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_minimal2_EventualGlobalStabilityFormula` | `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula` | identical binders, `hcond` is the right disjunct (`Or.inr`) |
| `Chemotaxis.Paper1.paper1_lower_subsolution_gap_not_Lemma_4_2` | `Chemotaxis.Paper1.not_Lemma_4_2` | literally `not_Lemma_4_2` re-exported |
| `Chemotaxis.Paper2.not_Theorem_1_2_intervalDomain_when_a_pos_b_zero` | `Chemotaxis.Paper2.not_Theorem_1_2_intervalDomain_of_a_pos_b_zero` | numerical instance |
| `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_caseIVGuardCounter` | `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_of_m_lt_one` | instance at m = 1/4 |
| `Chemotaxis.Paper1.farLeft_floor_arbitraryFrame_false_chi_zero` | `Chemotaxis.Paper1.exists_genuine_convectiveEscape_counterexample_chi_zero` | its proof is five lines from the last conjunct |
| `Chemotaxis.M3Counterexample.minimalSensitivitySecondJet_neg` | `Chemotaxis.M3Counterexample.minimalSensitivitySecondJet_eq` | rewrite to the closed form, then `positivity` |
| `Chemotaxis.SlowChemotaxis.exists_datum_liminf_infValue_eq_zero` | `Chemotaxis.SlowChemotaxis.exists_datum_finite_time_vanishing` | last conjunct, by `liminf_infValue_eq_zero` |
| `Chemotaxis.HigherDim.finite_time_vanishing` | `Chemotaxis.HigherDim.no_solution_past` | the bound M rules out the upper side of the assumed alternative |
