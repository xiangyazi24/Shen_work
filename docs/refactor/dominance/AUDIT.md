# Dominance and label audit of the refactor roots

Scope: `docs/refactor/DOMINANCE_SPEC.md`, extended by the controller to a label audit of every root.
Worktree `~/repos/Shen_work_refactor` at `aae7b48a` (branch `refactor`), read only; no Lean was run.
Checks for every `dominated-by` claim are in `docs/refactor/dominance/checks.lean` (38 examples, not yet compiled).
Line numbers below are current lines, not the baseline lines of `ROOTS.md`.

Method. Every root of every item in `ROOTS.md` that has more than one root (44 items, 143 rows, counting the errata and
beyond-paper groups as items) was read in the Lean source together with the definitions it unfolds to. A row is
`dominated-by X` only when an `example` proving it from `X` in a few lines is written in `checks.lean`. For the label
audit, all 177 rows of the five constant-root tables (174 distinct declarations; three Paper 3 rows reuse Paper 2 roots)
were compared with the printed item in `papers/*.pdf`, or with the research note for beyond-paper rows. The three
slices (Paper 1, Paper 2, Paper 3 with their errata and beyond-paper rows) were read in parallel and then merged here.

## Summary

| Class | Paper 1 slice | Paper 2 slice | Paper 3 slice | Total |
|---|---|---|---|---|
| headline | 13 | 13 | 9 | 35 |
| dominated-by | 14 | 8 | 8 | 30 |
| distinct | 13 | 14 | 7 | 34 |
| auxiliary | 26 | 9 | 9 | 44 |
| rows in multi-root items | 66 | 44 | 33 | 143 |

Label audit: 177 rows checked, 81 relabelled (Paper 1 slice 26 of 72, Paper 2 slice 29 of 54, Paper 3 slice 26 of 51).
Two of the 81 are the same declaration seen from two rows (CRS-I Thm 1.1 = CRS-II Prop. 1.2; CRS-I Lemma 2.4 =
CRS-II Lemma A.5).

## Rows to demote (dominated, with a check in `checks.lean`)

Paper 1 (TW):
1. `Proposition_1_1_negative_branch` ← `paper1_Proposition_1_1_quotient_threshold` (first conjunct)
2. `paper1_Theorem_1_2_chi_nonpos_paperDatum` ← `paper1_Theorem_1_2_paperDatum_of_chi_lt_half` (`Or.inl`)
3. `paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical` ← `paper1_Theorem_1_2_paperDatum_of_chi_lt_half` (`Or.inr`)
4. `Theorem_1_3_amended_chi_nonpos` ← `Theorem_1_3_amended_of_chi_lt_half` (`Or.inl`)
5. `Theorem_1_3_amended_chi_neg` ← `Theorem_1_3_amended_of_chi_lt_half` (`Or.inl hχ.le`)
6. `Theorem_1_3_amended_chi_pos_of_lt_half` ← `Theorem_1_3_amended_of_chi_lt_half` (`Or.inr`)
7. `modifiedSemigroup_paper1_L1_Linfty_smoothing_abs` ← `heatSemigroup_paper1_L1_Linfty_smoothing_abs` (factor e^{−t})
8. `paper1_Lemma_2_5` ← `lemma_2_5` (same statement `Lemma_2_5`; either one can be the kept row)
9. `Lemma_4_2_chi_zero_strengthened_direct` ← `Lemma_4_2_chi_zero_subsolutions_of_D_ge_one` (κ̃ ≤ 2κ gives D ≥ 1)
10. `Lemma_5_1_arbitrary_wave` ← `Lemma_5_1_arbitrary_wave_full_conclusion` (first two conjuncts)
11. `paper1_Lemma_5_3` ← `Lemma_5_3.holds` (same statement)
12. `Lemma_5_3_arbitrary_profiles` ← `Lemma_5_3.holds` (same statement)
13. `paper1_lower_subsolution_gap_not_Lemma_4_2` ← `not_Lemma_4_2` (re-export, same proof term)
14. `farLeft_floor_arbitraryFrame_false_chi_zero` ← `exists_genuine_convectiveEscape_counterexample_chi_zero`

Paper 2 (CRS-I) and slow chemotaxis:
15. `paper2_chiNeg_of_positive_logistic` ← `paper2_chiNonpos_of_positive_logistic` (χ₀ < 0 ⇒ χ₀ ≤ 0)
16. `paper2_theorem_1_1_intervalDomain_chiZero_strictLogistic` ← `paper2_chiNonpos_of_positive_logistic` (χ₀ = 0 ⇒ χ₀ ≤ 0)
17. `correctedTheorem12_intervalDomainM_model` ← `correctedTheorem12_intervalDomainM` (alias)
18. `Theorem_1_3_intervalDomainM_caseIV_with_paperConstants` ← `correctedTheorem13_intervalDomainM` (paper K is `theorem13CriticalK p` by definition; guard automatic for m ≥ 1; the longest check in the file)
19. `Theorem_1_3_intervalDomainM_caseIV_all_m` ← `…_caseIV_with_paperConstants` and `…_of_m_lt_one` jointly (case split on 1 ≤ m; no single row implies it). With row 18 demoted it follows from `correctedTheorem13_intervalDomainM` plus `…_of_m_lt_one`
20. `Lemma_2_5_sharp_bound` ← `Lemma_2_5_full_statement` (two conjuncts)
21. `SlowChemotaxis.exists_datum_liminf_infValue_eq_zero` ← `SlowChemotaxis.exists_datum_finite_time_vanishing`. The converse also holds by a short filter argument, so if the CRS-I form (liminf of inf = 0) is preferred as the public row, demote the other one instead
22. `HigherDim.finite_time_vanishing` ← `HigherDim.no_solution_past` (the bound M rules out the blow-up side of the assumed alternative)

Paper 3 (CRS-II) and general-m stability:
23. `Theorem_2_1_part1_corrected_intervalDomainM` ← `Theorem_2_1_corrected_intervalDomainM` (`.1`)
24. `Theorem_2_1_part2_intervalDomainM` ← `Theorem_2_1_corrected_intervalDomainM` (`.2.1`)
25. `Theorem_2_1_part3_intervalDomainM` ← `Theorem_2_1_corrected_intervalDomainM` (`.2.2.1`)
26. `Theorem_2_1_part4_intervalDomainM_physicalMass` ← `Theorem_2_1_corrected_intervalDomainM` (`.2.2.2`)
27. `intervalDomainM_Theorem_2_2_Eventual_concrete` ← `intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum` (instance)
28. `intervalDomainM_Theorem_2_5_minimal1_EventualGlobalStabilityFormula` ← `intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula` (`Or.inl`)
29. `intervalDomainM_Theorem_2_5_minimal2_EventualGlobalStabilityFormula` ← `intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula` (`Or.inr`)
30. `M3Counterexample.minimalSensitivitySecondJet_neg` ← `M3Counterexample.minimalSensitivitySecondJet_eq`

Further candidates, not counted above:
- Conditional on the optional transport examples in `checks.lean` compiling: `intervalDomain_Theorem_2_3_EventualGlobalStability` and
  `intervalDomain_Theorem_2_4_EventualGlobalStabilityFormula` (m = 1 rows) follow from their `intervalDomainM` rows.
  `Proposition_2_5_intervalDomain` follows from the general-m row by a transport of about 10 lines that has not been written.
- Cross-item duplicates and instances (checks included where noted): CRS-II Lemmas A.2–A.4 are definitional aliases of CRS-I
  Lemmas 2.1–2.3 (`CorrectedLemma_A_k := CorrectedLemma_2_(k−1)`, checks included); `Lemma_2_4_interval_full_q_sigma_zero` is a
  weakening of the Lemma 2.3 row `Lemma_2_3_interval_full_q` (check included); the E3 numerical witness, the E4 `caseIVGuardCounter`
  and the E8 `…_original_allTime` rows are instances of a general row (checks included for E3 and E4).
- Rows that carry no content, found by the label audit: CRS-I Lemma 2.6 continuous-Lᵖ row (its hypothesis is false), the
  corrected CRS-I Lemma 2.2 (`‖u‖_q ≤ C‖u‖_q`), TW Lemma 5.2 (trivial given its hypothesis U′ ≤ 0), and the CRS-II rows for
  Lemma 3.1 (tautological) and Lemmas 3.2, 3.3, 3.5, 7.1, A.7, A.8 and Corollary 5.1 (each hypothesis is the conclusion, or unfolds
  to it). They are the only statements of their items, so the decision is whether to keep them with corrected labels or list the
  items as not formalized.

Regime merges (spec item b): see the remarks under TW Theorem 1.2 (three ∃-wave rows), TW Lemma 4.2 (the two paper-operator rows),
CRS-I Theorem 1.3 (`…_of_m_lt_one` with `…_chiNonpos_m_ge_one`) and CRS-II Theorem 2.5 (the 1 ≤ m < 2 and m = 2 rows merge
cleanly; the supercritical row only with an existential δ).

## Finding: `intervalDomain` and `intervalDomainM` at m = 1

The two records (`Chemotaxis/PDE/Interval/IntervalDomain.lean:714` and `:738`) differ only in `chemotaxisDiv` (flux `u` versus
`u ^ p.m`) and `crossDiffusionEnergyTerm` (power `pExp − 1` versus `pExp + p.m − 2`). Both fields coincide when `p.m = 1`.
On `intervalDomain` the exponent `p.m` never enters the equation: `classicalSolution_intervalDomain_linearFluxParams_iff`
(`Paper2/IntervalDomainTheorem13MinimalHypothesesForCaseIV.lean:140`) shows the solution predicate is independent of `m` by
`rfl`. So every `intervalDomain` row is a statement about the m = 1 system whatever its `p.m`.

What the library has: solution-level transports at m = 1, in both directions, some of them duplicated.
- Flux identity: `intervalDomainChemotaxisDivM_eq_of_m_eq_one` (`Paper3/IntervalDomainLinearizationAtUnitExponent.lean:22`).
- `intervalDomain` → `intervalDomainM`: `Paper2.IntervalDomainM.classicalSolution_intervalDomainM_of_m_eq_one`
  (`Paper2/IntervalDomainMCriticalLinfBound.lean:48`) and its duplicate `Paper3.isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one`
  (`Paper3/IntervalDomainLinearizationAtUnitExponent.lean:38`); global version `isPaper2GlobalClassicalSolution_intervalDomainM_of_m_eq_one` (same file, `:78`).
- `intervalDomainM` → `intervalDomain`: `Paper2.IntervalDomainM.classicalSolution_intervalDomain_of_m_eq_one`
  (`Paper2/IntervalDomainMCriticalLpSeed.lean:761`) and its duplicate `Paper3.isPaper2ClassicalSolution_of_intervalDomainM_of_m_eq_one`
  (`Paper3/IntervalDomainMEntropyStrong2Global.lean:34`); positive bounded global orbits:
  `positiveGlobalBoundedSolution_of_intervalDomainM_of_m_eq_one` (same file, `:75`) and its duplicate
  `positiveGlobalBoundedSolution_intervalDomain_of_M_m_one` (`Paper3/IntervalDomainMLinearFluxTransfer.lean:16`).

What it lacks: no statement-level transport. No theorem derives an `intervalDomain` headline predicate (`Theorem_2_3_…`,
`Theorem_2_4_…`, `Proposition_2_5`, …) from its `intervalDomainM` counterpart; a search of every file that mentions both predicate
forms found only `IntervalDomainTheorem12SlowBranchClosure.lean`, which proves the two forms independently. Consequences:
- The m = 1 `intervalDomain` rows are classed `distinct (encoding)` here.
- CRS-II Theorems 2.3 and 2.4: same predicate, same norms and same constants up to the domain record, so the m = 1 row follows
  from the `intervalDomainM` row by about 10 lines (lift the orbit with `isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one`;
  the remaining fields agree by unfolding). Written as the optional last section of `checks.lean`.
- CRS-II Theorem 2.5: no transport is possible from the general-m rows. The m = 1 row uses the printed threshold shape with
  λ* := 1 at `intervalDomainMinimalEventualBoxConstants`, while the general-m rows use `chiMinimal1FormulaM` / `chiMinimal2FullFormulaM`
  (minimum with the linear-stability bound) at `intervalDomainMMinimalEventualBoxConstants`. Neither threshold set contains the other.
- CRS-I Proposition 2.5: the linear-flux row is derivable from the general-m row in about 10 lines (not written).

## Dominance tables

### Paper 1 (TW), TW errata evidence, far-left χ = 4

#### Proposition 1.1

| Row | Class | Reason (one line) |
|---|---|---|
| `paper1_Proposition_1_1_quotient_threshold` | headline | proves the committed `Proposition_1_1` (both branches) |
| `proposition11_quotient_threshold_vacuous_at_gamma_one` | auxiliary | encoding audit (committed min = 0 at γ = 1) |
| `paper1PositiveCriticalThreshold_iff_exists_admissible_exponent` | auxiliary | characterization of the printed threshold; no PDE content |
| `Proposition_1_1_negative_branch` | dominated-by `paper1_Proposition_1_1_quotient_threshold` | literally the first conjunct of `Proposition_1_1` |

#### Theorem 1.1

| Row | Class | Reason (one line) |
|---|---|---|
| `Theorem_1_1.holds` | headline | both branches |
| `Theorem_1_1.exists_positive_wave` | auxiliary | non-vacuity witness (it also follows from `.holds`.2 at one explicit p, plus `ShenUpperBoundPositive`) |

#### Theorem 1.2

| Row | Class | Reason (one line) |
|---|---|---|
| `paper1_Theorem_1_2_paperDatum_of_chi_lt_half` | headline | ∀-wave stability on χ ≤ 0 ∨ (0 < χ < 1/2 ∧ α = m+γ−1) |
| `paper1_Theorem_1_2_chi_nonpos_paperDatum` | dominated-by `paper1_Theorem_1_2_paperDatum_of_chi_lt_half` | `Or.inl`, same conclusion |
| `paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical` | dominated-by `paper1_Theorem_1_2_paperDatum_of_chi_lt_half` | `Or.inr`, same conclusion |
| `paper1_Theorem_1_2_chi_neg_of_stable_regime` | distinct | ∃-wave form (constructed wave stable, threshold raised by `cStarLower`); needs the strict-barrier construction, so the ∀-wave rows do not imply it in a few lines |
| `paper1_Theorem_1_2_chi_zero_of_stable_regime` | distinct | ∃-wave form at χ = 0; needs the positive construction plus regularity, which `Theorem_1_1` drops |
| `paper1_Theorem_1_2_chi_pos_of_stable_regime_lt_half_lt_chiStar_critical` | distinct | ∃-wave form on 0 < χ < min(1/2, χ*); same reason |

Regime merge: the three ∃-wave rows have the same hypotheses (`p`, `hregime`) and literally the same conclusion shape (the
threshold is existential inside each), so one statement with hypothesis
`p.χ ≤ 0 ∨ (0 < p.χ ∧ p.χ < min (1/2) (chiStar p) ∧ p.α = p.m + p.γ − 1)` replaces them cleanly (χ < 0 and χ = 0 merge to
χ ≤ 0, since the χ < 0 proof only needs its own threshold). The two ∀-wave branch rows are already merged in the union.

#### Theorem 1.3

| Row | Class | Reason (one line) |
|---|---|---|
| `Theorem_1_3_amended_of_chi_lt_half` | headline | union χ ≤ 0 ∨ 0 < χ < 1/2 |
| `Theorem_1_3_amended_chi_nonpos` | dominated-by `Theorem_1_3_amended_of_chi_lt_half` | `Or.inl` |
| `Theorem_1_3_amended_chi_neg` | dominated-by `Theorem_1_3_amended_of_chi_lt_half` | `Or.inl hchi.le` (also by `…_chi_nonpos`) |
| `Theorem_1_3_amended_chi_pos_of_lt_half` | dominated-by `Theorem_1_3_amended_of_chi_lt_half` | `Or.inr` |
| `Theorem_1_3_amended.of_bounded_stability` | auxiliary | bridge `Theorem_1_2_amended_bounded → Theorem_1_3_amended` (the antecedent is never proved) |

#### Lemma 2.1

| Row | Class | Reason (one line) |
|---|---|---|
| `heatSemigroup_paper1_L1_Linfty_smoothing_abs` | headline | concrete L¹→L∞ kernel bound for e^{tΔ} |
| `modifiedSemigroup_paper1_L1_Linfty_smoothing_abs` | dominated-by `heatSemigroup_paper1_L1_Linfty_smoothing_abs` | `modifiedSemigroup = exp(−t)·heatSemigroup` by definition |
| `deriv_modifiedSemigroup_paper1_L1_Linfty_smoothing_abs` | distinct | gradient estimate, not implied |
| `Lemma_2_1_concrete_heatSemigroupEstimateData` | auxiliary | satisfiability witness for the abstract package (degenerate norms, see label audit) |
| `Lemma_2_1_boundedMeasurable_heatSemigroupEstimateData` | auxiliary | same, second degenerate package |

#### Lemma 2.2

| Row | Class | Reason (one line) |
|---|---|---|
| `Lemma_2_2_direct` | headline | (2.6) and (2.7) |
| `Lemma_2_2_embedding_estimate` | distinct | sup bound for Ψ; not part of (2.6)–(2.7) and not a projection of the other row |

#### Lemma 2.5

| Row | Class | Reason (one line) |
|---|---|---|
| `lemma_2_5` | headline | proof of `Lemma_2_5` |
| `paper1_Lemma_2_5` | dominated-by `lemma_2_5` | same statement; it is defined as `lemma_2_5` |

#### Lemma 4.2

| Row | Class | Reason (one line) |
|---|---|---|
| `PaperLemma_4_2_paperWaveOperator_of_conditions` | headline | part (1), paper operator, χ ≤ 0, α ≤ m+γ−1, D ≥ 1 |
| `PaperLemma_4_2_positive_paperWaveOperator_of_conditions` | distinct | part (1), 0 ≤ χ < min(1/2, χ*), α = m+γ−1 |
| `constant_subsolution_frozenWaveOperator_nonneg_of_half_bound_trap` | distinct | E2 repair of part (2) under abs(χ)M^γ ≤ 1/2, d ≤ 1/2 |
| `Lemma_4_2_chi_zero_subsolutions_of_D_ge_one` | distinct | χ = 0, any α, both parts, true frozen operator; the paper-operator rows need an α condition |
| `Lemma_4_2_chi_zero_strengthened_direct` | dominated-by `Lemma_4_2_chi_zero_subsolutions_of_D_ge_one` | κ̃ ≤ 2κ gives D ≥ 1 at χ = 0 (three existing lemmas) |

Regime merge: the two `PaperLemma_4_2_…_of_conditions` rows have identical conclusion and identical remaining hypotheses
(`hD`, `hD_ge_one`, `u`, `hu`), so a single statement with
`PaperLemma42ExactConditions p c κ κtilde M ∨ PositivePaperLemma42ExactConditions p c κ κtilde M` replaces them cleanly.
The χ = 0 rows cannot join that statement: they use another operator (`frozenWaveOperator`) and another D-threshold
(`subsolutionDThreshold`), and they cover α > m+γ−1.

#### Lemma 5.1

| Row | Class | Reason (one line) |
|---|---|---|
| `Lemma_5_1_arbitrary_wave_full_conclusion` | headline | all four parts |
| `Lemma_5_1_arbitrary_wave` | dominated-by `Lemma_5_1_arbitrary_wave_full_conclusion` | first two conjuncts, same hypotheses |

#### Lemma 5.3

| Row | Class | Reason (one line) |
|---|---|---|
| `Lemma_5_3.holds` | headline | proof of `Lemma_5_3` |
| `paper1_Lemma_5_3` | dominated-by `Lemma_5_3.holds` | same statement (wrapper) |
| `Lemma_5_3_arbitrary_profiles` | dominated-by `Lemma_5_3.holds` | same statement (wrapper) |

#### TW Thm 1.2–1.3 (E1), errata evidence

| Row | Class | Reason (one line) |
|---|---|---|
| `Theorem_1_2_amended` | auxiliary | definition (never proved as stated; the proved branches use paper data) |
| `Theorem_1_3_amended` | auxiliary | definition |
| `Theorem_1_2_amended_bounded` | auxiliary | definition (never proved) |
| `weight_kappa_not_between_perturbed_roots` | auxiliary | proof-gap obstruction |
| `weight_kappa_lt_rootMinus` | auxiliary | proof-gap obstruction (different hypotheses from the previous row) |
| `weight_positive_inside_stated_weight_window` | auxiliary | proof-gap obstruction |
| `weightRootMinus` | auxiliary | definition |
| `weight_printed_decay_factor_tendsto_atTop` | auxiliary | sign audit |
| `weight_corrected_decay_factor_tendsto_zero` | auxiliary | sign audit |
| `laboratoryWeightedL2Energy_eq_exp_mul_coMoving` | auxiliary | change-of-variables identity |
| `coordinate_weight_mismatch_nonvacuous` | auxiliary | witness |

#### TW Lemma 4.2 (E2), errata evidence

| Row | Class | Reason (one line) |
|---|---|---|
| `not_Lemma_4_2` | auxiliary | refutation |
| `paper1_lower_subsolution_gap_not_Lemma_4_2` | dominated-by `not_Lemma_4_2` | literally `not_Lemma_4_2` re-exported |

#### TW Lemma 4.1 (interface), errata evidence

| Row | Class | Reason (one line) |
|---|---|---|
| `not_Lemma_4_1` | auxiliary | interface refutation |
| `not_differentiableAt_upperBarrier_of_interface` | auxiliary | interface finding |

#### Far-left χ = 4: dispersion

| Row | Class | Reason (one line) |
|---|---|---|
| `dispersion_le_of_lt_turing` | headline | strict stability below the threshold |
| `dispersion_attains_at_sqrt` | distinct | location and value of the maximum |
| `dispersion_pos_of_gt_turing` | distinct | sharpness; follows from `dispersion_attains_at_sqrt`.1 only with nontrivial `nlinarith` algebra, so not counted as short |

#### Far-left χ = 4: entropy

| Row | Class | Reason (one line) |
|---|---|---|
| `wholeLineCauchyGlobalU_weighted_sharp_dissipation` | headline | inequality for the actual canonical orbit (m = γ = α = 1, χ ≥ 0) |
| `ChiOnePeriodicEntropySlice.sharp_entropy_production_le` | distinct | periodic flux-free model; not a specialization of the weighted slice |
| `ChiOneWeightedEntropySlice.weighted_resolver_le` | distinct | resolver estimate (an ingredient); different conclusion |
| `ChiOneWeightedEntropySlice.weighted_sharp_entropy_production_le` | distinct | abstract slice; the orbit row is an instance only after building the slice (not short) |

#### Far-left χ = 4: convergence

| Row | Class | Reason (one line) |
|---|---|---|
| `uniformCoMovingLeftEquilibriumConvergence_chiPos_upto_four_basinConditional` | headline | the conditional theorem |
| `EventualCoMovingLeftBand` | auxiliary | definition (hypothesis) |
| `ChiOneFarLeftDerivativeCompactness` | auxiliary | structure (hypothesis) |
| `UniformCoMovingLeftEquilibriumConvergence` | auxiliary | definition (conclusion) |

#### Far-left χ = 4: obstruction

| Row | Class | Reason (one line) |
|---|---|---|
| `convectiveEscapeProfile_no_uniform_left_floor` | auxiliary | counterexample for any U → 0 at +∞ (more general hypothesis than the wave row) |
| `IsTravelingWave.convectiveEscape_quantifier_obstruction` | auxiliary | counterexample with extra conjuncts (slice limits, no band) |
| `exists_genuine_convectiveEscape_counterexample_chi_zero` | auxiliary | concrete PDE counterexample |
| `farLeft_floor_arbitraryFrame_false_chi_zero` | dominated-by `exists_genuine_convectiveEscape_counterexample_chi_zero` | its proof is five lines from the last conjunct |

Class counts over the 66 rows of multi-root items: headline 13, dominated-by 14, distinct 13, auxiliary 26.

### Paper 2 (CRS-I), CRS-I errata evidence, slow chemotaxis

#### Proposition 1.1
| Row | Class | Reason (one line) |
|---|---|---|
| `correctedProposition_1_1_intervalDomainM` | headline | Overlap uniqueness plus canonical maximal continuation on `intervalDomainM`, all m |
| `correctedProposition_1_1_local_part_allExponents` | distinct | Local existence on the linear-flux `intervalDomain`, a different domain record; not implied without an m = 1 transport plus re-parametrisation |

#### Theorem 1.1
| Row | Class | Reason (one line) |
|---|---|---|
| `paper2_chiNonpos_of_positive_logistic` | headline | χ₀ ≤ 0, a, b > 0, α, γ ≥ 1 ⇒ `Theorem_1_1 intervalDomain p` |
| `paper2_chiNeg_of_positive_logistic` | dominated-by `paper2_chiNonpos_of_positive_logistic` | χ₀ < 0 ⇒ χ₀ ≤ 0; identical conclusion |
| `paper2_theorem_1_1_intervalDomain_chiZero_strictLogistic` | dominated-by `paper2_chiNonpos_of_positive_logistic` | χ₀ = 0 ⇒ χ₀ ≤ 0; identical conclusion |

#### Theorem 1.2
| Row | Class | Reason (one line) |
|---|---|---|
| `correctedTheorem12_intervalDomainM` | headline | `CorrectedTheorem_1_2 intervalDomainM p`, unconditional |
| `correctedTheorem12_intervalDomainM_model` | dominated-by `correctedTheorem12_intervalDomainM` | Literally the same statement; its proof is the alias |
| `Theorem_1_2_intervalDomain_of_logistic_guard` | distinct | Legacy `Theorem_1_2` on the linear-flux `intervalDomain`, a different domain and predicate |

#### Theorem 1.3
| Row | Class | Reason (one line) |
|---|---|---|
| `correctedTheorem13_intervalDomainM` | headline | N = 1, χ₀ > 0, corrected (i)–(iv) ⇒ every finite branch bounded, and for m ≥ 1 every maximal branch global and bounded |
| `Theorem_1_3_intervalDomainM_caseIV_with_paperConstants` | dominated-by `correctedTheorem13_intervalDomainM` | Paper K is definitionally `theorem13CriticalK p`; for m ≥ 1 the (iv) guard holds; the legacy conclusion is a projection of the corrected one |
| `Theorem_1_3_intervalDomainM_caseIV_all_m` | dominated-by `…_with_paperConstants` + `…_of_m_lt_one` (joint) | Case split on 1 ≤ m with an existential constant record; no single row implies it |
| `Theorem_1_3_intervalDomainM_of_m_lt_one` | distinct | m < 1, any χ₀, any constant record; correctedTheorem13 needs χ₀ > 0 and the guard |
| `Theorem_1_3_intervalDomainM_chiNonpos_m_ge_one` | distinct | χ₀ ≤ 0, m ≥ 1, any constant record; correctedTheorem13 needs χ₀ > 0 |

Regime merge: `…_of_m_lt_one` and `…_chiNonpos_m_ge_one` have the same conclusion `∀ C, Theorem_1_3 intervalDomainM p C` and no other hypotheses. One statement `(p.m < 1 ∨ (p.χ₀ ≤ 0 ∧ 1 ≤ p.m)) → ∀ C, Theorem_1_3 intervalDomainM p C` would replace both cleanly. Once the joint dominance is accepted, `caseIV_all_m` can go.

#### Lemma 2.1
| Row | Class | Reason (one line) |
|---|---|---|
| `Lemma_2_1_intervalDomain_sharp` | headline | Genuine (2.1)/(2.2) for q = 2, A = −Δ + µ shifted cosine model |
| `intervalDomain_CorrectedLemma_2_1` | distinct | Different data (helper operator, σ-blind norm; see label audit); not implied by the q = 2 row |
| `Lemma_2_1_interval_full_q_sigma_zero` | distinct | σ = 0, all q > 1, shifted full-kernel operator; a different regime and operator from q = 2 |

#### Lemma 2.2
| Row | Class | Reason (one line) |
|---|---|---|
| `Lemma_2_2_intervalDomain_sharp` | headline | Genuine spectral Hölder embedding for q = 2 |
| `intervalDomain_CorrectedLemma_2_2` | distinct | Trivially true, `‖u‖_q ≤ C‖u‖_q` (both norms are `intervalDomainLpNorm`); demotion candidate |

#### Lemma 2.3
| Row | Class | Reason (one line) |
|---|---|---|
| `Lemma_2_3_interval_full_q` | headline | `‖e^{-ωt}∂ₓS(t)f‖_q ≤ C(1+t^{-1/2})e^{-ωt}‖f‖_q`, full Neumann kernel |
| `intervalDomain_CorrectedLemma_2_3` | distinct | Different operator (zeroth-reflection helper) and factor `1/(2√π t)` |

#### Lemma 2.4
| Row | Class | Reason (one line) |
|---|---|---|
| `intervalDomain_CorrectedLemma_2_4` | distinct | Degenerate: σ does not enter (fractional norm = `L^q`); helper operator |
| `Lemma_2_4_interval_full_q_sigma_zero` | distinct within the item; cross-item dominated-by `Lemma_2_3_interval_full_q` | Weakens `e^{-ωt}` to `e^{-(ω/2)t}` in the Lemma 2.3 row (example in checks) |

#### Lemma 2.5
| Row | Class | Reason (one line) |
|---|---|---|
| `Lemma_2_5_full_statement` | headline | Inequality, equality at 1/β, monotonicity, both limits |
| `Lemma_2_5_sharp_bound` | dominated-by `Lemma_2_5_full_statement` | Its conjuncts 1 and 2, the latter instantiated at v = 1/β |

#### Lemma 2.6
| Row | Class | Reason (one line) |
|---|---|---|
| `Lemma_2_6_intervalDomain_concrete_terminal` | headline | Terminal-window bounds for concrete classical solutions |
| `Lemma_2_6_intervalDomain_from_continuous_lp_bounds` | distinct (vacuous) | Carried hypothesis is false (see label audit); demotion candidate |

#### Proposition 2.5
| Row | Class | Reason (one line) |
|---|---|---|
| `Proposition_2_5_intervalDomainM_of_restarted_affine_general` | headline | General-m interval |
| `Proposition_2_5_intervalDomain` | distinct | Linear-flux domain; derivable from the general-m row via `linearFluxParams` + `classicalSolution_intervalDomainM_of_m_eq_one` in about 10 lines (not written; demotion candidate) |

#### Errata CRS-I Thm 1.2 (E3)
| Row | Class | Reason (one line) |
|---|---|---|
| `not_Theorem_1_2_intervalDomain_of_a_pos_b_zero` | auxiliary | General refutation, a > 0 = b, m = 1 |
| `not_Theorem_1_2_intervalDomain_when_a_pos_b_zero` | auxiliary; dominated-by `not_Theorem_1_2_intervalDomain_of_a_pos_b_zero` | Numerical instance |
| `CorrectedTheorem_1_2` | auxiliary | Definition |

#### Errata CRS-I Thm 1.3 (E4)
| Row | Class | Reason (one line) |
|---|---|---|
| `Theorem_1_3_intervalDomainM_caseIVGuardCounter` | auxiliary; cross-item dominated-by `Theorem_1_3_intervalDomainM_of_m_lt_one` | Instance at m = 1/4 |
| `CorrectedTheorem_1_3_OneDimensional` | auxiliary | Definition |

#### Errata CRS-I Prop 1.1 (E5)
| Row | Class | Reason (one line) |
|---|---|---|
| `not_finiteHorizonAlternativeForAllSolutions_of_positive_equilibrium` | auxiliary | Refutation of the over-literal producer |
| `CorrectedProposition_1_1_intervalDomainM` | auxiliary | Definition |

Single-root errata items (no dominance): `not_IntervalDomainTheorem13CriterionData_of_real_regime` (interface, auxiliary) and `not_Lemma_2_7_intervalDomain` (E6, auxiliary).

#### Slow chemotaxis, interval
| Row | Class | Reason (one line) |
|---|---|---|
| `SlowChemotaxis.exists_datum_finite_time_vanishing` | headline | Datum: every maximal branch finite, `u < 3`, small values near Tmax |
| `SlowChemotaxis.exists_datum_liminf_infValue_eq_zero` | dominated-by `SlowChemotaxis.exists_datum_finite_time_vanishing` | Last conjunct by `liminf_infValue_eq_zero` (the converse also holds with a short filter argument; if the Part I form is preferred as the public row, keep it and demote the other instead) |
| `SlowChemotaxis.exists_datum_with_bounded_lifespan` | distinct | Lifespan cap for every classical solution, not only maximal branches; not implied by the branch statements |

#### Slow chemotaxis, smooth domain
| Row | Class | Reason (one line) |
|---|---|---|
| `HigherDim.Existence.exists_datum_finite_time_vanishing` | headline | Existence of a branch, and every branch finite and vanishing, unconditional |
| `HigherDim.no_solution_past` | headline | Lifespan cap and uniform bound for every classical solution; not implied by the branch statement |
| `HigherDim.finite_time_vanishing` | dominated-by `HigherDim.no_solution_past` | The bound M rules out the upper side of the assumed alternative |
| `HigherDim.Existence.exists_maximal_solution` | distinct | Existence of a branch for every positive continuous datum |
| `HigherDim.Existence.finite_mild_escape_limit` | auxiliary | Mild-class blow-up criterion (bridge) |
| `HigherDim.Existence.maximal_branch_finite_of_bounded_lifespan` | auxiliary | Conditional bridge (hypothesis `hlife`) |

### Paper 3 (CRS-II), CRS-II errata evidence, general-m stability

#### Proposition 1.4

| Row | Class | Reason |
|---|---|---|
| `intervalDomain_Proposition_1_4` | headline | `∀ p, Proposition_1_4 intervalDomain p`, no hypothesis |
| `paper3_Proposition_1_4_of_Paper2_Theorem_1_2` | auxiliary | bridge `Paper2.Theorem_1_2 D p → Proposition_1_4 D p` for arbitrary `D`; not implied by the interval row (other `D`), does not imply it without `Theorem_1_2 intervalDomain p` |

#### Theorem 2.1

| Row | Class | Reason |
|---|---|---|
| `Theorem_2_1_corrected_intervalDomainM` | headline | `Theorem_2_1_corrected` is the conjunction of the four parts |
| `Theorem_2_1_part1_corrected_intervalDomainM` | dominated-by `Theorem_2_1_corrected_intervalDomainM` | first conjunct (`.1`) |
| `Theorem_2_1_part2_intervalDomainM` | dominated-by `Theorem_2_1_corrected_intervalDomainM` | second conjunct (`.2.1`) |
| `Theorem_2_1_part3_intervalDomainM` | dominated-by `Theorem_2_1_corrected_intervalDomainM` | third conjunct (`.2.2.1`) |
| `Theorem_2_1_part4_intervalDomainM_physicalMass` | dominated-by `Theorem_2_1_corrected_intervalDomainM` | fourth conjunct (`.2.2.2`), same constants `intervalDomainMPhysicalPart4Constants p` |

#### Theorem 2.2

| Row | Class | Reason |
|---|---|---|
| `intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum` | headline | every package `C` with `Paper3ConstantsUsesCriticalSpectrum`; the predicate reads only `C.chiCritical` |
| `intervalDomainM_Theorem_2_2_Eventual_concrete` | dominated-by `…_of_critical_spectrum` | instance at `intervalDomainMSectorialPaper3Constants p M0 uBar vLower`, whose critical-spectrum proof is `rfl`; the source proves it in one line this way |

#### Theorem 2.3

| Row | Class | Reason |
|---|---|---|
| `intervalDomainM_Theorem_2_3_EventualGlobalStability` | headline | general-m `intervalDomainM`, every `p` |
| `intervalDomain_Theorem_2_3_EventualGlobalStability` | distinct (encoding) | `intervalDomain` with `p.m = 1`, different domain record and norm package; follows from the M row at `m = 1` by the transport example in `checks.lean` (optional section), which the library does not state |

#### Theorem 2.4

| Row | Class | Reason |
|---|---|---|
| `intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula` | headline | general-m, all four branches, same `M0 = unitIntervalNormalizedResolverGradientConstant p` |
| `intervalDomain_Theorem_2_4_EventualGlobalStabilityFormula` | distinct (encoding) | `intervalDomain`, `p.m = 1`; same formula condition and `M0`, so it follows from the M row by the transport example in `checks.lean` (optional section) |

#### Theorem 2.5

| Row | Class | Reason |
|---|---|---|
| `intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula` | headline | `1 ≤ m < 2`, hypothesis `MinimalGlobalStabilityFormulaConditionFullM := ConditionM ∨ Condition2M`; proof is `rcases` on the two branch theorems |
| `intervalDomainM_Theorem_2_5_minimal1_EventualGlobalStabilityFormula` | dominated-by the full row | identical binders, `hcond` is the left disjunct (`Or.inl`) |
| `intervalDomainM_Theorem_2_5_minimal2_EventualGlobalStabilityFormula` | dominated-by the full row | identical binders, `hcond` is the right disjunct (`Or.inr`) |
| `intervalDomainM_Theorem_2_5_critical_EventualGlobalStabilityFormula` | distinct (regime) | `m = 2` plus `CriticalMinimalLpAdmissibility`; the full row needs `m < 2` |
| `intervalDomainM_Theorem_2_5_supercritical_smallSensitivity` | distinct (regime) | every `m > 1`, hypotheses linear stability, a basin radius `δ` with `IntervalDomainMMinimalSupBasinRadius`, and `χ₀ < supercriticalSmallSensitivityThresholdM p u* δ`; no FullM condition |
| `intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula` | distinct (encoding and threshold) | `intervalDomain`, `m = 1`, condition `MinimalGlobalStabilityFormulaCondition` (printed shape `min(χβ/2, √χβ, 2√(μλ*)(1+v)^β/(νΓ))` with λ* := 1) at `intervalDomainMinimalEventualBoxConstants`; the M rows use `chiMinimal1FormulaM` / `chiMinimal2FullFormulaM` (min with the linear-stability bound, no λ*) at different box constants. Neither threshold set contains the other, so no transport gives it |

Regime merge (b): the full row and the `m = 2` row have the same conclusion and the same hypotheses apart from
`hm` and `hadm`, so one statement with hypothesis `(1 ≤ p.m ∧ p.m < 2) ∨ (p.m = 2 ∧ CriticalMinimalLpAdmissibility p u*)`
replaces both cleanly. The supercritical row has a different hypothesis set with an extra parameter `δ`; a disjunct
`1 < p.m ∧ χ₀ < χ_lin ∧ ∃ δ, 0 < δ ∧ δ < u* ∧ basin δ ∧ χ₀ < threshold δ` would fold it in, but less cleanly.
The m = 1 `intervalDomain` row cannot be merged (other domain record and other threshold).

#### Errata evidence, CRS-II

| Item | Row | Class | Reason |
|---|---|---|---|
| Thm 2.1(1) (E7) | `not_Theorem_2_1_part1_intervalDomain_pureDecay` | auxiliary | refutation (genuine constant orbit `u' = −u²`) |
| Thm 2.1(1) (E7) | `Theorem_2_1_part1_corrected` | auxiliary | definition |
| Thms 2.2–2.5 (E8) | `not_intervalDomain_Theorem_2_5_of_stabilityCondition` | auxiliary | refutation, general form |
| Thms 2.2–2.5 (E8) | `not_intervalDomain_Theorem_2_5_original_allTime` | auxiliary | concrete instance of the previous row (proof applies it plus `norm_num`) |
| Thms 2.2–2.5 (E8) | `EventualExponentialC1ConvergenceWith` | auxiliary | definition |
| Thm 2.5 (counterexample) | `minimal_equilibrium_global_stability_false_m3` | auxiliary | counterexample; not implied by the steady-state row by a short argument (needs the uniform bounds on ℝ) |
| Thm 2.5 (counterexample) | `exists_nonconstant_minimal_steady_below_threshold_m3` | auxiliary | the steady state behind it |

#### Beyond-paper, general-m stability

| Item | Row | Class | Reason |
|---|---|---|---|
| General-m stability | `MinimalGlobalStabilityFormulaConditionFullM` | auxiliary | definition |
| General-m stability | `intervalDomainM_supercritical_smallSensitivity_exists_threshold` | headline | discharges the basin radius existentially; uses the supercritical Theorem 2.5 row plus `exists_intervalDomainMMinimalSupBasinRadius_of_linearlyStable` |
| General-m stability | `intervalDomainM_negativePower_oscillation_le` | distinct | route lemma (slice oscillation bound) of the supercritical row |
| General-m stability | `intervalDomainM_minimal_exists_late_supClose_smallSensitivity` | distinct | route lemma (late basin entry) of the supercritical row |
| m = 3 branch | `minimalSensitivityFirstJet_eq_zero` | headline | χ′(0) = 0 |
| m = 3 branch | `minimalSensitivitySecondJet_eq` | headline | closed form of χ″(0) |
| m = 3 branch | `minimalSensitivitySecondJet_neg` | dominated-by `minimalSensitivitySecondJet_eq` | rewrite to the closed form, then `positivity`; the source proof is exactly this |

The two route lemmas of the general-m item are reachable from the supercritical headline; they are roots only because
the research note cites them. They can stay (cited evidence) or be demoted to non-root without loss.

## Label audit

Every root whose status text in `ROOTS.md` overstates or misstates what the Lean statement says, with the exact corrected
label text (one entry per row; evidence as file:line). Two cross-cutting causes account for many entries:
the linear-flux `intervalDomain` record, on which `p.m` never enters the equation (labels "faithful on the interval" mean
the m = 1 system), and hypothesis packages whose field is the conclusion itself (labels "conditional on …" hide that nothing
is proved). The two errors already found by the controller (CRS-I Theorem 1.1 and Lemma 2.4 / CRS-II Lemma A.5) are
confirmed and included, with the wording of README `aae7b48a`.

Count: 177 rows checked, 81 relabelled (79 distinct declarations).

### Paper 1 slice (72 rows)

Cross-cutting point that runs through every Theorem 1.2 / 1.3 row: the printed "c** − γ − γ⁻¹ = O(|χ|^{1/6}) as χ → 0" is encoded
as `StabilitySpeedThresholdFamilyAsymptotic p cStarStar` (`TravelingWaveEstimates.lean:3603-3606`): an ε–δ clause, for one fixed
p, on a free family `cStarStar : ℝ → ℝ` with δ existential. Only the value `cStarStar p.χ` is used, and for p.χ ≠ 0 the clause
does not constrain it (δ ≤ |p.χ| is allowed). `correctedCStarStar` exploits this: it redefines the value at χ = p.χ
(`Theorem12ConcreteBudget.lean:108-109`, `if χ = p.χ then concreteRequiredSpeed p else cStarStarWitness p χ`), and so does
`cStarStarNeg` (`Theorem12NegativeChiStability.lean:34-37`). At p.χ = 0 the clause does pin the threshold to γ + γ⁻¹.

- `Chemotaxis.Paper1.paper1_Proposition_1_1_quotient_threshold` (Proposition 1.1): current "unconditional for the committed encoding `Proposition_1_1`; that encoding's positive-critical threshold is vacuous at γ = 1 where the printed one is not (see next row)" → corrected "unconditional for the committed encoding `Proposition_1_1`, whose positive-critical threshold min((m+γ−1)/(2m−1), (m+γ−1)/(γ−1)) is never wider than the printed min((2m−1)/(m−1), (m+γ−1)/(γ−1)) and is often strictly narrower: the first ratio is mis-transcribed (m = γ = 2 gives χ < 1, printed χ < 3) and the window is empty at γ = 1. The printed critical window is not fully covered." — the label names only the γ = 1 defect. Evidence: `TravelingWaveEstimates.lean:3531-3534`, `Proposition11PositiveErrata.lean:10-20`.
- `Chemotaxis.Paper1.Theorem_1_1.holds` (Theorem 1.1): current "faithful, both sign branches constructed" → corrected "faithful up to the wave predicate: `IsTravelingWave` states the profile ODEs with `deriv`/`iteratedDeriv` but not differentiability of U, V, and the construction's `TravelingWaveRegularity` is dropped from the conclusion; both sign branches constructed" — `TravelingWaveDefinitions.lean:126-135`. The repository itself records this at `Theorem12Corrected.lean:21-24`.
- `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_neg_of_stable_regime` (Theorem 1.2): current "corrected per ERRATA E1 (weight window from `weightRootMinus`, co-moving weight); χ < 0" → corrected "corrected per ERRATA E1 (weight window from `weightRootMinus`, co-moving weight); χ < 0; existence form only: above a threshold raised to max(·, `cStarLower p`), one constructed regular wave per speed is stable. Stability of every wave satisfying (1.19) is not stated, and the O(|χ|^{1/6}) asymptotic does not constrain the threshold used." — conclusion `∃ U V, IsTravelingWave ∧ … ∧ ∀ eta …` at `Theorem12NegativeChiStability.lean:82-104`; printed is ∀ waves (TW p.8).
- `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_zero_of_stable_regime` (Theorem 1.2): current "corrected per ERRATA E1; χ = 0, critical exponent α = m + γ − 1" → corrected "corrected per ERRATA E1; χ = 0, critical exponent α = m + γ − 1; existence form only: for each speed above the threshold, one constructed regular wave is stable. Stability of every wave satisfying (1.19) is not stated." — `Theorem12ZeroChiStability.lean:44-62` (∃ U V).
- `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_pos_of_stable_regime_lt_half_lt_chiStar_critical` (Theorem 1.2): current "corrected per ERRATA E1; conditional on 0 < χ < min(1/2, chiStar p) and α = m + γ − 1 (the printed range 1/2 ≤ χ < χ* is not covered)" → corrected "corrected per ERRATA E1; 0 < χ < min(1/2, chiStar p), α = m + γ − 1 (printed 1/2 ≤ χ < χ* not covered); existence form only: one constructed regular wave per speed is stable, not every wave satisfying (1.19); the O(|χ|^{1/6}) asymptotic does not constrain the threshold used" — `Theorem12PositiveChiBelowHalfCritical.lean:36-56` (∃ U V).
- `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_nonpos_paperDatum` (Theorem 1.2): current "corrected per ERRATA E1, paper's phase space of initial data; χ ≤ 0" → corrected "corrected per ERRATA E1, paper's phase space of initial data; χ ≤ 0; for every wave carrying `TravelingWaveRegularity` (which adds Lemma 5.1's |V|, |V′| ≤ Mχ^γ and U′ → 0 at ±∞ as hypotheses); the O(|χ|^{1/6}) asymptotic does not constrain the threshold used when χ < 0" — `WholeLineWeightedRegularityChiNonposForPaperData.lean:24-47`, `TravelingWaveEstimates.lean:2640-2652`.
- `Chemotaxis.Paper1.paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical` (Theorem 1.2): current "corrected, paper's phase space; 0 < χ < 1/2" → corrected "corrected per ERRATA E1, paper's phase space; 0 < χ < 1/2, α = m + γ − 1 (printed 1/2 ≤ χ < χ* not covered); waves carry `TravelingWaveRegularity`; the O(|χ|^{1/6}) asymptotic does not constrain the threshold used" — `WholeLineChiPosStabilityForPaperData.lean:29-51`.
- `Chemotaxis.Paper1.paper1_Theorem_1_2_paperDatum_of_chi_lt_half` (Theorem 1.2): current "corrected, union χ ≤ 0 or 0 < χ < 1/2" → corrected "corrected per ERRATA E1, paper's phase space; union χ ≤ 0 or (0 < χ < 1/2 ∧ α = m + γ − 1); waves carry `TravelingWaveRegularity`; the O(|χ|^{1/6}) asymptotic does not constrain the threshold used when χ ≠ 0" — `WholeLineChiPosStabilityForPaperData.lean:76-101`.
- `Chemotaxis.Paper1.Theorem_1_3_amended_chi_nonpos` (Theorem 1.3): current "corrected (`Theorem_1_3_amended`: regular wave class, repaired weight window); χ ≤ 0" → corrected "corrected (`Theorem_1_3_amended`: regular wave class, common tail exponent κ₁ > κ⁻ instead of κ₁ > κ); χ ≤ 0; the O(|χ|^{1/6}) asymptotic of c** does not constrain the threshold used when χ < 0" — `Theorem13ChiNonposNatural.lean:54-72`.
- `Chemotaxis.Paper1.Theorem_1_3_amended_chi_neg` (Theorem 1.3): current "corrected; χ < 0" → corrected "corrected (regular wave class, κ₁ > κ⁻); χ < 0; the O(|χ|^{1/6}) asymptotic of c** does not constrain the threshold used" — `Theorem13ChiNonposNatural.lean:147-165`.
- `Chemotaxis.Paper1.Theorem_1_3_amended_chi_pos_of_lt_half` (Theorem 1.3): current "corrected; conditional on 0 < χ < 1/2" → corrected "corrected (regular wave class, κ₁ > κ⁻); 0 < χ < 1/2 (printed 1/2 ≤ χ < χ* not covered); the O(|χ|^{1/6}) asymptotic of c** does not constrain the threshold used" — `Theorem13ChiPosNatural.lean:30-47`.
- `Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half` (Theorem 1.3): current "corrected; union χ ≤ 0 or 0 < χ < 1/2" → corrected "corrected (regular wave class, κ₁ > κ⁻); union χ ≤ 0 or 0 < χ < 1/2; the O(|χ|^{1/6}) asymptotic of c** does not constrain the threshold used when χ ≠ 0" — `Theorem13ChiPosNatural.lean:119-136`.
- `Chemotaxis.Paper1.Lemma_2_1_concrete_heatSemigroupEstimateData` (Lemma 2.1): current "the abstract package `Lemma_2_1 S` is proved for a concrete whole-line package (L¹ inputs, damped semigroup); the printed Lᵖ→L^q estimate is not stated as such" → corrected "satisfiability witness for the abstract package only. In this package the 'Lᵖ norm' is the L¹ norm, the 'L^q' and 'L∞' norms are |u(0)|, the gradient norm is identically 0 (so (2.2) is trivial), and the semigroup is rescaled by √(4πt)·e^{−t}. None of (2.1)–(2.3) is stated." — `TravelingWaveEstimatesBase.lean:467-498`.
- `Chemotaxis.Paper1.Lemma_2_1_boundedMeasurable_heatSemigroupEstimateData` (Lemma 2.1): current "same, bounded-measurable package" → corrected "satisfiability witness for the abstract package only. In this package the 'Lᵖ norm' is a chosen sup bound, the 'L^q' and 'L∞' norms are |u(0)|, the gradient norm is identically 0, and the semigroup carries an extra e^{−t}. None of (2.1)–(2.3) is stated." — `TravelingWaveEstimatesBase.lean:766-796, 978-985`.
- `Chemotaxis.Paper1.heatSemigroup_paper1_L1_Linfty_smoothing_abs` (Lemma 2.1): current "L¹→L∞ smoothing of e^{tΔ} (the p = 1, q = ∞ case)" → corrected "L¹→L∞ smoothing of the undamped e^{tΔ}; p = 1, q = ∞ lies outside the printed range 1 < p ≤ q < ∞, so this is a supporting estimate, not a case of Lemma 2.1" — TW p.12 (Lemma 2.1 assumes 1 < p ≤ q < ∞); `TravelingWaveEstimatesBase.lean:419-425`.
- `Chemotaxis.Paper1.Lemma_2_2_direct` (Lemma 2.2): current "faithful (kernel and derivative formula)" → corrected "(2.7) faithful; (2.6) holds by definition: `Psi` is defined as the kernel integral, so its identification with (2.5) and with the solution of (2.4) is not part of this row" — `TravelingWaveDefinitions.lean:268-269`, `TravelingWaveEstimatesBase.lean:1030-1037` (`rfl`).
- `Chemotaxis.Paper1.Lemma_2_2_embedding_estimate` (Lemma 2.2): current "faithful (sup bound)" → corrected "supplementary bound ∃ C, |Ψ(·;u,λ,μ)| ≤ C for bounded u; printed Lemma 2.2 states only (2.6)–(2.7)" — TW p.12; `TravelingWaveEstimatesBase.lean:1089-1097`.
- `Chemotaxis.Paper1.paper1_Lemma_2_5` (Lemma 2.5): current "faithful; \"κ₁ ≪ 1\" made explicit as κ₁ < √l / 2" → corrected "faithful; \"κ₁ ≪ 1\" encoded as ∃ kMax > 0, ∀ k < kMax (the proof takes kMax = √l/2, which the statement does not show)" — `TravelingWaveEstimatesBase.lean:1138-1141`, `Lemma25Estimates.lean:780`.
- `Chemotaxis.Paper1.Lemma_4_1_strengthened_away_from_interface_direct` (Lemma 4.1): current "faithful form (separate barriers, away from the interface); the Lean `Lemma_4_1` Prop over-states the paper and is refuted (`not_Lemma_4_1`, interface finding)" → corrected "modified form, not the printed statement. It uses the true frozen operator `frozenWaveOperator`, not the paper's A(W;u) (`paperWaveOperator`), and asserts the min-barrier inequality only off the interface, so W = M is covered only on x < −ln M/κ, not on ℝ. The χ ≤ 0 branch carries the plateau source bound V ≤ u^γ and replaces 'c > c*, M ≤ M_{χ,κ,m,γ}' by γκ < 1, κm ≤ 1 and an explicit M-bound. The χ ≥ 0 branch adds mκ ≤ 1. The Lean `Lemma_4_1` Prop over-states the paper and is refuted (`not_Lemma_4_1`, interface finding)." — `TravelingWaveEstimates.lean:1594-1620`, `TravelingWaveEstimatesBase.lean:1470-1483`.
- `Chemotaxis.Paper1.PaperLemma_4_2_paperWaveOperator_of_conditions` (Lemma 4.2): current "corrected per ERRATA E2: strengthened (explicit conditions incl. D ≥ 1), χ ≤ 0 lower barrier" → corrected "printed part (1), the exponential lower barrier for the paper operator A, restricted to χ ≤ 0 and α ≤ m + γ − 1 with the extra hypothesis D ≥ 1; part (2), the E2 erratum, is not covered here" — printed Lemma 4.2 has no sign or α condition (TW p.27); `WaveLemma42Paper.lean:47-56, 1817-1823`.
- `Chemotaxis.Paper1.PaperLemma_4_2_positive_paperWaveOperator_of_conditions` (Lemma 4.2): current "corrected per ERRATA E2, χ ≥ 0 lower barrier" → corrected "printed part (1), the exponential lower barrier for the paper operator A, restricted to 0 ≤ χ < min(1/2, χ*) and α = m + γ − 1 with the extra hypothesis D ≥ 1; part (2) not covered" — `WaveLemma42Paper.lean:1883-1894, 2594-2600`.
- `Chemotaxis.Paper1.Lemma_4_2_chi_zero_subsolutions_of_D_ge_one` (Lemma 4.2): current "corrected per ERRATA E2, χ = 0 slice" → corrected "χ = 0 slice of both parts, with the extra hypothesis D ≥ 1" — `TravelingWaveEstimates.lean:636-650`.
- `Chemotaxis.Paper1.Lemma_5_1_arbitrary_wave_full_conclusion` (Lemma 5.1): current "faithful, arbitrary regular wave with identified resolver" → corrected "(1) faithful. (2) U′ → 0 at ±∞ is carried by the hypothesis `TravelingWaveRegularity.deriv_U_tendszero`, not proved. (3) and (4) appear only as existential constants (∃ B; ∃ B1 B2), not the explicit printed bounds (5.3)–(5.4), and the proof of (3) uses the regularity hypothesis alone. Arbitrary regular wave with identified resolver." — `Lemma51ArbitraryWaveFull.lean:288-318` (proof lines 319-325 take (2) from `hreg`).
- `Chemotaxis.Paper1.Lemma_5_2_arbitrary_monotone_wave` (Lemma 5.2): current "faithful, arbitrary monotone wave" → corrected "trivial as stated: the carried hypothesis U′ ≤ 0 (absent from the paper) gives U′/U ≤ 0 < B for every B > 0. The printed bound U_x/U ≤ M̂ for arbitrary stationary solutions is not stated." — `Lemma52ArbitraryMonotoneWave.lean:11-20`; TW p.38.
- `Chemotaxis.Paper1.paper1_lower_subsolution_gap_not_Lemma_4_2` (TW Lemma 4.2 (E2)): current "refutation, second witness" → corrected "re-export of `not_Lemma_4_2` (same statement, same proof term), not a second witness" — `WaveLowerBarrierData.lean:48-49`.
- `Chemotaxis.Paper1.not_Lemma_4_2` (TW Lemma 4.2 (E2)): current "refutation (paper erratum)" → corrected "refutation of the Lean `Lemma_4_2` Prop. That Prop uses the true frozen operator `frozenWaveOperator` and the older D-threshold constant `subsolutionK`, not the printed A(W;u) and K. The printed part (2) fails by the same mechanism (ERRATA.tex:246-276), but the printed statement is not the Lean statement." — `TravelingWaveEstimates.lean:1623-1635`, `WaveLemma42Paper.lean:14-16`.

Checked: 72 roots, 26 relabelled.

Could not verify: none. Every declaration was located and read.

Not relabelled, but noted:
(a) Every Cauchy-problem conclusion (Props 1.1–1.2, Theorem 1.2) asserts that *some* global classical solution from u₀ has the property (`∃ u v`). Uniqueness is not part of the statement.
(b) `Theorem_1_2_amended` and `Theorem_1_2_amended_bounded` (E1 definition rows) are never proved. The proved ∀-wave branches use `PaperNonnegativeInitialDatum`, not `NonnegativeInitialDatum`.
(c) The far-left convergence theorem applies to an arbitrary `orbit : ℝ → ℝ → ℝ`; the PDE enters only through `ChiOneFarLeftDerivativeCompactness`, as its label says.

### Paper 2 slice (54 rows)

Roots whose label overstates or misstates. "LF" marks rows that sit on the linear-flux `intervalDomain`, where `p.m` does not enter the PDE. Their faithful content is the m = 1 equation.

- `Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic` (Thm 1.1): current "faithful on `intervalDomain` for χ₀ ≤ 0 with a, b > 0 and α, γ ≥ 1; the a = b = 0 branch is vacuous here (no separate headline found)" → corrected "weaker than printed, on the linear-flux `intervalDomain` (m enters only through the guard 1 ≤ m, not the equation) for χ₀ ≤ 0 with a, b > 0 and α, γ ≥ 1: `Tmax` is some positive time, not the maximal existence time, so the bound (1.21) is asserted only on (0, Tmax); for m ≥ 1 the solution is global but the bound is not asserted for all t > 0; the a = b = 0 branch is vacuous here". Why: `GlobalExistenceCriteria.lean:1367-1373` reads `∃ Tmax > 0`, with the bound only for `t < Tmax`; LF per `IntervalDomain.lean:626-632`. The wording follows README `aae7b48a` plus the LF clause.
- `Chemotaxis.Paper2.IntervalDomainCorrectedProposition11.correctedProposition_1_1_local_part_allExponents` (Prop 1.1): current "local-existence part, all exponents" → corrected "local-existence part on the linear-flux `intervalDomain` (m does not enter the equation), all α, γ > 0". Why: the statement is over `intervalDomain` (`IntervalDomainCorrectedProposition11.lean:71-77`), so "all exponents" does not include the flux exponent m.
- `Chemotaxis.Paper2.IntervalDomainTheorem12SlowBranchClosure.Theorem_1_2_intervalDomain_of_logistic_guard` (Thm 1.2): current "corrected headline cited by ERRATA (printed form under the guard a = 0 ∨ b > 0, linear-flux interval)" → corrected "legacy `Theorem_1_2` under the guard a = 0 ∨ b > 0 on the linear-flux interval: the m = 1 branch is the printed global bounded statement; the 0 < m < 1 branch asserts only a bounded classical solution on some positive time interval (local existence), not (1.23) for the maximal solution". Why: `GlobalExistenceCriteria.lean:1388-1394` reads `∃ Tmax > 0 … IsPaper2BoundedBefore`; it is discharged by local existence for all parameters (`IntervalDomainTheorem12SlowBranchClosure.lean:74-80`, docstring "Its weakness is intentional"). ERRATA.md:50-51 calls it the corrected headline, so ERRATA overstates too.
- `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM` (Thm 1.3): current "corrected per ERRATA E4 (exponent guard in alternative (iv)), N = 1" → corrected "corrected per ERRATA E4 (exponent guard in alternative (iv)), general-m interval `intervalDomainM`, N = 1, χ₀ > 0 only (χ₀ ≤ 0 is covered for m ≥ 1 by the separate χ₀ ≤ 0 row)". Why: `CorrectedTheorem_1_3_OneDimensional` carries `0 < p.χ₀` (`IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence.lean:38`); the paper has χ₀ ∈ ℝ.
- `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_caseIV_all_m` (Thm 1.3): current "printed case (iv) for every m > 0, N = 1, χ₀ > 0" → corrected "legacy `Theorem_1_3` form on `intervalDomainM` under the case-(iv) equality α = 2m + γ − 2, N = 1, χ₀ > 0, for an existentially chosen constant record (paper K for m ≥ 1, K = 0 for m < 1); for m < 1 it asserts only a bounded classical solution on some positive time interval, not (1.23) for the maximal solution". Why: `IntervalDomainTheorem13MLtOneClosure.lean:107-117` (`∃ C`, `⟨0, le_rfl⟩`), and `GlobalExistenceCriteria.lean:1407-1413` reads `∃ Tmax > 0 … IsPaper2BoundedBefore`.
- `Chemotaxis.Paper2.IntervalSharpSemigroupLogisticConditions.Theorem_1_3_intervalDomainM_caseIV_with_paperConstants` (Thm 1.3): current "proof-supported guard with the paper's constants" → corrected "legacy `Theorem_1_3` form with the literal paper constant K of (1.19), for m ≥ 1, N = 1, χ₀ > 0 and α = 2m + γ − 2 (the exponent guard is automatic for m ≥ 1)". Why: the hypotheses are `hm : 1 ≤ p.m` and `hcrit`, and no guard hypothesis appears (`IntervalSharpSemigroupLogisticConditionsForCaseIV.lean:114-118`); the current label omits the m ≥ 1 restriction.
- `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_of_m_lt_one` (Thm 1.3): current "m < 1 branch of the printed statement" → corrected "m < 1 branch of the legacy `Theorem_1_3` form, for every constant record: only a bounded classical solution on some positive time interval (local existence), not (1.23) for the maximal solution". Why: `IntervalDomainTheorem13MLtOneClosure.lean:78-87` proves it from `intervalDomainM_localExistence_bounded_allExponents` alone; the printed (1.23) is a lim sup at Tmax(u₀).
- `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_1` (Lemma 2.1): current "corrected (spectral-gap and fractional-domain hypotheses explicit), interval Neumann semigroup" → corrected "degenerate first conjunct: the semigroup is the zeroth-reflection helper operator (not e^{-tA}, A = −Δ + µ) and its fractional norm is the plain `L^q` norm, so (2.1) reduces to a σ-free `L^q` bound with no t^{-σ} smoothing and no decay; (2.2) and the exponential decay are stated only in the `L²` cosine-coefficient model". Why: `IntervalDomainLemma21.lean:173-180` (`fractionalNorm := fun _ q u => intervalDomainLpNorm q u`); the helper kernel is "not the interval Neumann heat kernel" (`IntervalDomain.lean:193-196`); `IntervalDomainCorrectedSemigroupLemmas.lean:46-52`. The printed operator already includes +µI, so "corrected" mislabels an encoding artefact as a paper error.
- `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_2` (Lemma 2.2): current "corrected embedding statement" → corrected "degenerate: embedding and fractional norms of the concrete data are both the plain `L^q` norm, so the statement is `‖u‖_q ≤ C‖u‖_q` (trivially true); not the printed Sobolev/Hölder embedding". Why: `IntervalDomainLemma21.lean:177,180`; `IntervalDomainCorrectedSemigroupLemmas.lean:114-125`; proved with C = 1 (`IntervalDomainLemma21.lean:296-307`).
- `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_3` (Lemma 2.3): current "corrected" → corrected "weaker than printed: an `L^q` bound for the derivative of the half-line reflected (zeroth-reflection helper) heat operator with factor `heatGradientL1LinftyFactor t` = 1/(2√π t), no exponential decay; printed (2.4) has (1 + t^{-1/2}) e^{-(λ₁+µ)t} for e^{-tA}∇·". Why: `IntervalDomainCorrectedSemigroupLemmas.lean:134-141`; `HeatKernelGradientEstimates.lean:847-849`; `IntervalDomainLemma21.lean:131-137`.
- `Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_3_interval_full_q` (Lemma 2.3): current "full-q physical form" → corrected "full-q form with the shift carried by the operator: the e^{-ωt} factor on both sides cancels, so this is ‖∂ₓS(t)f‖_q ≤ C(1 + t^{-1/2})‖f‖_q; the printed spectral-gap gain e^{-λ₁t} is not asserted". Why: `IntervalFullKernelFullQGradient.lean:162-170`; the operator is `intervalShiftedFullDivergenceOperator omega` (`:114`), and λ₁ does not appear.
- `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_4` (Lemma 2.4): current "corrected" → corrected "degenerate: the fractional norm of the concrete data is the plain `L^q` norm, so σ does not enter; this is an `L^q` bound for the derivative of the half-line reflected heat operator, not the printed `A^σ` estimate". Why: known; confirmed at `IntervalDomainLemma21.lean:177` and `IntervalDomainCorrectedSemigroupLemmas.lean:153-158`. The wording is README `aae7b48a`.
- `Chemotaxis.Paper2.IntervalFullKernelFullQGradient.Lemma_2_4_interval_full_q_sigma_zero` (Lemma 2.4; minor): current "full-q, σ = 0 base" → corrected "full-q, σ = 0 base with rate e^{-(ω/2)t} from the operator's own shift (λ₁ does not enter); a direct weakening of the Lemma 2.3 full-q row". Why: `IntervalFullKernelFullQGradient.lean:209-216`, proved from `Lemma_2_3_interval_full_q`.
- `Chemotaxis.Paper2.IntervalDomainLemma26ContinuousLp.Lemma_2_6_intervalDomain_from_continuous_lp_bounds` (Lemma 2.6): current "faithful (reachable) form, conditional on continuity of the Lᵖ mass map on [0, T] (interface finding, not a paper erratum)" → corrected "vacuous: the carried hypothesis (closed-[0, T] continuity of every Lᵖ mass map, for every u satisfying the abstract bootstrap and energy hypotheses) is false, e.g. u(t,x) = 1 for t ≥ T/2 and 0 before; even if granted, the conclusion follows from it alone by the extreme value theorem (seed and energy inequality unused)". Why: `IntervalDomainLemma26ContinuousLpBounds.lean:89-102`. The hypothesis quantifies over all u. The step function satisfies `AbstractLpBootstrapHypothesis` (ρ = 1, N = 1, p₀ = 2, C = 1). It also satisfies `LpBootstrapEnergyInequality` (`GlobalExistenceCriteria.lean:401-413`; `deriv` is 0, including at the jump; `gradNorm` ≡ 0; take L = B). Its L² mass jumps at T/2.
- `Chemotaxis.Paper2.IntervalDomainLemma27Counterexample.Lemma_2_7_intervalDomain_from_continuous_bound` (Lemma 2.7): current "corrected per ERRATA E6 (initial-endpoint control added)" → corrected "trivial form: carries continuity of the Lᵖ mass on the closed [0, T], including the terminal endpoint T, so the bound follows by the extreme value theorem and the differential inequality is unused (and is encoded with the C₃ term on the left, i.e. −C₃ instead of the printed +C₃)". Why: `IntervalDomainLemma27CounterexampleAndMass.lean:143-168` (unused `_hineq`; docstring "vestigial"); `GlobalExistenceCriteria.lean:1126-1136` against CRS-I (2.x) in Lemma 2.7. ERRATA E6 asks only for initial-endpoint control.
- `Chemotaxis.Paper2.IntervalDomainCorollary21.intervalDomain_Corollary_2_1_terminalWindow` (Cor 2.1): current "unconditional on the unit interval, terminal-window form" → corrected "terminal-window form on the linear-flux interval (m = 1 flux); the cross-term hypothesis bounds the absolute term ∫u^{p−1}|uₓ||vₓ|/(1+v)^β (no χ₀, no sign), stronger than the printed (2.30) with u^{p+m−2}". Why: `IntervalDomainCorollary21.lean:32-40`; `IntervalDomain.lean:649-654`.
- `Chemotaxis.Paper2.intervalDomain_Proposition_2_1` (Prop 2.1): current "faithful on the interval" → corrected "faithful on the linear-flux interval `intervalDomain` (m = 1 system), for 1 ≤ p < ∞ (the p = ∞ case of (2.33) is not stated)". Why: `GlobalExistenceCriteria.lean:1020-1028` (`∀ pExp, 1 ≤ pExp`, real exponent); LF.
- `Chemotaxis.Paper2.intervalDomain_Proposition_2_2` (Prop 2.2): current "faithful on the interval" → corrected "on the linear-flux interval (m = 1 system), with an existential constant M* > 0 chosen after the solution (it may depend on T, u, v), not the explicit M*(N, p, µ, ν) of (1.18)". Why: `GlobalExistenceCriteria.lean:1038-1042` (`∀ T u v, … ∀ pExp > 1, ∃ Mstar > 0`).
- `Chemotaxis.Paper2.intervalDomain_Proposition_2_3` (Prop 2.3): current "faithful on the interval" → corrected "faithful on the linear-flux interval `intervalDomain` (m = 1 system)". Why: LF (`IntervalDomainProposition23.lean:886`).
- `Chemotaxis.Paper2.intervalDomain_Proposition_2_4` (Prop 2.4): current "faithful on the interval" → corrected "faithful on the linear-flux interval `intervalDomain` (m = 1 system)". Why: LF (`IntervalDomainMass.lean:889`).
- `Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.Proposition_2_5_intervalDomainM_of_restarted_affine_general` (Prop 2.5): current "faithful, general-m interval" → corrected "part (2) only (uniform L∞ bound of u before Tmax), general-m interval; part (1), the bound (2.48) on ‖v‖∞ + ‖∇v‖∞, is not stated". Why: `GlobalExistenceCriteria.lean:1107-1115`, whose conclusion is only `IsPaper2BoundedBefore D Tmax u`.
- `Chemotaxis.Paper2.IntervalDomainTheorem13MinimalHypotheses.Proposition_2_5_intervalDomain` (Prop 2.5; minor): current "linear-flux interval" → corrected "linear-flux interval, part (2) only". Why: same definition as above.
- `Chemotaxis.Paper2.Lemma31Closure.Lemma_3_1_intervalDomain` (Lemma 3.1): current "faithful on the interval, both branches" → corrected "faithful on the linear-flux interval `intervalDomain` (m = 1 system), both branches". Why: LF (`IntervalLemma31Closure.lean:952`).
- `Chemotaxis.Paper2.IntervalDomainLemma41Interpolation.Lemma_4_1_intervalDomain` (Lemma 4.1): current "faithful on the interval" → corrected "faithful on the linear-flux interval `intervalDomain` (m = 1 system)". Why: LF (`IntervalDomainLemma41InterpolationEstimates.lean:43`).
- `Chemotaxis.Paper2.Lemma_2_6_intervalDomain_concrete_terminal` (Lemma 2.6; minor): current "concrete classical solutions, terminal windows, conditional on bootstrap and energy hypotheses" → corrected "classical solutions of the linear-flux interval system, terminal windows [s, T) only, conditional on bootstrap and energy hypotheses". Why: hypothesis `IsPaper2ClassicalSolution intervalDomain` (`IntervalDomainLem26ConcreteTerminal.lean:62-68`).
- `Chemotaxis.Paper2.IntervalDomainTheorem13MLtOneClosure.Theorem_1_3_intervalDomainM_caseIVGuardCounter` (errata E4): current "the admitted tuple m = 1/4 violating the guard; printed conclusion still holds" → corrected "an admitted tuple (N = 1, m = 1/4, α = 1/2, γ = 2, β = 1/2, constant record K = 0) violating the guard; the legacy `Theorem_1_3` form holds there, whose m < 1 content is only a bounded solution on some positive time interval, not (1.23)". Why: `IntervalSharpSemigroupLogisticConditionsForCaseIV.lean:40-64`. This differs from the ERRATA.md:56 tuple (γ = 7/2, α = 2, β = 1). The proof is the `m_lt_one` local branch (`IntervalDomainTheorem13MLtOneClosure.lean:94-101`).
- `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.CorrectedTheorem_1_3_OneDimensional` (errata E4): current "corrected statement (definition)" → corrected "corrected statement (definition), χ₀ > 0 only, on `intervalDomainM`". Why: `IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence.lean:37-39`.
- `Chemotaxis.HigherDim.Existence.maximal_branch_finite_of_bounded_lifespan` (slow chemotaxis, smooth domain): current "every maximal branch finite and vanishing (outside the baseline import closure)" → corrected "every maximal branch finite and vanishing, conditional on a lifespan cap and a uniform upper bound for every classical solution with the datum (outside the baseline import closure)". Why: hypothesis `hlife` (`HigherDim/Existence/FiniteTimeVanishing.lean:35-39`).
- `Chemotaxis.HigherDim.Existence.finite_mild_escape_limit` (slow chemotaxis, smooth domain; minor): current "continuation alternative (outside the baseline import closure)" → corrected "continuation criterion for the positive mild class: max + 1/min → ∞ at a finite maximal mild time, for any Neumann heat family H (outside the baseline import closure)". Why: the statement concerns `IsMildSolution H P T f U` and `escapeSize` (`HigherDim/Existence/MaximalSolutionContinuation.lean:159-166`), not the classical `EndpointAlternative`.

Checked: 54 roots, 29 relabelled. Of these, 5 are marked minor; 7 differ only by the LF clause (Props 2.1–2.4, Lemmas 3.1 and 4.1, Lemma 2.6 terminal), with further defects added for Props 2.1 and 2.2.

Labels confirmed correct: Prop 1.1 corrected; Thm 1.1 χ₀ < 0 and χ₀ = 0 rows ("of the same", so they inherit the row-1 correction); Thm 1.2 corrected (both rows); Thm 1.3 χ₀ ≤ 0, m ≥ 1; Lemma 2.1 sharp and full-q σ = 0; Lemma 2.2 sharp; Lemma 2.5 (both); errata E3 (3), interface, E5 (2), E6 refutation; slow interval (3); `no_solution_past`, `finite_time_vanishing`, `HigherDim.Existence.exists_datum_finite_time_vanishing`, `exists_maximal_solution`.

Could not verify: none. All 54 declarations were located. No Lean was run; every example in `p2_checks.lean` is unchecked.

Side findings, outside the label column:
- ERRATA.md:50-51 calls `Theorem_1_2_intervalDomain_of_logistic_guard` the corrected headline, although its slow branch is only local existence on the linear-flux model.
- ERRATA.md:56-57 cites a different tuple from the Lean witness, and says the printed one-dimensional conclusion is closed for m < 1. That closure holds only in the legacy local-existence sense.

### Paper 3 slice (51 rows)

- `Chemotaxis.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic` (Paper 3 Prop. 1.2): current "recalled Part I Thm 1.1; same root as Paper 2 Theorem 1.1 …" → corrected "recalled Part I Thm 1.1 on the linear-flux `intervalDomain` (flux `u`, the exponent m enters only through the guard 1 ≤ m), a, b > 0 and α, γ ≥ 1 only; the sup bound is stated on (0, Tmax) for some Tmax > 0 (printed: Tmax = ∞, all t > 0); the a = b = 0 conjunct is vacuous" — `IntervalNonpositiveChiGlobalExistence.lean:50`, `Theorem_1_1` at `GlobalExistenceCriteria.lean:1367`.
- `Chemotaxis.Paper3.intervalDomainM_Theorem_2_3_EventualGlobalStability` (Thm 2.3): current "corrected per ERRATA E8: eventual form, general-m interval" → corrected "corrected per ERRATA E8: eventual form with orbit-dependent C, rate and t₀ (printed C, λ uniform over orbits), general-m interval" — `EventuallyGloballyExponentiallyStable*` quantify `∃ C rate t₀` after the orbit, `EventualGlobalStability.lean:28-70`.
- `Chemotaxis.Paper3.intervalDomain_Theorem_2_3_EventualGlobalStability` (Thm 2.3): current "eventual form, m = 1 interval" → corrected "eventual form with orbit-dependent C, rate, t₀, m = 1 linear-flux `intervalDomain`" — same predicate.
- `Chemotaxis.Paper3.intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula` (Thm 2.4): current "corrected per ERRATA E8: eventual form, all four branches, general-m interval" → corrected "corrected per ERRATA E8: eventual form with orbit-dependent C, rate, t₀, all four branches, general-m interval" — same predicate.
- `Chemotaxis.Paper3.intervalDomain_Theorem_2_4_EventualGlobalStabilityFormula` (Thm 2.4): current "eventual form, m = 1 interval" → corrected "eventual form with orbit-dependent C, rate, t₀, m = 1 linear-flux `intervalDomain`".
- `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_EventualGlobalStabilityFormula` (Thm 2.5): current "corrected per ERRATA E8: eventual form, full formula, 1 ≤ m < 2" → corrected "beyond the printed m = 1: eventual form (E8, orbit-dependent C, rate, t₀) for 1 ≤ m < 2 under the general-m condition `MinimalGlobalStabilityFormulaConditionFullM` (each disjunct: min of the linear-stability bound and a general-m entropy or signal-energy bound, at the canonical eventual-box constants); not the printed χ**,1, χ**,2" — `IntervalDomainMMinimalEntropyGlobal.lean:282`, `IntervalDomainMMinimalSignalEnergyGlobal.lean:33`.
- `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_critical_EventualGlobalStabilityFormula` (Thm 2.5): current "eventual form, m = 2 under explicit admissibility" → corrected "beyond paper: eventual form (orbit-dependent constants), m = 2, general-m condition `…FullM` plus `CriticalMinimalLpAdmissibility`".
- `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_supercritical_smallSensitivity` (Thm 2.5): current "eventual form, every m > 1 under explicit small sensitivity …" → corrected "beyond paper: eventual form, every m > 1, conditional on a basin radius δ (`IntervalDomainMMinimalSupBasinRadius`, a hypothesis about all solutions starting δ-close to u*) and χ₀ below the δ-dependent threshold; the radius is discharged existentially only in `intervalDomainM_supercritical_smallSensitivity_exists_threshold`" — `IntervalDomainMSupercriticalSmallSensitivity.lean:29,189,244`.
- `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_minimal1_EventualGlobalStabilityFormula` (Thm 2.5): current "first formula disjunct, 1 ≤ m < 2" → corrected "first disjunct of the general-m condition (`MinimalGlobalStabilityFormulaConditionM`), 1 ≤ m < 2; not the printed χ**,1".
- `Chemotaxis.Paper3.intervalDomainM_Theorem_2_5_minimal2_EventualGlobalStabilityFormula` (Thm 2.5): current "second formula disjunct, 1 ≤ m < 2, γ = 1" → corrected "second disjunct of the general-m condition (`MinimalGlobalStabilityFormulaCondition2M`), 1 ≤ m < 2, γ = 1; not the printed χ**,2".
- `Chemotaxis.Paper3.intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula` (Thm 2.5): current "eventual form, m = 1 interval" → corrected "eventual form with orbit-dependent C, rate, t₀, m = 1 `intervalDomain`; printed threshold shape with λ* replaced by 1 (< π², so a smaller threshold) and u₀(u*), v₀(u*) replaced by the canonical eventual-box constants (`Classical.choose`)" — `Theorem_2_5_EventualGlobalStabilityFormula` at `EventualGlobalStability.lean:100`, `chiMinimal1Formula p 1 …` at `PersistenceAndStabilityCriteria.lean:2032`.
- `Chemotaxis.Paper3.Lemma_3_1.holds` (Lemma 3.1): current "holds for every domain record (regularity is part of the solution predicate)" → corrected "tautological: the conclusion `∀ T > 0, D.classicalRegularity T u v` is a field of the solution predicate; the printed uniform Hölder and C^{k,ℓ} bounds on [1, ∞) × Ω are not stated" — `PersistenceAndStabilityCriteria.lean:590,3079`.
- `Chemotaxis.Paper3.intervalDomain_paper3_Lemma_3_2_of_concreteCompactnessData` (Lemma 3.2): current "conditional on the concrete compactness data package" → corrected "assumed, not proved: the package field `compact : TimeTranslateCompactnessRaw` is the lemma's conclusion; linear-flux `intervalDomain`" — `IntervalDomainPersistenceCriteria.lean:167-185`, `PersistenceAndStabilityCriteria.lean:2236`.
- `Chemotaxis.Paper3.intervalDomain_Lemma_3_3_for_concreteStabilityNorms_of_initialContinuityRaw` (Lemma 3.3): current "conditional on the initial-continuity input" → corrected "assumed, not proved: the hypothesis `IntervalDomainInitialContinuityRaw` unfolds to the conclusion (proof is `simpa` with the definitions)" — `IntervalDomainStabilityChain.lean:143-156`.
- `Chemotaxis.Paper3.intervalDomain_Lemma_3_4_of_upperEnvelope_eq_supNorm` (Lemma 3.4): current "for every compactness package whose envelope is the sup norm" → corrected "for every compactness package whose envelope is the sup norm; linear-flux `intervalDomain`, stated only for positive global bounded solutions (printed: every solution on (0, Tmax))" — `Lemma_3_4` at `PersistenceAndStabilityCriteria.lean:2475`.
- `Chemotaxis.Paper3.intervalDomain_paper3_Lemma_3_5_of_concreteCompactnessData` (Lemma 3.5): current "conditional on the concrete compactness data package" → corrected "assumed, not proved: the package field `minimalUpper` is the lemma's conclusion" — `IntervalDomainPersistenceCriteria.lean:176-182` vs `Lemma_3_5` at `PersistenceAndStabilityCriteria.lean:2481`.
- `Chemotaxis.Paper3.Corollary_5_1_nonminimal_exponential_formula_unitInterval_of_raw` (Cor. 5.1): current "conditional on raw formula and spectral inputs" → corrected "part (2) only, assumed: the hypothesis `ConvergenceToExponentialNonminimalRaw` is part (2)'s conclusion for every orbit; parts (1) and (3) not stated" — `PersistenceAndStabilityCriteria.lean:2142,2525`.
- `Chemotaxis.Paper3.intervalDomain_paper3_Lemma_7_1_of_concreteCompactnessData` (Lemma 7.1): current "conditional on the concrete compactness data package" → corrected "assumed, not proved: the package field `resolvent` is the lemma's conclusion, about the abstract field `K.neumannResolventGradientBound`, not the concrete Neumann resolvent" — `IntervalDomainPersistenceCriteria.lean:183`, `Lemma_7_1` at `PersistenceAndStabilityCriteria.lean:2553`.
- `Chemotaxis.Paper3.intervalDomain_Lemma_A_1_of_spectralSemigroupOrbitBound` (Lemma A.1): current "conditional on an orbit-comparison input" → corrected "near-identity: the hypothesis is the conclusion with `C·exp(−rate·t)` replaced by `C·‖P₀ᶜ e^{tΔ}‖`; a specialization to the chemotaxis system, not the printed abstract sectorial theorem (Henry 5.1.1); all-time C¹ bound from `N.xpSigmaDistance`-small data for an arbitrary norm package `N`" — `IntervalDomainSectorial.lean:67,198`.
- `Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.intervalDomain_CorrectedLemma_A_2`, `…_A_3`, `…_A_4` (Lemmas A.2–A.4): label "same content as Part I Lemma 2.1/2.2/2.3" is literally true (`CorrectedLemma_A_k := CorrectedLemma_2_(k−1)`, proof is the Part I root); any correction to the Part I Lemma 2.1–2.3 labels applies verbatim — `IntervalDomainCorrectedSemigroupLemmas.lean:176-187`.
- `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_4` (Lemma A.5): current "no separate Paper 3 statement; same content as Part I Lemma 2.4 (row above)" → corrected "no separate Paper 3 statement; the same degenerate L^q bound as the Part I Lemma 2.4 row (the fractional norm of the concrete data is the plain L^q norm, so σ does not enter), not the printed fractional estimate" (README already fixed in `aae7b48a`).
- `Chemotaxis.Paper3.Lemma_A_7_of_raw_threshold_comparisons` (Lemma A.7): current "conditional on the raw threshold comparisons" → corrected "identity (proof `:= hraw`): the hypothesis is the conclusion, for an abstract constants package; the concrete comparisons are `chiStrong{1,2,3,4}Formula_le_paperCriticalSensitivity` (not roots)" — `PersistenceAndStabilityCriteria.lean:2935-2941`.
- `Chemotaxis.Paper3.Lemma_A_8_of_raw_threshold_comparisons` (Lemma A.8): current "conditional on the raw threshold comparisons" → corrected "identity (proof `:= hraw`): the hypothesis is the conclusion, for an abstract constants package" — `PersistenceAndStabilityCriteria.lean:2947-2953`.
- `Chemotaxis.Paper3.not_intervalDomain_Theorem_2_5_of_stabilityCondition` (E8): current "refutation, general form" → corrected "interface refutation: the Lean all-time predicate fails because the solution predicate leaves the stored slice v(0) unconstrained (orbit u ≡ u* with v(0) re-anchored to v* + A + 2), not the printed rough-data mechanism u₀,N = u* + N^{-1/2} cos(Nπx)" — `IntervalDomainSectorialCorrectedObstruction.lean:356-422` and its module docstring.
- `Chemotaxis.Paper3.not_intervalDomain_Theorem_2_5_original_allTime` (E8): current "refutation of the all-time C¹ form, concrete instance" → corrected "concrete instance of the interface refutation above (re-anchored v(0)), not of the printed rough-data obstruction" — `IntervalDomainSectorialCorrectedObstruction.lean:424`.
- `Chemotaxis.M3Counterexample.minimal_equilibrium_global_stability_false_m3` (Thm 2.5 counterexample): current "counterexample: global stability fails for an m = 3 tuple below the linear threshold" → corrected "counterexample for the fully parabolic system (V_t = V_xx − V + U), not Part II's parabolic–elliptic (1.1), for functions on ℝ with Neumann conditions at 0, 1 (not `intervalDomainM`); the parabolic–elliptic form is `minimal_equilibrium_global_stability_false_m3_elliptic` (being added in the working tree, not yet a root)" — `MinimalSteadyWACounterexample.lean:157-185,280`.
- `Chemotaxis.Paper3.intervalDomainM_negativePower_oscillation_le` (general-m): current "oscillation identity" → corrected "oscillation bound: |u^{1−m}(x) − u^{1−m}(z)| ≤ R(weighted dissipation) on a classical slice" — `IntervalDomainMNegativePowerBox.lean:152`.

Checked: 51 roots (Paper 3: 37, CRS-II errata: 7, general-m: 7), 26 relabelled (A.2–A.4 not counted: their labels are literally true and inherit the Part I verdict). Not audited here: Paper 3 Proposition 1.1 (`correctedProposition_1_1_intervalDomainM`) is the Paper 2 root and is audited in the Paper 2 slice.

## Side findings outside `ROOTS.md`

- `ERRATA.md:50-51` calls `Theorem_1_2_intervalDomain_of_logistic_guard` the corrected CRS-I Theorem 1.2 headline, although
  its 0 < m < 1 branch asserts only local existence of a bounded solution on the linear-flux interval.
- `ERRATA.md:56` cites the m = 1/4 tuple γ = 7/2, α = 2, β = 1; the Lean witness `caseIVGuardCounterParams` uses γ = 2,
  α = 1/2, β = 1/2. `ERRATA.md:56-57` says the m < 1 analysis closes the printed conclusion; it does so only in the
  local-existence sense above.
- `ERRATA.tex` (E8, around line 515) cites `not_intervalDomain_Theorem_2_5_original_allTime` as the interval obstruction. That proof
  re-anchors the stored slice v(0) of a constant orbit, an interface artefact of the solution predicate, not the printed
  rough-data mechanism that the same section describes.
- README "Part 3" names `minimal_equilibrium_global_stability_false_m3_elliptic` as the paper-relevant m = 3 headline (working-tree
  change by another worker); `ROOTS.md` still lists only the fully parabolic `minimal_equilibrium_global_stability_false_m3`.
- Duplicate transport lemmas between the two interval encodings (see the finding above): two pairs for classical solutions
  (`Paper2.IntervalDomainM.*` versus `Paper3.*`) and two copies of the M → legacy positive-bounded-orbit transport.
