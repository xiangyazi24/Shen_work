# Shen trilogy naming

## Final traveling-wave names

Apply the first 1,541 rows of [applied.tsv](applied.tsv), then the eleven library rows
in [renames.tsv](renames.tsv) at `bdd640de`, then the 328 appended declaration rows
common to both files. A renamed structure carries its fields and generated names.
For example, the names under `Paper531StabilityBudget` now use `WaveStabilityBudget`.
Private declarations retain their module qualification.

The internal `paper5` label is gone. Drop it for the weighted population, generator,
heat operators and wave bounds. Use `meanA` for the mean-value coefficient, `fluxB1`
through `fluxB4` for the coefficients of (5.18), `fluxB1Cap` for the bound in (5.20),
`weight` for the quadratic and its roots in (5.31), and `energy` for the positive
term in (5.33). The `corrected` qualifier distinguishes repaired signs and thresholds.

Job 21566 extracted all 128 affected modules, using the project elaboration options
and converting temporary offsets back to source bytes. The edits cover 328 bindings,
3,887 references, two namespace delimiters and 15 comments. One macro argument had
a separate type ascription in `Theorem12ConcreteBudget` at line 242. Its `norm_num`
reference resolved to the same constant as the ascription. The latter required a
separate edit. Future checks should inspect both spans. The other unbound spelling
was a comment referring to a removed lemma. The 328 destination names were distinct,
absent from the existing inventory and unknown on import of pinned Mathlib.

The two-directory scan fell from 2,807 matches in 397 files to 2,267 in 308.
The final matches comprise 1,856 version, 265 role, 143 agent, two host and one status
matches. No date, question or commit remains. The table groups exact matched spellings,
including local hypotheses and dotted uses, by their mathematical meanings.

| Reason for retaining the spelling | Spellings |
|---|---|
| Corrected response or orbit of the shifting-habitat model | `CorrectedIDEData`, `CorrectedModel`, `CorrectedTwoSpeciesOrbit`, `ShiftingHabitat.CorrectedModel`, `continuousAt_correctedResponse_pair` |
| Corrected response or orbit of the shifting-habitat model | `corrected_coexistenceU_fixed`, `corrected_coexistenceV_fixed`, `corrected_weak_competition_uniform_corridor_convergence`, `finiteLinearOrbit_le_correctedOrbit`, `heterogeneousCorrectedIntegrable` |
| Corrected response or orbit of the shifting-habitat model | `heterogeneousCorrectedStep`, `heterogeneousCorrectedStep_competitive_mono`, `heterogeneousCorrectedStep_ge_compactSupport_floor`, `heterogeneousCorrectedStep_ge_window`, `heterogeneousCorrectedStep_le_linear` |
| Corrected response or orbit of the shifting-habitat model | `heterogeneousCorrectedStep_mem_favorable_rectangle`, `heterogeneousCorrectedStep_mem_unitInterval`, `heterogeneousCorrectedStep_mem_unitInterval_of_continuous`, `heterogeneousCorrectedStep_pos_of_point_seed`, `heterogeneousCorrectedStep_zero_focal` |
| Corrected response or orbit of the shifting-habitat model | `invasionLowerMultiplier_mul_le_correctedResponse`, `le_correctedResponse_of_le_perturbedCarrying`, `linear_mul_le_correctedResponse`, `seededContinuousAt_correctedResponse_pair`, `self_le_correctedResponse_iff` |
| Correction to the printed formula, bound or parameter range | `Chemotaxis.Paper1.Theorem12Corrected`, `Chemotaxis.Paper1.Theorem13Corrected`, `Chemotaxis.Paper2.IntervalDomainCorrectedProposition11`, `Chemotaxis.Paper2.IntervalDomainCorrectedSemigroupLemmas`, `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness` |
| Correction to the printed formula, bound or parameter range | `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedContinuation`, `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds`, `Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence`, `Chemotaxis.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas`, `Chemotaxis.Paper3.IntervalDomainPersistenceGeneralMPart1Corrected` |
| Correction to the printed formula, bound or parameter range | `CorrectedLemma_2_1`, `CorrectedLemma_2_1_FractionalDifference`, `CorrectedLemma_2_1_NoSpectralGap`, `CorrectedLemma_2_1_WithSpectralGap`, `CorrectedLemma_2_2` |
| Correction to the printed formula, bound or parameter range | `CorrectedLemma_2_3`, `CorrectedLemma_2_4`, `CorrectedLemma_A_2`, `CorrectedLemma_A_3`, `CorrectedLemma_A_4` |
| Correction to the printed formula, bound or parameter range | `CorrectedProposition_1_1_intervalDomainM`, `CorrectedStrongLogisticCondition`, `CorrectedTheorem_1_2`, `CorrectedTheorem_1_3_OneDimensional`, `IntervalDomainCorrectedProposition11` |
| Correction to the printed formula, bound or parameter range | `IntervalDomainCorrectedSemigroupLemmas`, `IntervalDomainPersistenceGeneralMPart1Corrected`, `IntervalDomainSectorialCorrectedObstruction`, `IntervalDomainTheorem13CorrectedBoundedness`, `IntervalDomainTheorem13CorrectedContinuation` |
| Correction to the printed formula, bound or parameter range | `IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence`, `IntervalDomainTheorem21CorrectedPersistence`, `Theorem12Corrected`, `Theorem12CorrectedAxiomAudit`, `Theorem13Corrected` |
| Correction to the printed formula, bound or parameter range | `Theorem13CorrectedAxiomAudit`, `Theorem_1_1_intervalDomain_of_corrected_existence`, `Theorem_2_1_corrected`, `Theorem_2_1_corrected_intervalDomainM`, `Theorem_2_1_part1_corrected` |
| Correction to the printed formula, bound or parameter range | `Theorem_2_1_part1_corrected_intervalDomainM`, `barrierSpeed_lt_of_correctedCStarStar_lt`, `boundedBefore_critical_case_iv_corrected`, `boundedBefore_nonminimal_of_corrected_initial_approach`, `boundedBefore_of_correctedStrongLogistic_positive_chi` |
| Correction to the printed formula, bound or parameter range | `boundedGlobal_critical_case_iv_corrected`, `boundedGlobal_of_correctedStrongLogistic_positive_chi`, `chemFluxDifference_expansion_corrected`, `coefficientBounds_of_barrier_speed_corrected_wave`, `coefficientBounds_of_corrected_wave` |
| Correction to the printed formula, bound or parameter range | `coefficientBounds_of_monotone_corrected_wave`, `every_maximalContinuation_global_bounded_of_correctedStrongLogistic`, `fluxB2_abs_le_of_corrected_wave_one_lt_m_lt_two`, `globalSolution_of_correctedStrongLogistic_positive_chi`, `ho_corrected_continuous` |
| Correction to the printed formula, bound or parameter range | `ho_corrected_deriv`, `ho_corrected_shift`, `ho_corrected_zero`, `intervalDomain_CorrectedLemma_2_1`, `intervalDomain_CorrectedLemma_2_2` |
| Correction to the printed formula, bound or parameter range | `intervalDomain_CorrectedLemma_2_3`, `intervalDomain_CorrectedLemma_2_4`, `intervalDomain_CorrectedLemma_A_2`, `intervalDomain_CorrectedLemma_A_3`, `intervalDomain_CorrectedLemma_A_4` |
| Correction to the printed formula, bound or parameter range | `nonminimal_supNorm_bound_of_corrected_initial_approach`, `reachableArbitrarilyLong_of_correctedStrongLogistic_positive_chi`, `remark5SpeedCondition_of_correctedCStarStar_lt`, `weightCorrectedAFromBounds`, `weightCorrectedBFromBounds` |
| Correction to the printed formula, bound or parameter range | `weight_corrected_decay_factor_tendsto_zero`, `weightedPerturbationEquation_corrected`, `weightedPerturbationEquation_corrected_of_classical` |
| Derivative in time or along a parameter direction | `Dot` |
| Difference between the two sides of a differential, flux or equilibrium equation | `ab_residual_box_open`, `ab_residual_cutoff_zero`, `ab_residual_lap_mul`, `ao_residual_integrable`, `ao_residual_map_integral` |
| Difference between the two sides of a differential, flux or equilibrium equation | `blownPolynomialFluxResidual`, `blownResidual`, `blownResidual_base`, `blownResidual_contDiffAt`, `blownResidual_contDiffAt.differentiableAt` |
| Difference between the two sides of a differential, flux or equilibrium equation | `blownResidual_partial_fderiv`, `blownResidual_partial_isInvertible`, `blownResidual_zero_imp_polynomialFlux_zero`, `chartApprox_residual_first_order_support_bounds`, `chartApprox_residual_identity` |
| Difference between the two sides of a differential, flux or equilibrium equation | `chartApprox_residual_support_bounds`, `chartResidualKernel`, `convexProfileResidual_le`, `evalC_minimalSteadyPhysicalFluxResidual`, `eventually_blownPolynomialFluxResidual_branch` |
| Difference between the two sides of a differential, flux or equilibrium equation | `eventually_blownResidual_minimalSteadyImplicitBranch`, `eventually_minimalSteadyPhysicalFluxResidual_zero`, `eventually_minimalSteadyPhysicalFluxResidual_zero.filter_mono`, `farLeftL2CutoffResidual`, `farLeftL2CutoffResidual_abs_le` |
| Difference between the two sides of a differential, flux or equilibrium equation | `minimalSteadyPhysicalFluxResidual`, `minimalSteadyPhysicalFluxResidual_eq_amplitude`, `neumannLinearDriftResidual`, `parametrixOperators_residual_identity`, `perturb_residual_ge_at_interior_max` |
| Difference between the two sides of a differential, flux or equilibrium equation | `residual_driftExpDiff_shift_nonpos_of_interior`, `residual_eq`, `residual_eq_dt_dx_dxx`, `residual_eval_fderiv_le`, `residual_le` |
| Difference between the two sides of a differential, flux or equilibrium equation | `residual_mul_fderiv_le`, `residual_perturb_shift_upper_bound_of_interior`, `residual_sub_eq_of_interior`, `residual_sub_nonpos_of_interior`, `residual_sum_fderiv_le` |
| Difference between the two sides of a differential, flux or equilibrium equation | `restarted_squareHeatBarrier_subsolution_residual_nonpos`, `squareHeatResidualCore`, `squareHeatResidualCore_nonpos_of_bounds`, `strictMonoOn_supercriticalEquilibriumResidual` |
| Earlier time interval or preceding implicit iterate and its successor | `Chemotaxis.Paper1.WholeLineWeightedRegularityChiNegFixedTimePlateauSeedNatural`, `Old`, `PaperFixedSourceOldData`, `PaperFixedSourceOldData.holderQuant`, `PaperFixedSourceOldData.localLipQuant` |
| Earlier time interval or preceding implicit iterate and its successor | `PaperIterateBase.toFixedSourceOldData`, `PaperLocalFixedStepData.antitone_of_old_pos_contDiff_one`, `PaperLocalFixedStepData.contDiff_three_of_old_pos`, `PaperLocalFixedStepData.le_old_of_lowerPinned_old`, `PaperLocalFixedStepData.lowerRaw_of_old_lowerRaw` |
| Earlier time interval or preceding implicit iterate and its successor | `PaperLocalFixedStepData.rest_of_lowerPinned_old`, `PaperLocalFixedStepData.strict_pos_of_old_pos`, `PaperLocalFixedStepData.waveDerivative_deriv_data_of_old_differentiableAt`, `WholeLineWeightedRegularityChiNegFixedTimePlateauSeedNatural`, `base.toFixedSourceOldData` |
| Earlier time interval or preceding implicit iterate and its successor | `conjugateFixedOldHistory_hasDerivAt`, `conjugateOldHessIntegrand`, `conjugateOldValueIntegrand`, `conjugateOldValueIntegrand_hasDerivAt_time`, `d.antitone_of_old_pos_contDiff_one` |
| Earlier time interval or preceding implicit iterate and its successor | `d.contDiff_three_of_old_pos`, `d.lowerRaw_of_old_lowerRaw`, `d.strict_pos_of_old_pos`, `d.waveDerivative_deriv_data_of_old_differentiableAt`, `dNew` |
| Earlier time interval or preceding implicit iterate and its successor | `dNew.antitone_of_old_pos_contDiff_one`, `dNew.contDiff_two`, `dNew.fixed.W`, `dNew.range`, `dNew.step_op` |
| Earlier time interval or preceding implicit iterate and its successor | `dOld`, `dOld.contDiff_two`, `dOld.deriv_abs_le_mul_self_of_lowerBound`, `dOld.fixed.W`, `dOld.range` |
| Earlier time interval or preceding implicit iterate and its successor | `deltaOld`, `fixedOldHistory_hasDerivAt`, `hActualOld`, `hOld`, `hOld.add` |
| Earlier time interval or preceding implicit iterate and its successor | `hOld.mono_set`, `hOldBase`, `hOldBase.congr_of_eventuallyEq`, `hOldClose`, `hOldCont` |
| Earlier time interval or preceding implicit iterate and its successor | `hOldCont.add`, `hOldCont.mono`, `hOldContS`, `hOldEq`, `hOldEvent` |
| Earlier time interval or preceding implicit iterate and its successor | `hOldEvent.symm`, `hOldInt_t`, `hOldInt_z`, `hOldLower`, `hOldOne` |
| Earlier time interval or preceding implicit iterate and its successor | `hOldPinned`, `hOldPinned.bare.antitone`, `hOldPos`, `hOldSmall`, `hOldSplit` |
| Earlier time interval or preceding implicit iterate and its successor | `hOldSuper`, `hOld_far`, `hOld_near`, `hOld_small`, `hZ.toFixedSourceOldData` |
| Earlier time interval or preceding implicit iterate and its successor | `haOld`, `hcutR_old`, `hcut_old`, `hdeltaOld`, `hsOld` |
| Earlier time interval or preceding implicit iterate and its successor | `hsourceOld`, `hzdist_old`, `le_old`, `paperFixedSourceMap_exists_fixed_local_of_inWaveTrap_oldData`, `paperFixedSourceMap_exists_fixed_local_of_oldData` |
| Earlier time interval or preceding implicit iterate and its successor | `paperFixedSourceMap_holder_kernel`, `paperFixedSourceMap_holder_kernel_of_oldData`, `paperFixedSourceOldData_of_C1UniformTrap`, `paperFixedSourceOldData_of_positiveC1Trap`, `paperFixedSource_truncation_inactive_local_of_oldData` |
| Earlier time interval or preceding implicit iterate and its successor | `paperImplicitStep_le_of_pinned_smooth_old`, `paperLocalFixedStepData_exists_of_inWaveTrap_oldData_super`, `paperLocalFixedStepData_exists_of_oldData`, `paperLocalHolderSourceBox_exists_fixed`, `rest.le_old` |
| Earlier time interval or preceding implicit iterate and its successor | `rest_of_lowerPinned_old`, `wholeLineCauchyFluxGradientOld_time_hasDerivWithinAt_positive`, `wholeLineCauchyGradientHistory_eq_old_add_recent`, `wholeLineCauchyGradientOld_hasDerivWithinAt`, `wholeLineCauchyReactionValueOld_time_hasDerivWithinAt_positive` |
| Earlier time interval or preceding implicit iterate and its successor | `wholeLineCauchyValueHistory_eq_old_add_recent`, `wholeLineCauchyValueOld_hasDerivWithinAt` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `BoundedConvexProfileTrapData.exists_fixed`, `H.coupledChemical_timeDeriv_continuousOn_fixed_x`, `LocalUniformSequentiallyCompactRange.exists_fixed_of_approx_fixed`, `LocallyUniformApproxFixed`, `PaperFixedSourceMapBoxBounds` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `PaperLocalFixedStepData`, `PaperLocalFixedStepData.antitone_of_upperBarrier_one`, `PaperLocalFixedStepData.deriv_abs_le_mul_self_of_lowerBound`, `PaperLocalFixedStepData.deriv_abs_le_mul_self_of_lowerPinned`, `PaperLocalFixedStepData.ge_positivePlateau` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `PaperLocalFixedStepData.monotoneTrap_of_rest`, `PaperLocalFixedStepData.paperStepWeightedDerivCoeff`, `PaperLocalFixedStepData.toRotheStepFacts`, `PaperLocalFixedStepData.weightedDerivCoeff`, `PaperLocalFixedStepRestData` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `PaperStepFixedSourceCore`, `PaperStepFixedSourceCore.W`, `PaperStepFixedSourceExistsForSuperTrap`, `PaperStepOutputRouteAFixedRestData`, `PaperTruncatedFixedSourceBoxData` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `ResolverTimeFromJointUTData.coupledChemical_timeDeriv_continuousOn_fixed_x`, `abs_rpow_sub_fixed_le`, `affine_fixed_closes`, `bddAbove_sqrt_mul_image_Ioc_of_fixed_step_bound`, `capWeightedCoMovingFluxRawDQBUCHistory_apply_fixedWave_of_lt` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave_fixedProfile`, `capWeightedCoMovingReactionRawDQBUCHistory_apply_fixedWave_of_lt`, `capWeightedRawDQ_norm_le_restart_fixedPoint_wave_of_logDerivative_fixedProfile`, `coexistenceU_fixed`, `coexistenceV_fixed` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `d.fixed.R`, `data.exists_fixed`, `evenReal_iff_fixed`, `eventually_coMovingPath_close_at_fixed_of_weightedL2_of_spatialModulus`, `eventually_leftHalfLine_ge_of_fixed_boundary_kpp` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `exists_fixed`, `fixed.R`, `fullSemigroup_fixedSource_jointContinuousOn`, `fullSemigroup_fixedSource_jointContinuousOnM`, `hA_le_fixed` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `hcompact.exists_fixed_of_approx_fixed`, `hseed_fixed`, `huLowerFixed`, `huLowerFixed.ge`, `huUpperFixed` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `huUpperFixed.le`, `hvLowerFixed`, `hvLowerFixed.ge`, `hvUpperFixed`, `hvUpperFixed.le` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `intervalConjugateDuhamel_fixedHistory_hasDerivAt_time`, `intervalConjugateDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint`, `intervalFullDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint`, `intervalFullDuhamel_fixedHistory_secondDeriv_intervalIntegrable`, `intervalNeumannFullKernel_abs_le_fixed` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `interval_constant_integral_fixed`, `je_reflect_scale_fixed`, `mildSolution_timeDeriv_continuousOn_fixed_x`, `paperFixedSourceMap`, `paperFixedSourceMap_bound_of_localSourceBox` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `paperFixedSourceMap_continuousOn_of_localBox`, `paperFixedSourceMap_continuous_of_localSourceBox`, `paperFixedSourceMap_tendsto_of_source_locallyUniform_localSourceBox`, `paperFixedSource_truncated_ge_zero_local_of_inWaveTrap`, `paperFixedSource_truncated_ge_zero_local_of_trap` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `paperFixedSource_truncated_le_upperBarrier_local_of_inWaveTrap`, `paperFixedSource_truncated_le_upperBarrier_local_of_trap`, `paperFixedSource_truncation_inactive_direct_of_trap`, `paperFixedSource_truncation_inactive_local_of_inWaveTrap_super`, `paperImplicitStepOp_truncated_of_green_fixed_source` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `paperLocalFixedStepData_exists_of_trap`, `paperNegativePinned_fixed_stationary_of_selfStep`, `paperPositiveLocalFixedStepData_exists`, `paperPositive_fixed_stationary_of_selfStep`, `paperStepAnalyticCore_of_fixed_source` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `paperStepFixedSourceBCF`, `paperStepFixedSourceBCF_apply`, `paperStepFixedSourceBCF_contracting`, `paperStepFixedSourceBCF_pointwise_dist_le`, `paperStepFixedSourceBCF_pointwise_dist_le_crossFactor` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `paperStepFixedSourceCore_of_contracting`, `paperStepFixedSourceCore_of_crossImplicitStep`, `paperStepFixedSourceRawMap`, `paperStepFixedSource_crossContractionFactor_lt_one_of_large_lambda`, `picardLimit_fixed` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `rawDQCrudeRadius_le_fixedStep_form`, `rawDQOneStep_bound_fixed_profile_of_norm_eq`, `rotheLimit_auxMap_fixed_at_diagonal`, `rotheLimit_crossImplicitMap_fixed`, `target_norm_bound_of_restart_henry_on_fixed_window` |
| Fixed point, invariant value, or a prescribed profile, time, step or bound | `truncWindowFixedG`, `uniformly_tendsto_coexistence_of_fixed_depth_comparison`, `volterra_const_invSqrt_profile_bound_of_fixed_step_bound`, `volterra_one_add_invSqrt_profile_bound_of_fixed_step_bound`, `wholeLineCauchyBUCMildFixedReference_zero_eq_data` |
| Gluing functions, derivatives or solutions on overlapping domains | `Chemotaxis.Paper2.GlueExtension`, `Chemotaxis.Paper2.IntervalDomainGlueExtension`, `Chemotaxis.Paper2.IntervalDomainPiecewiseGlue`, `Chemotaxis.Paper2.PiecewiseGlue`, `GlueExtension.OverlapUniqueForPID` |
| Gluing functions, derivatives or solutions on overlapping domains | `GlueExtension.TimeShiftInitialTraceWorks`, `GlueExtension.overlapUniqueForPID_of_l2EnergyMethod`, `GlueExtension.restartAndGlueWorks_of_hypotheses`, `GlueExtension.timeShiftInitialTraceWorks`, `GlueLargeCase.restartAndGlue_large_T` |
| Gluing functions, derivatives or solutions on overlapping domains | `IntervalDomainGlueExtension`, `IntervalDomainPiecewiseGlue`, `PiecewiseGlue.PiecewiseClassicalWorks`, `RestartAndGlueWorks`, `RestartExtension.RestartAndGlueWorks` |
| Gluing functions, derivatives or solutions on overlapping domains | `continuousOn_prod_glue`, `hGlue`, `je_reflect_glue_cont`, `je_reflect_glue_deriv`, `restartAndGlueWorks_of_hypotheses` |
| Gluing functions, derivatives or solutions on overlapping domains | `restartAndGlueWorks_ppid`, `restartAndGlue_small_TZero`, `restartAndGlue_small_TZero_ppid` |
| Indexed signal, derivative or corresponding hypothesis | `_hV2`, `hNeuV0`, `hNeuV0.mul`, `hNeuV0.pow`, `hNeuV1` |
| Indexed signal, derivative or corresponding hypothesis | `hNeuV1.mul`, `hNeuV1.pow`, `hV0`, `hV0_pos`, `hV0a` |
| Indexed signal, derivative or corresponding hypothesis | `hV0b`, `hV0b.trans`, `hV0nn`, `hV1`, `hV1.continuousOn` |
| Indexed signal, derivative or corresponding hypothesis | `hV1.continuousOn.mono`, `hV1b`, `hV1b.trans`, `hV1nn`, `hV1norm` |
| Indexed signal, derivative or corresponding hypothesis | `hV2`, `hV2.const_mul`, `hV2.continuous`, `hV2.continuous.sub`, `hV2.continuousOn` |
| Indexed signal, derivative or corresponding hypothesis | `hV2.continuousOn.rpow_const`, `hV2.continuous_deriv`, `hV2.differentiable`, `hV2.differentiable_iteratedDeriv`, `hV2.mono` |
| Indexed signal, derivative or corresponding hypothesis | `hV2.mul`, `hV2.of_le`, `hV2_eq`, `hV2_zero`, `hV2b` |
| Indexed signal, derivative or corresponding hypothesis | `hV2b.trans`, `hV2bound`, `hV2c`, `hV2c.continuousOn`, `hV2deriv` |
| Indexed signal, derivative or corresponding hypothesis | `hV2int`, `hV2int.continuousOn_mul`, `hV2norm`, `hd.V2_bound`, `hdV1` |
| Indexed signal, derivative or corresponding hypothesis | `hdV1.continuousOn.add`, `hdV1.continuousOn.sub`, `hs.V2_bound` |
| Local hypothesis involving m or M and z | `hMz`, `hmz` |
| Reflection applies only to the source variable | `source only` |
| Resolver, radius, range or bound indexed by R | `Chemotaxis.PDE.Interval.IntervalNeumannEllipticResolverR`, `Chemotaxis.PDE.intervalNeumannResolverR`, `HuxR`, `IntervalNeumannEllipticResolverR`, `_bddR` |
| Resolver, radius, range or bound indexed by R | `capWeight_mono_R`, `intervalNeumannResolverR`, `neNegR`, `seqR`, `wholeLineCauchyGlobalCoMovingR` |
| Scale of the half-line tail estimate | `tailScale` |

## Application on the pruned tree at `20bff20c`

The [applied map](applied.tsv) supersedes the proposal below. Old keys use the same percent escapes as the plan. The input was `ae8c4f38`. The change moves 318 modules, renames 59 namespace families and changes 1,139 declaration names, including names inherited from a parent. The README maps all 34 changed named roots to their charter items. No Liang source changed.

Of 1,735 plan rows, 1,516 became renames and 11 became wrapper removals. The [208 skipped rows](skipped.tsv) comprise 61 already applied (53 duplicate namespaces, seven long lines, one decidable instance linter fix), 73 generated names including constructors, and 74 ASCII-only exclusions (66 fields, seven other non-theorems and one instance). No other planned name was absent. Of 158 ASCII proposals, 48 theorem spellings changed. Another 33 names moved with their parent while retaining their original leaf. No private helper needed promotion. The mass-constrained stability theorem uses `ExpStability` to fit the line limit. Its hypotheses remain explicit.

The [wrapper comparison](wrapper-results.tsv) covers all 62 candidates. The 25 removals have equal elaborated types up to bound names, type constants and axiom sets, visible targets and no protected root or signature use. The remaining 37 include 21 definitions or records, 15 targets unavailable at the required uses and one other type mismatch. The map records each surviving target by its source-facing name. One private target remains private. The 535 original keep decisions stand.

### Verification

Job 21557 built the baseline and the renamed tree in one allocation. Stage 2 processed all 1,405 modules. For 22 modules the default parser environment did not reproduce the project settings. A temporary source prefix after imports restored the project's existing `maxSynthPendingDepth` and `relaxedAutoImplicit` settings. The two added lines and their UTF-8 byte count were subtracted from the recorded positions before editing. The private reference prefix in standalone extraction omits the module, so the join supplies it from the input file. Two anonymous instance keywords needed no spelling change. All 1,160 proposed declaration and possible promotion names plus the shortened name gave unknown-identifier diagnostics against pinned Mathlib before use.

The integrated build completed 9,880 tasks with zero errors and zero warnings. The umbrella imports all 1,404 library modules. No budget settings or diagnostic commands remain in library code. The live documentation scan checked 15 files, including both command lists. Tectonic was unavailable. Rebuild `ERRATA.pdf` and `research_notes/FARLEFT_CHI4_RESOLUTION.pdf` with the README commands.

The baseline renderer maps constant spellings before Lean chooses line breaks. This matters because qualifying a name changes pretty-print widths. The ten stability statements bind a local variable named `cStarStar`, which stays unqualified. The renderer checks the mapped token sequence against the original text with the constant map applied. The final comparison uses the complete bytes, including whitespace. The [mapped types](mapped/types.gz) and [mapped axioms](mapped/axioms) match all 175 printer entries, including the Liang module that also names a constant.

The structural comparison covers 174 named roots and all 5,183 baseline declarations in 127 whole-module roots, including 57 moved modules. It maps module names in hygienic binder names and in four generated notation helpers. The equation theorem `ShenWork.Paper1.rpowLip.eq_1` exists in both environments and is now generated in a protected module. Its separate printed declaration and proof agree byte for byte. See the [verification record](verification.txt).

### Provenance scan

The same summary scan excluded the Liang subtree in both runs. Counts include comments and mathematical uses. The scan does not classify every hit as a naming defect.

| Measure | Before | After |
|---|---:|---:|
| Files scanned | 1,388 | 1,388 |
| Files with hits | 489 | 384 |
| Hits | 3,414 | 2,636 |
| Version | 2,158 | 2,033 |
| Role | 1,044 | 391 |
| Agent | 174 | 174 |
| Question | 16 | 16 |
| Date | 13 | 13 |
| Commit | 5 | 5 |
| Host | 3 | 3 |
| Status | 1 | 1 |

## Original proposal

This is a proposal for step 5. The reference point is the declaration graph for `26bc8cb2`. The join on `reached_decls.txt` and positive module counts, excluding Liang by defining module, gives **15,650 constants in 1,355 modules**. All 174 in-scope named roots survive. The proposal changes 34 root names. Use the full old name as the key into [ROOTS.md](../ROOTS.md), including its errata and beyond-paper rows.

## Findings for the final report

The following are differences between what a short name suggests and what its statement supplies. They do not establish a gap in any proof. The statement register below distinguishes the 30 leaves containing `unconditional` from names that merely inherit such a namespace.

| Result or source | What the reader needs to know |
|---|---|
| TW Proposition 1.1, `WholeLineChiLargeUnconditional`, `Proposition11PositiveErrata` | The proof establishes the encoded minimum of two quotients. At γ = 1 and m ≥ 1 the minimum is zero in Lean. Preserve the vacuity witness and the implication to the positive critical threshold separately. |
| TW Theorem 1.2, three sign branches | All require the stable regime. The positive branch explicitly requires 0 < χ < min(1/2, χ*) and α = m + γ − 1. The paper-datum result also assumes χ < 1/2 and criticality. |
| TW Theorem 1.3, `Theorem13ChiPosNatural` | Positive-χ uniqueness assumes χ < 1/2. Neither stability nor uniqueness covers the printed positive range starting at 1/2. |
| TW Lemma 2.1 | Keep the L¹ smoothing names specific. The abstract estimate package and its instances do not supply the full printed family. |
| Interval heat, `IntervalFullKernelInterchange` | Both operator conclusions still take a kernel formula. Distinguish the spectral proofs in `IntervalFullKernelSpectralClean` by their continuity and coefficient hypotheses. |
| CRS-I Theorem 1.1, `IntervalChiNegHeadline` | The nonpositive and negative results require positive a and b and α, γ ≥ 1. The zero-logistic branch is vacuous under these hypotheses. The zero-χ local and global versions also have positivity assumptions. |
| CRS-I Theorem 1.2 | The interval theorem and both critical branches take the guard a = 0 ∨ b > 0. The positive critical branch additionally requires χ₀ > 0. Distinguish the corrected general-m model and the theorem about the slow branch itself. |
| CRS-I Theorem 1.3 | The reduced condition identifies K and requires 2 − 2m < Q* in printed case IV. The paper-constants specialization uses m ≥ 1 and a scale inequality. Preserve the counterexample. |
| CRS-I interval resolver | Pointwise equality with v uses a classical solution and interior time and space. Give the closed-interval result its own name. |
| CRS-II Theorem 2.2 | The abstract constants must use the critical Neumann spectrum. The minimal branch requires the zero-logistic regime, and its branch lemma takes a positive equilibrium parameter and subcritical sensitivity. The sup-norm stability results assume equilibrium and linear stability. Only the concrete constants theorem supplies the spectrum condition internally. |
| CRS-II coverage | Proposition 1.2, Lemmas 3.2, 3.3, 3.5, 7.1, A.1, A.7, A.8 and Corollary 5.1 remain conditional in the charter. Preserve those qualifiers in the README. A.5 points to Part I Lemma 2.4. |

### Naming and references

Use UpperCamelCase for structures, classes and named propositions, lowerCamelCase for functions and snake_case for theorem phrases, preserving established family stems. Put a sufficient hypothesis after `_of_` and a counterexample under `not_` or a precise failure claim. A theorem proving a named proposition can use `.holds`. This avoids collisions with `Lemma_2_5`, `Lemma_5_3` and `Lemma_3_1`. The two boundary-slope lemmas use `slopeConst` for the negative slope bound, leaving the growth-rate inequalities distinct.

Retain published numbers on actual paper statements. The README should join each ROOTS row to the mapped declaration, with unchanged names passing through. Source docstrings should cite author, year, item, PDF page or equation and, where appropriate, the erratum and changed hypotheses. Use the bibliography for the year. Never invent a paper number for a new result. Keep the reference in source when stripping its docstring from the platform payload.

## Vocabulary

Count camel-case and underscore segments removed from full source-facing declaration names and module paths, case-insensitively. A changed parent counts at every reached child, including generated children. Namespace rows and Lean's private module prefix do not count again. Singular and plural tokens are separate. The default below applies within a family. When the statement gives the actual hypothesis or conclusion, use that phrase in place of the entire engineering label. Avoid repeating an adjacent noun, as in `FluxDerivativeExpansion`.

| Word | Removed | Replacement by mathematical use |
|---|---:|---|
| Producer | 157 | Construction for constructed data, Bounds for estimate families |
| Route | 130 | WaveDerivative for TW implicit steps, FluxExpansion for CRS-II, drop DirectRoute from the Agmon inequality |
| Inputs | 99 | Hypotheses |
| Frontier | 79 | Criterion for a sufficient condition, plural Criteria |
| Residual | 77 | Condition for outstanding premises, name the restart window on Picard identities |
| Bridge | 74 | Transfer between representations, use the actual identity on a formula |
| Assembly | 61 | Consequences for grouped results, Hypotheses for the truncated-data record |
| Unconditional | 51 | Drop when proved outright, otherwise name the premise with `_of_` |
| Wiring | 46 | Implication for a deduction, Hypotheses for the left-profile assumptions |
| Discharge | 39 | State the established bound, comparison or regularity result directly |

| Other labels | Convention |
|---|---|
| Adapter, Headline, LedgerSweep | Conversion, the conclusion itself, LimitRegularity |
| Faithful, Committed, Legacy | Semigroup for the restart operator, Model for an encoded statement, Quotient for the TW threshold. Name the finite-horizon alternative or slope constant explicitly. |
| Stage1, Stage3, StageA, StageB | LocalMoment and GradientFromLocalMoments for TW, SignalBounds and BasinEntry for CRS-II |
| Cron2, F1Probe, T6, R3, Brick, A2/A3 | Drop scheduling labels. Use Neumann, slice agreement, boundary-door parity, coefficient square sum, sine norm, square derivative or initial trace as appropriate. |
| Supply, Provider, Package | Name bounds, data families and norms. The chart operator lemma gives existence of a continuous linear map. |
| Final, Clean, Proved, Proven, Audit, Close | Use the exact conclusion, hypothesis, or `.holds`. The negative-part estimate uses the tangent at the right argument. |
| PaperOne | Paper1 throughout, including ConvLeibniz |
| Impl, Seam, version V with digits, agent and ticket labels | No additional process use identified in the scoped names. Preserve mathematical symbols as documented below. |

## Layout

Every count below includes unchanged paths. The longest proposed path has four components including ShenWork. All directories have multiple children. Keep the paper identity in the directory and the mathematical subject in the filename. Separate shared estimates from files that rely on paper models.

| Below ShenWork | Files | Scope |
|---|---:|---|
| Paper1 | 458 | Traveling waves, their definitions, existence, stability, uniqueness and corrections |
| Paper2 | 431 | Bounded-domain definitions, point-domain ODEs, interval existence and boundedness |
| Paper3 | 292 | Persistence, stabilization and the m = 3 counterexample |
| SlowChemotaxis | 11 | Interval vanishing for 0 < m < 1 |
| HigherDim | 18 | Domain and vanishing estimates in any dimension |
| HigherDim.Existence | 25 | Heat construction, mild solutions, maximality and continuation |
| PDE | 14 | Shared PDE estimates without detected paper imports |
| PDE.Interval | 87 | Interval applications with direct or indirect model imports |
| Analysis | 2 | Gronwall and dispersal kernels |
| Wiener | 15 | Weighted convolution algebra and multipliers |
| Wiener.EWA | 2 | Coefficient and parity applications |

Use a directory prefix for namespaces, followed by the object namespace where needed. Keep the existing top-level slow-chemotaxis namespaces and shorten the physical paths to match. Qualify root-level model declarations and their fields. Keep library extensions for dot notation. In mixed files, separate paper-specific results at application time, especially the six CRS-II appendix declarations in the CRS-I corrected semigroup file. The library allowlist in ROOTS remains authoritative. The import screen uses source import lines and transitive closure, so recheck imports after splitting.

## Reading and applying the tables

The whole-tree provenance pass was stopped before its summary. Its scope includes discarded files and comments. The scoped pass ran the checker’s identifier rules and pattern classes on all proposed surviving names and paths. The only agent-pattern match was Dot. The retained-term index below documents the mathematical uses. Wrapper target keys follow the same percent-decoding rule as rename keys.

* `renames.tsv` contains changed rows only. Keys are kind and full baseline name. Four historical spellings in old keys use percent escapes for the initial letter of a restricted word. Decode once with `urllib.parse.unquote` before joining. Use the graph name for private keys and the source-facing qualified spelling for targets. A module move regenerates private prefixes automatically. A namespace row summarizes a family, never apply it twice to a declaration row.
* The graph has 14,717 positive source spans and 933 zero-line entries. The source pass read graph ranges and inspected statement text programmatically, with targeted review of ambiguous and conditional families. For the 45 changed zero-line entries, the cited span belongs to the generating declaration. Constructors, equations, projections and generated helpers follow their owner. Rename source fields at the binder, never patch generated constants. Re-resolve locations after pruning.
* `ascii.tsv` lists the 158 affected names, including 26 with primes. Spell primes as `_prime`, use Zero, Two and Three for indices, write Greek names out and use Linear for the linear-map subscript. Preserve binders and notation. Check fully dotted theorem names and their dot-to-underscore module keys.
* **Mathlib pending.** The local pinned package was absent. The complete pending list is the `new` column of every decl row and the nonempty `deprivatized_name` entries of `private.tsv`. Recheck at the PLAN pin. All proposed targets are distinct across kinds, avoid existing reached names and satisfy the ASCII check. The 10,214 public theorem-kind entries also have distinct flattened keys. Kernel acceptance remains pending.
* `private.tsv` separates the one generated cross-module proof from five definition-bundle dependencies and five proof-only paths. The graph identifies no mandatory source promotion through a direct external use or a signature exported across modules. Follow type dependencies transitively. Retain proof-only helpers locally when inlining works. Recheck the five bundle rows against the actual split. The ten possible public spellings are free in the project graph.
* `wrappers.tsv` retains 535 rows and sends 62 to comparison. Protect named and module roots, root signature dependencies, specializations, attributed declarations, instances and abstraction barriers. Compare elaborated binders, type skeletons, constants and axioms before removing anything. Check target visibility and argument order at all uses, preserve the upstream proof and restore on failure. Regenerate spans before application.
* Apply a batch by resolved reference ranges in one pass. Update imports, generators, docs and the README mapping. Re-elaborate to catch recursive and macro-generated references. Compare every root's type and axioms to baseline and run the integrated build before acceptance. This proposal changes no Lean source and runs no builds.

## Changed roots

A row may have more than one charter entry. Follow the source column in ROOTS for citations and page numbers.

| Charter item | Mapped full name | Baseline location |
|---|---|---|
| Lemma 5.3 | `ShenWork.Paper1.Lemma_5_3.holds` | `ShenWork/Paper1/Lemma53Full.lean:1127` |
| Proposition 1.2 | `ShenWork.Paper1.Proposition_1_2.holds` | `ShenWork/Paper1/Proposition12Complete.lean:19` |
| Theorem 1.1 | `ShenWork.Paper1.Theorem_1_1.holds` | `ShenWork/Paper1/Theorem1_1Unconditional.lean:9` |
| Theorem 1.1 | `ShenWork.Paper1.Theorem_1_1.exists_positive_wave` | `ShenWork/Paper1/Theorem1_1Unconditional.lean:27` |
| Theorem 1.3 | `ShenWork.Paper1.Theorem_1_3_amended_chi_pos_of_lt_half` | `ShenWork/Paper1/Theorem13ChiPosNatural.lean:26` |
| Proposition 1.1 | `ShenWork.Paper1.paper1_Proposition_1_1_quotient_threshold` | `ShenWork/Paper1/WholeLineChiLargeUnconditional.lean:26` |
| Theorem 1.2 | `ShenWork.Paper1.paper1_Theorem_1_2_chi_neg_of_stable_regime` | `ShenWork/Paper1/Paper1Theorem12ChiNegUnconditional.lean:73` |
| Theorem 1.2 | `ShenWork.Paper1.paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical` | `ShenWork/Paper1/WholeLineChiPosHeadlineNatural.lean:25` |
| Theorem 1.2 | `ShenWork.Paper1.paper1_Theorem_1_2_chi_pos_of_stable_regime_lt_half_lt_chiStar_critical` | `ShenWork/Paper1/Paper1Theorem12ChiPosUnconditional.lean:27` |
| Theorem 1.2 | `ShenWork.Paper1.paper1_Theorem_1_2_chi_zero_of_stable_regime` | `ShenWork/Paper1/Paper1Theorem12ChiZeroUnconditional.lean:34` |
| Proposition 1.1 | `ShenWork.Paper1.proposition11_quotient_threshold_vacuous_at_gamma_one` | `ShenWork/Paper1/Proposition11PositiveErrata.lean:63` |
| Far-left χ = 4: obstruction | `ShenWork.Paper1.farLeft_floor_arbitraryFrame_false_chi_zero` | `ShenWork/Paper1/WholeLineConvectiveEscapePDE.lean:277` |
| Theorem 1.1 | `ShenWork.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNeg_of_positive_logistic` | `ShenWork/Paper2/IntervalChiNegHeadline.lean:41` |
| Theorem 1.1, Proposition 1.2 | `ShenWork.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNonpos_of_positive_logistic` | `ShenWork/Paper2/IntervalChiNegHeadline.lean:49` |
| CRS-I Prop 1.1 (E5) | `ShenWork.Paper2.IntervalDomainCorrectedProposition11.not_finiteHorizonAlternativeForAllSolutions_of_positive_equilibrium` | `ShenWork/Paper2/IntervalDomainCorrectedProposition11.lean:42` |
| Lemma 2.6 | `ShenWork.Paper2.IntervalDomainLemma26ContinuousLp.Lemma_2_6_intervalDomain_from_continuous_lp_bounds` | `ShenWork/Paper2/IntervalDomainLemma26Unconditional.lean:78` |
| Lemma 2.7 | `ShenWork.Paper2.IntervalDomainLemma27Counterexample.Lemma_2_7_intervalDomain_from_continuous_bound` | `ShenWork/Paper2/IntervalDomainLemma27Unconditional.lean:135` |
| CRS-I Lemma 2.7 (E6) | `ShenWork.Paper2.IntervalDomainLemma27Counterexample.not_Lemma_2_7_intervalDomain` | `ShenWork/Paper2/IntervalDomainLemma27Unconditional.lean:82` |
| Lemma 4.1 | `ShenWork.Paper2.IntervalDomainLemma41Interpolation.Lemma_4_1_intervalDomain` | `ShenWork/Paper2/IntervalDomainLemma41Unconditional.lean:40` |
| Theorem 1.2 | `ShenWork.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM` | `ShenWork/Paper2/IntervalDomainMTheorem12Headline.lean:106` |
| Theorem 1.2 | `ShenWork.Paper2.IntervalDomainTheorem12SlowBranchClosure.Theorem_1_2_intervalDomain_of_logistic_guard` | `ShenWork/Paper2/IntervalDomainTheorem12SlowBranchClosure.lean:105` |
| Theorem 1.2 | `ShenWork.Paper2.IntervalDomainTheorem12SlowBranchClosure.correctedTheorem12_intervalDomainM_model` | `ShenWork/Paper2/IntervalDomainTheorem12SlowBranchClosure.lean:146` |
| CRS-I Thm 1.3 (E4) | `ShenWork.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.CorrectedTheorem_1_3_OneDimensional` | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedHeadline.lean:32` |
| Theorem 1.3 | `ShenWork.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM` | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedHeadline.lean:141` |
| Proposition 2.5 | `ShenWork.Paper2.IntervalDomainTheorem13MinimalHypotheses.Proposition_2_5_intervalDomain` | `ShenWork/Paper2/IntervalDomainTheorem13MinimalResidual.lean:191` |
| CRS-I Thm 1.3 (interface) | `ShenWork.Paper2.IntervalDomainTheorem13MinimalHypotheses.not_IntervalDomainTheorem13CriterionData_of_real_regime` | `ShenWork/Paper2/IntervalDomainTheorem13MinimalResidual.lean:52` |
| Theorem 1.3 | `ShenWork.Paper2.IntervalSharpSemigroupLogisticConditions.Theorem_1_3_intervalDomainM_caseIV_with_paperConstants` | `ShenWork/Paper2/IntervalSharpSemigroupResidualAudit.lean:127` |
| Lemma 3.1 | `ShenWork.Paper3.Lemma_3_1.holds` | `ShenWork/Paper3/Statements.lean:11064` |
| Theorem 2.1 | `ShenWork.Paper3.Theorem_2_1_part2_intervalDomainM` | `ShenWork/Paper3/IntervalDomainPersistenceActualLinearPart2Faithful.lean:37` |
| Theorem 2.1 | `ShenWork.Paper3.Theorem_2_1_part3_intervalDomainM` | `ShenWork/Paper3/IntervalDomainPersistenceGeneralMPart3.lean:53` |
| Theorem 2.1 | `ShenWork.Paper3.Theorem_2_1_part4_intervalDomainM_physicalMass` | `ShenWork/Paper3/IntervalDomainPersistenceMinimalPhysicalMass.lean:65` |
| Theorem 2.2 | `ShenWork.Paper3.intervalDomainM_Theorem_2_2_Eventual_concrete` | `ShenWork/Paper3/IntervalDomainMMinimalFaithfulTheorem22.lean:326` |
| Theorem 2.2 | `ShenWork.Paper3.intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum` | `ShenWork/Paper3/IntervalDomainMMinimalFaithfulTheorem22.lean:297` |
| Proposition 1.4 | `ShenWork.Paper3.intervalDomain_Proposition_1_4` | `ShenWork/Paper3/IntervalDomainRecalledProposition14.lean:43` |

## Statement register

For each status-bearing leaf the table gives its replacement and the explicit named hypotheses in the source header. A proposition can have further conditions inside its definition or to the right of an implication.

| Baseline location | Proposed name | Leading named hypotheses |
|---|---|---|
| `ShenWork/PDE/IntervalFullKernelInterchange.lean:387` | `ShenWork.IntervalFullKernelInterchange.intervalFullSemigroupOperator_contDiff_two_of_kernel_formula` | `ht`, `hf`, `hM`, `hkernel` |
| `ShenWork/PDE/IntervalFullKernelInterchange.lean:374` | `ShenWork.IntervalFullKernelInterchange.intervalFullSemigroupOperator_eq_cosineHeatValue_of_kernel_formula` | `ht`, `hf`, `hx`, `hkernel` |
| `ShenWork/Paper1/Proposition12Complete.lean:19` | `ShenWork.Paper1.Proposition_1_2.holds` | None in header |
| `ShenWork/Paper1/Theorem1_1Unconditional.lean:9` | `ShenWork.Paper1.Theorem_1_1.holds` | None in header |
| `ShenWork/Paper1/Theorem1_1Unconditional.lean:27` | `ShenWork.Paper1.Theorem_1_1.exists_positive_wave` | None in header |
| `ShenWork/Paper1/WholeLineChiLargeUnconditional.lean:26` | `ShenWork.Paper1.paper1_Proposition_1_1_quotient_threshold` | None in header |
| `ShenWork/Paper1/Paper1Theorem12ChiNegUnconditional.lean:73` | `ShenWork.Paper1.paper1_Theorem_1_2_chi_neg_of_stable_regime` | `hregime`, `hchi` |
| `ShenWork/Paper1/Paper1Theorem12ChiPosUnconditional.lean:27` | `ShenWork.Paper1.paper1_Theorem_1_2_chi_pos_of_stable_regime_lt_half_lt_chiStar_critical` | `hregime`, `hchi`, `hchi_small`, `hcritical` |
| `ShenWork/Paper1/Paper1Theorem12ChiZeroUnconditional.lean:34` | `ShenWork.Paper1.paper1_Theorem_1_2_chi_zero_of_stable_regime` | `hregime`, `hchi0` |
| `ShenWork/Paper1/WholeLineConvectiveEscapePDE.lean:277` | `ShenWork.Paper1.farLeft_floor_arbitraryFrame_false_chi_zero` | None in header |
| `ShenWork/Paper1/WholeLineChiLargeUnconditional.lean:18` | `ShenWork.Paper1.wholeLineLargeChiCriticalContinuationBootstrap` | None in header |
| `ShenWork/Paper2/IntervalChiNegHeadline.lean:41` | `ShenWork.Paper2.IntervalChiNegTruncatedExistence.paper2_chiNeg_of_positive_logistic` | `hχ`, `ha`, `hb`, `hα`, `hγ` |
| `ShenWork/Paper2/IntervalDomainLpHeadline.lean:30` | `ShenWork.Paper2.IntervalDomainCriticalLpBounds.Theorem_1_2_intervalDomain_critical_branch_of_logistic_guard` | `hguard` |
| `ShenWork/Paper2/IntervalDomainTheorem12PositiveCriticalAllExponents.lean:268` | `ShenWork.Paper2.IntervalDomainM.Theorem_1_2_intervalDomain_positive_critical_branch_of_logistic_guard` | `hguard`, `hχ` |
| `ShenWork/Paper2/IntervalDomainTheorem12SlowBranchClosure.lean:96` | `ShenWork.Paper2.IntervalDomainTheorem12SlowBranchClosure.slowBranchCondition_for_all_parameters` | None in header |
| `ShenWork/Paper2/IntervalDomainTheorem12SlowBranchClosure.lean:105` | `ShenWork.Paper2.IntervalDomainTheorem12SlowBranchClosure.Theorem_1_2_intervalDomain_of_logistic_guard` | `hguard` |
| `ShenWork/Paper2/IntervalDomainTheorem12SlowBranchClosure.lean:146` | `ShenWork.Paper2.IntervalDomainTheorem12SlowBranchClosure.correctedTheorem12_intervalDomainM_model` | None in header |
| `ShenWork/Paper2/IntervalDomainTheorem13MinimalResidual.lean:191` | `ShenWork.Paper2.IntervalDomainTheorem13MinimalHypotheses.Proposition_2_5_intervalDomain` | None in header |
| `ShenWork/Paper2/IntervalDomainTheorem11ChiZeroUnconditional.lean:47` | `ShenWork.Paper2.intervalDomain_theorem_1_1_chiZero_of_positive_logistic` | `hχ0`, `ha`, `hb`, `hα`, `hγ` |
| `ShenWork/Paper2/IntervalDomainTheorem11ChiZeroUnconditional.lean:11` | `ShenWork.Paper2.intervalDomain_uniformLocalExistence_chiZero_of_positive_logistic` | `hχ0`, `ha`, `hb`, `hα`, `hγ` |
| `ShenWork/Paper2/IntervalDomainL2StaticVDifference.lean:225` | `ShenWork.Paper2.solution_v_eq_resolver_pointwise_of_solution_interior` | `hsol`, `ht`, `hx` |
| `ShenWork/Paper3/IntervalDomainMMinimalFaithfulTheorem22.lean:326` | `ShenWork.Paper3.intervalDomainM_Theorem_2_2_Eventual_concrete` | None in header |
| `ShenWork/Paper3/IntervalDomainMMinimalFaithfulTheorem22.lean:271` | `ShenWork.Paper3.intervalDomainM_Theorem_2_2_Eventual_minimal_of_critical_spectrum` | `ha0`, `hb0`, `hC` |
| `ShenWork/Paper3/IntervalDomainMFaithfulTheorem22.lean:39` | `ShenWork.Paper3.intervalDomainM_Theorem_2_2_Eventual_positiveLogistic_of_critical_spectrum` | `haP`, `hbP`, `hC` |
| `ShenWork/Paper3/IntervalDomainMMinimalFaithfulTheorem22.lean:297` | `ShenWork.Paper3.intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum` | `hC` |
| `ShenWork/Paper3/IntervalDomainMMinimalFaithfulTheorem22.lean:247` | `ShenWork.Paper3.intervalDomainM_Theorem_2_2_minimalEventual_branch_of_critical_spectrum_and_subcritical_chi` | `ha0`, `hb0`, `hC`, `huStar`, `hchi` |
| `ShenWork/Paper3/IntervalDomainMFaithfulTheorem22.lean:12` | `ShenWork.Paper3.intervalDomainM_Theorem_2_2_positiveEventual_branch_of_critical_spectrum` | `hC`, `ha`, `hb` |
| `ShenWork/Paper3/IntervalDomainMWeakSupStageB.lean:26` | `ShenWork.Paper3.intervalDomainM_eventualLocallyExponentiallyStableFromSup_of_equilibrium_and_linear_stability` | `ha`, `heq`, `hstable` |
| `ShenWork/Paper3/IntervalDomainMMinimalFaithfulTheorem22.lean:177` | `ShenWork.Paper3.intervalDomainM_eventualMassConstrainedLocallyExponentiallyStableFromSup_of_equilibrium_and_linear_stability` | `ha0`, `hb0`, `heq`, `hstable` |
| `ShenWork/Paper3/IntervalDomainRecalledProposition14.lean:43` | `ShenWork.Paper3.intervalDomain_Proposition_1_4` | None in header |

## Retained mathematical terms

The index uses final spellings. Children inherit the mathematical distinction of their parent. The location is the original source or generating declaration. Raw difference quotients and the unnormalized profiles also keep Raw. The symbol BV2 bounds the second derivative in V2_bound. Local binder names such as hV2 have no rename row.

| Name | Retained term and reason | Source |
|---|---|---|
| `ShenWork.HigherDim.Existence.HeatInterface` | interface — Junction of the barrier branches | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatInterface.lean` |
| `ShenWork.HigherDim.Existence.NormalChart.boundary_frontier` | frontier — Topological boundary of the domain | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/NormalAtlas.lean:65` |
| `ShenWork.HigherDim.Existence.ParametrixBounds.residual` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ParametrixCorrection.lean:48` |
| `ShenWork.HigherDim.Existence.ParametrixData.R` | R — Time-indexed operator on continuous functions | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ParametrixCorrection.lean:91` |
| `ShenWork.HigherDim.Existence.ab_residual_box_open` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateBounds.lean:346` |
| `ShenWork.HigherDim.Existence.ab_residual_cutoff_zero` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateBounds.lean:338` |
| `ShenWork.HigherDim.Existence.ab_residual_lap_mul` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateBounds.lean:276` |
| `ShenWork.HigherDim.Existence.ab_residual_lap_mul._simp_1_1` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateBounds.lean:276` |
| `ShenWork.HigherDim.Existence.ab_residual_lap_mul._simp_1_2` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateBounds.lean:276` |
| `ShenWork.HigherDim.Existence.ao_residual_integrable` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateOperator.lean:3408` |
| `ShenWork.HigherDim.Existence.ao_residual_map_integral` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateOperator.lean:3422` |
| `ShenWork.HigherDim.Existence.chartApprox_residual_first_order_support_bounds` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateOperator.lean:5026` |
| `ShenWork.HigherDim.Existence.chartApprox_residual_identity` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateOperator.lean:3441` |
| `ShenWork.HigherDim.Existence.chartApprox_residual_support_bounds` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateOperator.lean:3563` |
| `ShenWork.HigherDim.Existence.chartResidualKernel` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateBounds.lean:97` |
| `ShenWork.HigherDim.Existence.compact_frontier` | frontier — Topological boundary of the domain | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/Geometry.lean:57` |
| `ShenWork.HigherDim.Existence.correctedHeat` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:20` |
| `ShenWork.HigherDim.Existence.correctedHeat.eq_1` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:20` |
| `ShenWork.HigherDim.Existence.correctedHeatDerivative` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:26` |
| `ShenWork.HigherDim.Existence.correctedHeatDerivative.eq_1` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:26` |
| `ShenWork.HigherDim.Existence.correctedHeat_add` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:1928` |
| `ShenWork.HigherDim.Existence.correctedHeat_classical` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:1626` |
| `ShenWork.HigherDim.Existence.correctedHeat_equation` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:1655` |
| `ShenWork.HigherDim.Existence.correctedHeat_initial` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:1692` |
| `ShenWork.HigherDim.Existence.correctedHeat_order` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:1871` |
| `ShenWork.HigherDim.Existence.ho_corrected_continuous` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:1785` |
| `ShenWork.HigherDim.Existence.ho_corrected_deriv` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:1805` |
| `ShenWork.HigherDim.Existence.ho_corrected_shift` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:1815` |
| `ShenWork.HigherDim.Existence.ho_corrected_zero` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/HeatOperator.lean:1780` |
| `ShenWork.HigherDim.Existence.je_reflect_glue_cont` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/JetEstimates.lean:1480` |
| `ShenWork.HigherDim.Existence.je_reflect_glue_deriv` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/JetEstimates.lean:1457` |
| `ShenWork.HigherDim.Existence.je_reflect_scale_fixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/JetEstimates.lean:1433` |
| `ShenWork.HigherDim.Existence.na_projected_frontier` | frontier — Topological boundary of the domain | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/NormalAtlas.lean:557` |
| `ShenWork.HigherDim.Existence.parametrixOperators_residual_identity` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateBounds.lean:2259` |
| `ShenWork.HigherDim.Existence.picard_fixed_point` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/MildSolution.lean:21` |
| `ShenWork.HigherDim.Existence.residual_eval_fderiv_le` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateOperator.lean:4543` |
| `ShenWork.HigherDim.Existence.residual_mul_fderiv_le` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateOperator.lean:4557` |
| `ShenWork.HigherDim.Existence.residual_sum_fderiv_le` | residual — Parametrix error or its kernel estimate | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Existence/ApproximateOperator.lean:4565` |
| `ShenWork.HigherDim.exists_abs_le_of_frontier_zero` | frontier — Topological boundary of the domain | `ShenWork/Paper2/SlowChemotaxis/HigherDim/Divergence.lean:241` |
| `ShenWork.IntervalConjugatePicard.UniformConjugateMildExistenceCore.R` | R — Named operator, profile or radius parameter | `ShenWork/Paper2/IntervalUniformConjugateCore.lean:40` |
| `ShenWork.IntervalMildTimeDerivContinuity.mildSolution_timeDeriv_continuousOn_fixed_x` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/IntervalMildTimeDerivContinuity.lean:106` |
| `ShenWork.IntervalPicardIterateTimeC1.logisticSourceDot` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper2/IntervalPicardIterateTimeC1.lean:399` |
| `ShenWork.IntervalPicardIterateTimeC1.logisticSourceDot_continuousOn` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper2/IntervalPicardIterateTimeC1.lean:524` |
| `ShenWork.IntervalPicardIterateTimeC1Full.logisticSourceDot_continuousOn_joint` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper2/IntervalPicardIterateTimeC1Full.lean:50` |
| `ShenWork.IntervalPicardLevel0SourceTimeC1On.heatSourceDot` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper2/IntervalPicardLevel0SourceTimeC1On.lean:61` |
| `ShenWork.IntervalPicardLevel0SourceTimeC1On.heatSourceDot.eq_1` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper2/IntervalPicardLevel0SourceTimeC1On.lean:61` |
| `ShenWork.IntervalPicardLevel0SourceTimeC1On.heatSourceDot_jointContinuousOn` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper2/IntervalPicardLevel0SourceTimeC1On.lean:190` |
| `ShenWork.IntervalPicardSourceTimeC1OnRecursion.logisticSourceDot_continuousOn_joint_On_shift` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper2/IntervalPicardSourceTimeC1OnRecursion.lean:42` |
| `ShenWork.M3Counterexample.blownPolynomialFluxResidual` | residual — Rescaled residual for the steady implicit branch | `ShenWork/Paper3/MinimalSteadyWADirection.lean:196` |
| `ShenWork.M3Counterexample.blownResidual` | residual — Rescaled residual for the steady implicit branch | `ShenWork/Paper3/MinimalSteadyWABlowup.lean:183` |
| `ShenWork.M3Counterexample.blownResidual.eq_1` | residual — Rescaled residual for the steady implicit branch | `ShenWork/Paper3/MinimalSteadyWABlowup.lean:183` |
| `ShenWork.M3Counterexample.blownResidual_base` | residual — Rescaled residual for the steady implicit branch | `ShenWork/Paper3/MinimalSteadyWABlowup.lean:323` |
| `ShenWork.M3Counterexample.blownResidual_contDiffAt` | residual — Rescaled residual for the steady implicit branch | `ShenWork/Paper3/MinimalSteadyWABlowup.lean:467` |
| `ShenWork.M3Counterexample.blownResidual_partial_fderiv` | residual — Rescaled residual for the steady implicit branch | `ShenWork/Paper3/MinimalSteadyWAImplicitBranch.lean:355` |
| `ShenWork.M3Counterexample.blownResidual_partial_isInvertible` | residual — Rescaled residual for the steady implicit branch | `ShenWork/Paper3/MinimalSteadyWAImplicitBranch.lean:393` |
| `ShenWork.M3Counterexample.blownResidual_zero_imp_polynomialFlux_zero` | residual — Rescaled residual for the steady implicit branch | `ShenWork/Paper3/MinimalSteadyWADirection.lean:223` |
| `ShenWork.M3Counterexample.directionDenominatorDDot` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1146` |
| `ShenWork.M3Counterexample.directionDenominatorDDot.eq_1` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1146` |
| `ShenWork.M3Counterexample.directionDenominatorDot` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:658` |
| `ShenWork.M3Counterexample.directionDenominatorDot.eq_1` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:658` |
| `ShenWork.M3Counterexample.directionFluxCoreDDot` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1158` |
| `ShenWork.M3Counterexample.directionFluxCoreDDot.eq_1` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1158` |
| `ShenWork.M3Counterexample.directionFluxCoreDot` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:672` |
| `ShenWork.M3Counterexample.directionFluxCoreDot.eq_1` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:672` |
| `ShenWork.M3Counterexample.directionPopulationCubeDDot` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1151` |
| `ShenWork.M3Counterexample.directionPopulationCubeDDot.eq_1` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1151` |
| `ShenWork.M3Counterexample.directionPopulationCubeDot` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:662` |
| `ShenWork.M3Counterexample.directionPopulationCubeDot.eq_1` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:662` |
| `ShenWork.M3Counterexample.directionPopulationDDot` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1141` |
| `ShenWork.M3Counterexample.directionPopulationDDot.eq_1` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:1141` |
| `ShenWork.M3Counterexample.directionPopulationDot` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:654` |
| `ShenWork.M3Counterexample.directionPopulationDot.eq_1` | dot — Time or directional derivative, doubled for the second derivative | `ShenWork/Paper3/MinimalSteadyWADirection.lean:654` |
| `ShenWork.M3Counterexample.evalC_minimalSteadyPhysicalFluxResidual` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper3/MinimalSteadyWAPopulationEquation.lean:215` |
| `ShenWork.M3Counterexample.evenReal_iff_fixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper3/StaticWASymmetry.lean:202` |
| `ShenWork.M3Counterexample.eventually_blownPolynomialFluxResidual_branch` | residual — Rescaled residual for the steady implicit branch | `ShenWork/Paper3/MinimalSteadyWADirection.lean:297` |
| `ShenWork.M3Counterexample.eventually_blownResidual_minimalSteadyImplicitBranch` | residual — Rescaled residual for the steady implicit branch | `ShenWork/Paper3/MinimalSteadyWAImplicitBranch.lean:433` |
| `ShenWork.M3Counterexample.eventually_minimalSteadyPhysicalFluxResidual_zero` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper3/MinimalSteadyWAPopulationEquation.lean:110` |
| `ShenWork.M3Counterexample.minimalSteadyPhysicalFluxResidual` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper3/MinimalSteadyWAPopulationEquation.lean:74` |
| `ShenWork.M3Counterexample.minimalSteadyPhysicalFluxResidual_eq_amplitude` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper3/MinimalSteadyWAPopulationEquation.lean:81` |
| `ShenWork.PDE.Interval.IntervalNeumannEllipticResolverR` | R — Real-valued cosine-series resolvent | `ShenWork/PDE/IntervalNeumannEllipticResolverR.lean` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:317` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.M` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:321` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.T` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:319` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.c` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:323` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.hM` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:322` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.hT` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:320` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.hbound` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:327` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.hc` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:324` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.hcont` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:329` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.hfixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:326` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.hfloor` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:328` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.hmeas` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:330` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.mk` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:317` |
| `ShenWork.PDE.PositiveFloorPicard.PositiveFloorFixedPointData.u` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:325` |
| `ShenWork.PDE.PositiveFloorPicard.fixedPointData` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:332` |
| `ShenWork.PDE.PositiveFloorPicard.picardLimit_fixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/PDE/PositiveFloorPicard.lean:250` |
| `ShenWork.PDE.intervalNeumannResolverR` | R — Real-valued cosine-series resolvent | `ShenWork/PDE/IntervalNeumannEllipticResolverR.lean:94` |
| `ShenWork.Paper1.BoundedConvexProfileTrapData.exists_fixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/CompactConvexProfileSchauder.lean:1053` |
| `ShenWork.Paper1.ChiPosHalfLineRoundTargets` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosHalfLineTargets.lean:19` |
| `ShenWork.Paper1.ChiPosHalfLineRoundTargets.L_lt_one` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosHalfLineTargets.lean:26` |
| `ShenWork.Paper1.ChiPosHalfLineRoundTargets.Lraw_lt_one` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosHalfLineTargets.lean:32` |
| `ShenWork.Paper1.ChiPosHalfLineRoundTargets.mk` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosHalfLineTargets.lean:23` |
| `ShenWork.Paper1.ChiPosHalfLineRoundTargets.one_lt_A` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosHalfLineTargets.lean:27` |
| `ShenWork.Paper1.ChiPosHalfLineRoundTargets.one_lt_Araw` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosHalfLineTargets.lean:33` |
| `ShenWork.Paper1.ChiPosHalfLineRoundTargets.toChiPosRectangleRoundTargets` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosHalfLineTargets.lean:23` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:317` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.A` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:325` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.A_lt_M` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:331` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.Araw` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:324` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.Araw_lt_A` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:330` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.L` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:322` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.L_lt_Lraw` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:327` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.Lraw` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:323` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.Lraw_le_one` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:328` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.ceiling_delta` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:337` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.ceiling_raw_margin` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:336` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.ceiling_weighted_supersolution` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:614` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.ell_lt_L` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:326` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.floor_delta` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:333` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.floor_raw_margin` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:332` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.floor_weighted_subsolution` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:593` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.mk` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:320` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.next_ceiling_margin` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:341` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.next_floor_margin` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:340` |
| `ShenWork.Paper1.ChiPosRectangleRoundTargets.one_le_Araw` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:329` |
| `ShenWork.Paper1.ChiPosSupercriticalRectangleRoundTargets` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosSupercriticalRectangle.lean:480` |
| `ShenWork.Paper1.ChiPosSupercriticalRectangleRoundTargets.ceiling_gap_le_on` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosSupercriticalRectangle.lean:636` |
| `ShenWork.Paper1.ChiPosSupercriticalRectangleRoundTargets.ceiling_weighted_supersolution` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosSupercriticalRectangle.lean:669` |
| `ShenWork.Paper1.ChiPosSupercriticalRectangleRoundTargets.floor_gap_le_on` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosSupercriticalRectangle.lean:612` |
| `ShenWork.Paper1.ChiPosSupercriticalRectangleRoundTargets.floor_raw_margin_lt_reserve` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosSupercriticalRectangle.lean:486` |
| `ShenWork.Paper1.ChiPosSupercriticalRectangleRoundTargets.floor_weighted_subsolution` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosSupercriticalRectangle.lean:650` |
| `ShenWork.Paper1.ChiPosSupercriticalRectangleRoundTargets.mk` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosSupercriticalRectangle.lean:482` |
| `ShenWork.Paper1.ChiPosSupercriticalRectangleRoundTargets.threshold_lt_L` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosSupercriticalRectangle.lean:485` |
| `ShenWork.Paper1.ChiPosSupercriticalRectangleRoundTargets.toChiPosRectangleRoundTargets` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosSupercriticalRectangle.lean:482` |
| `ShenWork.Paper1.Freudenthal.brouwer_fixedPoint_unitCube` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/SchauderPrincipleAssembled.lean:20` |
| `ShenWork.Paper1.Freudenthal.strictify_fixedPoint_of_cube_parity` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/BrouwerCube.lean:652` |
| `ShenWork.Paper1.IsTravelingWave.translatedProfileTrajectoryFrom_isFixedPt` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityWaveTrajectory.lean:352` |
| `ShenWork.Paper1.Lemma_4_1_neg_frozen_holds_away_from_interface_of_plateau_source_bound` | interface — Junction of the barrier branches | `ShenWork/Paper1/Statements.lean:8462` |
| `ShenWork.Paper1.Lemma_4_1_neg_holds_away_from_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/Statements.lean:8418` |
| `ShenWork.Paper1.Lemma_4_1_pos_frozen_holds_away_from_interface_at_kappa` | interface — Junction of the barrier branches | `ShenWork/Paper1/Statements.lean:8437` |
| `ShenWork.Paper1.Lemma_4_1_strengthened_away_from_interface_direct` | interface — Junction of the barrier branches | `ShenWork/Paper1/Statements.lean:8490` |
| `ShenWork.Paper1.Lemma_5_1.fixed_point_conclusion_of_wave_derivative_bounds` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/Statements.lean:11280` |
| `ShenWork.Paper1.Lemma_5_1.fixed_point_signal_statement` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/Statements.lean:11234` |
| `ShenWork.Paper1.Lemma_5_1.fixed_point_signal_statement_of_continuous` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/Statements.lean:11260` |
| `ShenWork.Paper1.LocalUniformContinuousOn.fixed_of_common_limit` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/Statements.lean:5491` |
| `ShenWork.Paper1.LocalUniformCubeApproxData.residual_le` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper1/WaveG1Bridge.lean:30` |
| `ShenWork.Paper1.LocalUniformSequentiallyCompactRange.exists_fixed_of_approx_fixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/Statements.lean:5569` |
| `ShenWork.Paper1.LocallyUniformApproxFixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/Statements.lean:5529` |
| `ShenWork.Paper1.PaperFixedSourceOldData` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10155` |
| `ShenWork.Paper1.PaperFixedSourceOldData.L` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10163` |
| `ShenWork.Paper1.PaperFixedSourceOldData.L_nonneg` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10164` |
| `ShenWork.Paper1.PaperFixedSourceOldData.cont` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10160` |
| `ShenWork.Paper1.PaperFixedSourceOldData.holderQuant` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10182` |
| `ShenWork.Paper1.PaperFixedSourceOldData.le_barrier` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10162` |
| `ShenWork.Paper1.PaperFixedSourceOldData.localLipQuant` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10169` |
| `ShenWork.Paper1.PaperFixedSourceOldData.local_lip` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10165` |
| `ShenWork.Paper1.PaperFixedSourceOldData.mk` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10158` |
| `ShenWork.Paper1.PaperFixedSourceOldData.nonneg` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10161` |
| `ShenWork.Paper1.PaperIterateBase.toFixedSourceOldData` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10190` |
| `ShenWork.Paper1.PaperLocalFixedStepData` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:17` |
| `ShenWork.Paper1.PaperLocalFixedStepData.antitone_of_old_pos_contDiff_one` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WaveLocalStepPositivity.lean:97` |
| `ShenWork.Paper1.PaperLocalFixedStepData.antitone_of_upperBarrier_one` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveInitialKinkStep.lean:191` |
| `ShenWork.Paper1.PaperLocalFixedStepData.contDiff_three_of_old_pos` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WaveLocalStepPositivity.lean:50` |
| `ShenWork.Paper1.PaperLocalFixedStepData.contDiff_two` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:153` |
| `ShenWork.Paper1.PaperLocalFixedStepData.deriv_abs_le_mul_self_of_lowerBound` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLowerPinnedLogSlope.lean:143` |
| `ShenWork.Paper1.PaperLocalFixedStepData.deriv_abs_le_mul_self_of_lowerPinned` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLowerPinnedLogSlope.lean:184` |
| `ShenWork.Paper1.PaperLocalFixedStepData.deriv_abs_le_weighted_barrier` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:191` |
| `ShenWork.Paper1.PaperLocalFixedStepData.deriv_le` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:159` |
| `ShenWork.Paper1.PaperLocalFixedStepData.fixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:21` |
| `ShenWork.Paper1.PaperLocalFixedStepData.ge_positivePlateau` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePositiveSelfStepSchauder.lean:225` |
| `ShenWork.Paper1.PaperLocalFixedStepData.le_old_of_lowerPinned_old` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePinnedStepComparison.lean:340` |
| `ShenWork.Paper1.PaperLocalFixedStepData.lowerRaw_of_old_lowerRaw` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePinnedStepComparison.lean:390` |
| `ShenWork.Paper1.PaperLocalFixedStepData.mk` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:19` |
| `ShenWork.Paper1.PaperLocalFixedStepData.monotoneTrap_of_rest` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveNegativePinnedOrbit.lean:69` |
| `ShenWork.Paper1.PaperLocalFixedStepData.paperStepWeightedDerivCoeff` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:137` |
| `ShenWork.Paper1.PaperLocalFixedStepData.range` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:22` |
| `ShenWork.Paper1.PaperLocalFixedStepData.rest_of_lowerPinned_old` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePinnedStepRest.lean:10` |
| `ShenWork.Paper1.PaperLocalFixedStepData.sourceWeightedBound` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:23` |
| `ShenWork.Paper1.PaperLocalFixedStepData.step_op` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:147` |
| `ShenWork.Paper1.PaperLocalFixedStepData.strict_pos_of_old_pos` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WaveLocalStepPositivity.lean:11` |
| `ShenWork.Paper1.PaperLocalFixedStepData.toRotheStepFacts` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveNegativePinnedOrbit.lean:10` |
| `ShenWork.Paper1.PaperLocalFixedStepData.waveDerivative_deriv_data_of_old_differentiableAt` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WaveInitialKinkStep.lean:54` |
| `ShenWork.Paper1.PaperLocalFixedStepData.weightedDerivCoeff` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:165` |
| `ShenWork.Paper1.PaperLocalFixedStepData.weightedDerivCoeff_nonneg` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:171` |
| `ShenWork.Paper1.PaperLocalFixedStepRestData` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:233` |
| `ShenWork.Paper1.PaperLocalFixedStepRestData.anti` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:240` |
| `ShenWork.Paper1.PaperLocalFixedStepRestData.le_old` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WaveLocalStepConstruction.lean:239` |
| `ShenWork.Paper1.PaperLocalFixedStepRestData.mk` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:236` |
| `ShenWork.Paper1.PaperNegativePinnedStepState.old` | old — Previous iterate in the implicit step | `ShenWork/Paper1/WaveNegativePinnedOrbit.lean:60` |
| `ShenWork.Paper1.PaperStepAnalytic.R` | R — Real-valued source profile in the step data | `ShenWork/Paper1/WavePaperRotheProducer.lean:3905` |
| `ShenWork.Paper1.PaperStepAnalyticCore.R` | R — Real-valued source profile in the step data | `ShenWork/Paper1/WavePaperRotheProducer.lean:8337` |
| `ShenWork.Paper1.PaperStepFixedSourceCore` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8364` |
| `ShenWork.Paper1.PaperStepFixedSourceCore.R` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8372` |
| `ShenWork.Paper1.PaperStepFixedSourceCore.R_bound` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8376` |
| `ShenWork.Paper1.PaperStepFixedSourceCore.R_bound_const` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8375` |
| `ShenWork.Paper1.PaperStepFixedSourceCore.R_bound_eq` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8377` |
| `ShenWork.Paper1.PaperStepFixedSourceCore.R_cont` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8374` |
| `ShenWork.Paper1.PaperStepFixedSourceCore.W` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8381` |
| `ShenWork.Paper1.PaperStepFixedSourceCore.analyticCore` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8387` |
| `ShenWork.Paper1.PaperStepFixedSourceCore.mk` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8370` |
| `ShenWork.Paper1.PaperStepFixedSourceCore.source_eq` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8373` |
| `ShenWork.Paper1.PaperStepWaveDerivativeStructuralData.V2_bound` | V2 — Bound on the second derivative of the frozen elliptic profile | `ShenWork/Paper1/WavePaperRouteA.lean:1093` |
| `ShenWork.Paper1.PositiveUpperBarrierContactContradictions.interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/StatementAssembly.lean:188` |
| `ShenWork.Paper1.ProjectedCubeApproxData.residual_le` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper1/WaveG1Bridge.lean:57` |
| `ShenWork.Paper1.Theorem12Corrected` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper1/Theorem12Corrected.lean` |
| `ShenWork.Paper1.Theorem13Corrected` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper1/Theorem13Corrected.lean` |
| `ShenWork.Paper1.WholeLineCauchyBUCFixedPoint` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyBUCFixedPoint.lean` |
| `ShenWork.Paper1.WholeLinePhysicalMildSegment.isFixedPt` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLinePhysicalMildSegments.lean:126` |
| `ShenWork.Paper1.WholeLineWeightedRegularityChiNegFixedTimePlateauSeedNatural` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityChiNegFixedTimePlateauSeedNatural.lean` |
| `ShenWork.Paper1.WholeLineWeightedRegularityChiZeroFixedPointNatural` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityChiZeroFixedPointNatural.lean` |
| `ShenWork.Paper1.barrierSpeed_lt_of_correctedCStarStar_lt` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper1/Theorem12EnergyProducer.lean:25` |
| `ShenWork.Paper1.bddAbove_sqrt_mul_image_Ioc_of_fixed_step_bound` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularitySelfVolterraBdd.lean:36` |
| `ShenWork.Paper1.capWeight_mono_R` | R — Named operator, profile or radius parameter | `ShenWork/Paper1/Theorem12TentWeightFiniteness.lean:53` |
| `ShenWork.Paper1.capWeightedCoMovingFluxRawDQBUCHistory_apply_fixedWave_of_lt` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRawDQHistory.lean:321` |
| `ShenWork.Paper1.capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRawDQPDEOneStep.lean:618` |
| `ShenWork.Paper1.capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave_fixedProfile` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRawDQPDEOneStep.lean:812` |
| `ShenWork.Paper1.capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave_of_logDerivative_fixedProfile` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRawDQPDEOneStep.lean:1107` |
| `ShenWork.Paper1.capWeightedCoMovingReactionRawDQBUCHistory_apply_fixedWave_of_lt` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRawDQHistory.lean:339` |
| `ShenWork.Paper1.coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_and_integral_le_damped` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityDampedH0.lean:753` |
| `ShenWork.Paper1.coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_finiteHorizon` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGlobalH0.lean:67` |
| `ShenWork.Paper1.convexProfileResidual_le` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper1/CompactConvexProfileSchauder.lean:871` |
| `ShenWork.Paper1.eventually_coMovingPath_close_at_fixed_of_weightedL2_of_spatialModulus` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityChiZeroFixedPointNatural.lean:28` |
| `ShenWork.Paper1.eventually_leftHalfLine_ge_of_fixed_boundary_kpp` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityChiZeroKPPComparisonNatural.lean:70` |
| `ShenWork.Paper1.exists_bound_coMoving_mildFixedPoint_difference_fullWeightedL2_finiteHorizon` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityDampedH0.lean:849` |
| `ShenWork.Paper1.exists_capWeighted_coMoving_mildFixedPoint_differenceL2_le_damped` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityDampedH0.lean:671` |
| `ShenWork.Paper1.exists_capWeighted_mildFixedPoint_differenceL2_of_picard_uniform` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityH0Fatou.lean:11` |
| `ShenWork.Paper1.exists_chiPos_halfLine_round_buffer_width` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosHalfLineSuccessor.lean:292` |
| `ShenWork.Paper1.exists_chiPos_halfLine_round_targets` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosHalfLineTargets.lean:39` |
| `ShenWork.Paper1.exists_chiPos_rectangle_round_targets` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosRectangleTargets.lean:343` |
| `ShenWork.Paper1.exists_chiPos_supercritical_rectangle_round_targets` | round — One iteration of the ceiling and floor bounds | `ShenWork/Paper1/WholeLineChiPosSupercriticalRectangle.lean:489` |
| `ShenWork.Paper1.exists_common_fullWeighted_mildFixedPoint_wave_value_hypotheses_family` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityLateH1WindowNatural.lean:115` |
| `ShenWork.Paper1.exists_common_uniform_window_rawDQ_representatives_mildFixedPoint_wave_family` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityLateH1WindowNatural.lean:237` |
| `ShenWork.Paper1.exists_common_uniform_window_weightedPopulationX_data_mildFixedPoint_wave_family` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityLateH1WindowNatural.lean:519` |
| `ShenWork.Paper1.exists_uniform_capWeighted_mildFixedPoint_wave_value_rawDQ_hypotheses_finiteHorizon` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRawDQH0Wave.lean:21` |
| `ShenWork.Paper1.exists_uniform_fullWeighted_mildFixedPoint_wave_value_hypotheses_finiteHorizon` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGradientNatural.lean:25` |
| `ShenWork.Paper1.exists_uniform_target_rawDQ_representatives_mildFixedPoint_wave` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGradientNatural.lean:108` |
| `ShenWork.Paper1.exists_uniform_weightedGeneratorForcing_square_bound_mildFixedPoint_wave` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityForcingWindowNatural.lean:145` |
| `ShenWork.Paper1.exists_uniform_window_rawDQ_representatives_mildFixedPoint_wave` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGradientWindowBudget.lean:20` |
| `ShenWork.Paper1.exists_uniform_window_weightedPopulationX_data_mildFixedPoint_wave` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGradientWindowBudget.lean:301` |
| `ShenWork.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_below_clamp` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyBUCFixedPoint.lean:408` |
| `ShenWork.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_coMoving_time_sqrt_holder_positive_window` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityForcingTrajectory.lean:114` |
| `ShenWork.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_in_physical_strip` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyNonnegativity.lean:499` |
| `ShenWork.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_time_pointwise_sqrt_holder_positive_window` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityBUCTimeHolder.lean:315` |
| `ShenWork.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityBUCTimeHolder.lean:153` |
| `ShenWork.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_weighted_population_H1_trajectory_data` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityNaturalCoreProducer.lean:94` |
| `ShenWork.Paper1.farLeftL2CutoffResidual` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper1/WholeLineChiPosL2DeficitEnergy.lean:148` |
| `ShenWork.Paper1.farLeftL2CutoffResidual_abs_le` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper1/WholeLineChiPosL2DeficitEnergy.lean:198` |
| `ShenWork.Paper1.interval_constant_integral_fixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityChiZeroFixedPointNatural.lean:23` |
| `ShenWork.Paper1.localUniformApproxFixedPointSequence_of_cubeApproxData_brouwer` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/SchauderPrincipleAssembled.lean:72` |
| `ShenWork.Paper1.localUniformApproxFixedPointSequence_of_schauderProjectionData` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/SchauderPrincipleAssembled.lean:114` |
| `ShenWork.Paper1.localUniformFixedPoint_of_schauderProjectionData` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/SchauderPrincipleAssembled.lean:148` |
| `ShenWork.Paper1.maxSub_upperBarrier_ne_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/WaveRotheResidualClose.lean:164` |
| `ShenWork.Paper1.not_differentiableAt_deriv_upperBarrier_of_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/WaveSuperBarrier.lean:91` |
| `ShenWork.Paper1.not_differentiableAt_upperBarrier_of_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/Statements.lean:3791` |
| `ShenWork.Paper1.paper531CorrectedAFromBounds` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:1017` |
| `ShenWork.Paper1.paper531CorrectedBFromBounds` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:1023` |
| `ShenWork.Paper1.paper531_corrected_decay_factor_tendsto_zero` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12RootObstruction.lean:548` |
| `ShenWork.Paper1.paper5B2_abs_le_of_corrected_wave_one_lt_m_lt_two` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12MeanCoefficients.lean:442` |
| `ShenWork.Paper1.paper5ChemFluxDifference_expansion_corrected` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12MeanCoefficients.lean:243` |
| `ShenWork.Paper1.paper5CoefficientBounds_of_barrier_speed_corrected_wave` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12MeanCoefficients.lean:654` |
| `ShenWork.Paper1.paper5CoefficientBounds_of_corrected_wave` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12MeanCoefficients.lean:598` |
| `ShenWork.Paper1.paper5CoefficientBounds_of_monotone_corrected_wave` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12MeanCoefficients.lean:741` |
| `ShenWork.Paper1.paper5CorrectedCStarStar` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12ConcreteBudget.lean:124` |
| `ShenWork.Paper1.paper5CorrectedCStarStar.eq_1` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12ConcreteBudget.lean:124` |
| `ShenWork.Paper1.paper5CorrectedCStarStar_asymptotic` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12ConcreteBudget.lean:302` |
| `ShenWork.Paper1.paper5CorrectedCStarStar_asymptotic_of_chi_eq_zero` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12ConcreteBudget.lean:288` |
| `ShenWork.Paper1.paper5CorrectedCStarStar_asymptotic_of_chi_ne_zero` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12ConcreteBudget.lean:247` |
| `ShenWork.Paper1.paper5CorrectedCStarStar_barrier_le` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12ConcreteBudget.lean:235` |
| `ShenWork.Paper1.paper5CorrectedCStarStar_baseline_le` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12ConcreteBudget.lean:224` |
| `ShenWork.Paper1.paper5CorrectedCStarStar_cap_le` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12ConcreteBudget.lean:241` |
| `ShenWork.Paper1.paper5CorrectedCStarStar_le_cStarStarNeg` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Paper1Theorem12ChiNegUnconditional.lean:43` |
| `ShenWork.Paper1.paper5CorrectedCStarStar_remark_le` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12ConcreteBudget.lean:230` |
| `ShenWork.Paper1.paper5CorrectedCStarStar_value` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12ConcreteBudget.lean:216` |
| `ShenWork.Paper1.paper5CorrectedChemZeroCoefficient` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12MeanCoefficients.lean:272` |
| `ShenWork.Paper1.paper5CorrectedChemZeroCoefficient.eq_1` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12MeanCoefficients.lean:272` |
| `ShenWork.Paper1.paper5CorrectedChemZeroCoefficient_abs_le` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12MeanCoefficients.lean:279` |
| `ShenWork.Paper1.paper5CorrectedChemZeroCoefficient_time_modulus_le_windowConst` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/WholeLineWeightedRegularityForcingPowerHolderWindow.lean:563` |
| `ShenWork.Paper1.paper5CorrectedChemZeroTimeWindowConst` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/WholeLineWeightedRegularityForcingPowerHolderWindow.lean:537` |
| `ShenWork.Paper1.paper5CorrectedChemZeroTimeWindowConst_nonneg` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/WholeLineWeightedRegularityForcingPowerHolderWindow.lean:546` |
| `ShenWork.Paper1.paper5CorrectedEnergyRHS_le_resolved` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:1157` |
| `ShenWork.Paper1.paper5CorrectedHalfEnergy_deriv_le_corrected531` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:1169` |
| `ShenWork.Paper1.paper5CorrectedHalfEnergy_deriv_le_of_remainder` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:847` |
| `ShenWork.Paper1.paper5CorrectedJ2Coefficient` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:25` |
| `ShenWork.Paper1.paper5CorrectedJ2Coefficient_le` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:57` |
| `ShenWork.Paper1.paper5CorrectedJ4Density_le` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:145` |
| `ShenWork.Paper1.paper5CorrectedRemainderDensity` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:179` |
| `ShenWork.Paper1.paper5CorrectedRemainderDensity_eq_population_mul_lowerOrderSource` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/WholeLineWeightedRegularityRemainderNatural.lean:22` |
| `ShenWork.Paper1.paper5CorrectedRemainderDensity_integrable_of_population_H1_natural` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/WholeLineWeightedRegularityRemainderNatural.lean:33` |
| `ShenWork.Paper1.paper5CorrectedRemainderDensity_le` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:198` |
| `ShenWork.Paper1.paper5CorrectedRemainderIntegral_le` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:875` |
| `ShenWork.Paper1.paper5CorrectedRemainderIntegral_le_chi_zero` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/WholeLineWeightedRegularityChiZeroEnergyNatural.lean:20` |
| `ShenWork.Paper1.paper5CorrectedRemainderIntegral_le_chi_zero_sharp` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/WholeLineWeightedRegularityChiZeroSharpEnergyNatural.lean:45` |
| `ShenWork.Paper1.paper5CorrectedRemainderIntegral_le_of_resolver` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:1137` |
| `ShenWork.Paper1.paper5CorrectedResolverCapFactor` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:1042` |
| `ShenWork.Paper1.paper5CorrectedWeightedDensity_identity` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:759` |
| `ShenWork.Paper1.paper5CorrectedWeightedDensity_identity_of_classical` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:778` |
| `ShenWork.Paper1.paper5CorrectedWeightedTimeIntegral_eq` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:808` |
| `ShenWork.Paper1.paper5WeightedPerturbationEquation_corrected` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:643` |
| `ShenWork.Paper1.paper5WeightedPerturbationEquation_corrected_of_classical` | corrected — Section 5 weighted stability correction, including its speed and energy constants | `ShenWork/Paper1/Theorem12WeightedEnergy.lean:727` |
| `ShenWork.Paper1.paper5WeightedPopulationX_sq_integrable_mildFixedPoint_wave_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGradientNatural.lean:381` |
| `ShenWork.Paper1.paperFixedSourceMap` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:183` |
| `ShenWork.Paper1.paperFixedSourceMap_bound_of_localSourceBox` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8073` |
| `ShenWork.Paper1.paperFixedSourceMap_continuousOn_of_localBox` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalSourceSchauder.lean:124` |
| `ShenWork.Paper1.paperFixedSourceMap_continuous_of_localSourceBox` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:7800` |
| `ShenWork.Paper1.paperFixedSourceMap_exists_fixed_local_of_inWaveTrap_oldData` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePositiveLocalStep.lean:17` |
| `ShenWork.Paper1.paperFixedSourceMap_exists_fixed_local_of_oldData` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WaveLocalSourceSchauder.lean:165` |
| `ShenWork.Paper1.paperFixedSourceMap_holder_kernel` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:10543` |
| `ShenWork.Paper1.paperFixedSourceMap_holder_kernel_of_oldData` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePaperRotheProducer.lean:10205` |
| `ShenWork.Paper1.paperFixedSourceMap_tendsto_of_source_locallyUniform_localSourceBox` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:7919` |
| `ShenWork.Paper1.paperFixedSourceOldData_of_C1UniformTrap` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WaveNegativeSelfStepSchauder.lean:88` |
| `ShenWork.Paper1.paperFixedSourceOldData_of_positiveC1Trap` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePositiveSelfStepSchauder.lean:130` |
| `ShenWork.Paper1.paperFixedSource_truncated_ge_zero_local_of_inWaveTrap` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePositiveLocalStep.lean:113` |
| `ShenWork.Paper1.paperFixedSource_truncated_ge_zero_local_of_trap` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalSourceTrap.lean:130` |
| `ShenWork.Paper1.paperFixedSource_truncated_le_upperBarrier_local_of_inWaveTrap` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePositiveLocalStep.lean:174` |
| `ShenWork.Paper1.paperFixedSource_truncated_le_upperBarrier_local_of_trap` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalSourceTrap.lean:377` |
| `ShenWork.Paper1.paperFixedSource_truncation_inactive_local_of_inWaveTrap_super` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePositiveLocalStep.lean:240` |
| `ShenWork.Paper1.paperFixedSource_truncation_inactive_local_of_oldData` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WaveLocalSourceTrap.lean:442` |
| `ShenWork.Paper1.paperImplicitStepOp_truncated_of_green_fixed_source` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:3396` |
| `ShenWork.Paper1.paperImplicitStep_le_of_pinned_smooth_old` | old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePinnedStepComparison.lean:148` |
| `ShenWork.Paper1.paperLocalFixedStepData_exists_of_inWaveTrap_oldData_super` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WavePositiveLocalStep.lean:264` |
| `ShenWork.Paper1.paperLocalFixedStepData_exists_of_oldData` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper1/WaveLocalStepConstruction.lean:26` |
| `ShenWork.Paper1.paperLocalFixedStepData_exists_of_trap` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalStepConstruction.lean:100` |
| `ShenWork.Paper1.paperLocalHolderSourceBox_exists_fixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveLocalSourceSchauder.lean:147` |
| `ShenWork.Paper1.paperNegativePinned_fixed_stationary_of_selfStep` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WaveNegativeSelfStepClosedGraph.lean:223` |
| `ShenWork.Paper1.paperPositiveLocalFixedStepData_exists` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePositiveLocalStep.lean:337` |
| `ShenWork.Paper1.paperPositive_fixed_stationary_of_selfStep` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePositiveSelfStepClosedGraph.lean:179` |
| `ShenWork.Paper1.paperStepAnalyticCore_of_fixed_source` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WavePaperRotheProducer.lean:8345` |
| `ShenWork.Paper1.paperWaveOperator_eq_frozenWaveOperator_at_fixed_point` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/Statements.lean:3361` |
| `ShenWork.Paper1.paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityChiNegLeftEquilibriumNatural.lean:28` |
| `ShenWork.Paper1.paperWaveOperator_upperBarrier_interface_eq` | interface — Junction of the barrier branches | `ShenWork/Paper1/WavePaperRotheProducer.lean:11556` |
| `ShenWork.Paper1.paperWaveOperator_upperBarrier_interface_nonpos_neg` | interface — Junction of the barrier branches | `ShenWork/Paper1/WavePaperRotheProducer.lean:11572` |
| `ShenWork.Paper1.paperWaveOperator_upperBarrier_interface_nonpos_pos` | interface — Junction of the barrier branches | `ShenWork/Paper1/WavePaperSuperBarrierPos.lean:421` |
| `ShenWork.Paper1.positiveUpperBarrier_interfaceNoContact_of_profile_differentiable` | interface — Junction of the barrier branches | `ShenWork/Paper1/UpperBarrierContact.lean:62` |
| `ShenWork.Paper1.rawDQCrudeRadius_le_fixedStep_form` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRawDQCrudeCanonical.lean:49` |
| `ShenWork.Paper1.rawDQOneStep_bound_fixed_profile_of_norm_eq` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRawDQPDEOneStep.lean:82` |
| `ShenWork.Paper1.remark5SpeedCondition_of_correctedCStarStar_lt` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper1/Theorem12EnergyProducer.lean:18` |
| `ShenWork.Paper1.strictMonoOn_supercriticalEquilibriumResidual` | residual — Scalar equilibrium equation evaluated away from its root | `ShenWork/Paper1/WholeLineChiPosEquilibriumRootLocation.lean:17` |
| `ShenWork.Paper1.target_norm_bound_of_restart_henry_on_fixed_window` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRawDQTargetHenry.lean:32` |
| `ShenWork.Paper1.upperBarrier_contDiffAt_two_of_ne_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/WaveRotheResidualClose.lean:132` |
| `ShenWork.Paper1.upperBarrier_derivWithin_left_eq_zero_of_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/Statements.lean:3762` |
| `ShenWork.Paper1.upperBarrier_derivWithin_right_eq_exp_of_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/Statements.lean:3772` |
| `ShenWork.Paper1.upperBarrier_deriv_eq_zero_at_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/WaveSuperBarrier.lean:56` |
| `ShenWork.Paper1.upperBarrier_eq_M_at_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/WaveSuperBarrier.lean:50` |
| `ShenWork.Paper1.upperBarrier_eventuallyEq_const_left_of_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/Statements.lean:3740` |
| `ShenWork.Paper1.upperBarrier_eventuallyEq_exp_right_of_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/Statements.lean:3751` |
| `ShenWork.Paper1.upperBarrier_interfaceNoContact_of_profile_differentiable` | interface — Junction of the barrier branches | `ShenWork/Paper1/UpperBarrierContact.lean:40` |
| `ShenWork.Paper1.upperBarrier_interfaceNoContact_of_waveTrap` | interface — Junction of the barrier branches | `ShenWork/Paper1/WavePositiveStrictBarrier.lean:26` |
| `ShenWork.Paper1.upperBarrier_iteratedDeriv_two_eq_zero_at_interface` | interface — Junction of the barrier branches | `ShenWork/Paper1/WaveSuperBarrier.lean:144` |
| `ShenWork.Paper1.volterra_const_invSqrt_profile_bound_of_fixed_step_bound` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularitySelfVolterraBdd.lean:259` |
| `ShenWork.Paper1.volterra_one_add_invSqrt_profile_bound_of_fixed_step_bound` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityH1VolterraAuto.lean:62` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyBUCFixedPoint.lean:276` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint.congr_simp` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyBUCFixedPoint.lean:276` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPointCoMovingPath` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRestart.lean:774` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPointCoMovingPath_of_mem` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRestart.lean:787` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_apply_eq` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyBUCFixedPoint.lean:302` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_apply_eq_histories` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyNegativePDE.lean:1541` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_apply_eq_integrals` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyBUCFixedPoint.lean:320` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Icc` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyChiPosLongTimeBound.lean:649` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Ico` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyChiPosLongTimeBound.lean:513` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Icc` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineChiPosEquilibriumDescent.lean:651` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Ico` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineChiPosEquilibriumDescent.lean:507` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_restart_identity` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRestart.lean:798` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_restart_spatialDQ_identity` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityPositiveRestartDQ.lean:201` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGeneratorRestartWindowNatural.lean:139` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_capWeightedRawSpatialDQ_identity` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityWeightedRawDQRestart.lean:10` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_identity` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityPerturbationRestartRaw.lean:57` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_rawSpatialDQ_identity` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityPerturbationRestartRaw.lean:281` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_spatialDQ_identity` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityPerturbationRestartDQ.lean:64` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_dist_homogeneous_le` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyBUCFixedPoint.lean:354` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_eq_mildMap` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyBUCFixedPoint.lean:293` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_eq_original_mildMap_of_mem_Icc` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyNonnegativity.lean:519` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyLongTimeBound.lean:525` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Ico` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyLongTimeBound.lean:389` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_exp_floor_Icc` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyLongTimeFloor.lean:551` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_exp_floor_Ico` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyLongTimeFloor.lean:415` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_generator_time_continuousAt_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyTimeRegularity.lean:1039` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_initial` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyBUCFixedPoint.lean:340` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_isClassicalSolution` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyClassicalSolution.lean:43` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_isFixedPt` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyBUCFixedPoint.lean:285` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_joint_hasFDerivAt_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityBoundedDriftRestart.lean:351` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_localMomentNonnegativeEnergyData` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineChiLargeNonnegativeEnergyProducer.lean:609` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_localMomentTimeData` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineLocalMomentTimeProducer.lean:21` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_negative_pde` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyNegativePDE.lean:1883` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_nonnegative` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyNonnegativity.lean:463` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_nonnegative_Ico` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyNonnegativity.lean:346` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_physical_pde_hasDerivAt` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyTimeRegularity.lean:1167` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_pos_and_left_of_posAtBot` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGlobalStrictPositivityNatural.lean:759` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_positive_window_pointwise_data` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityNaturalPointwiseData.lean:388` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_positive_window_slice_data` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityNaturalPointwiseData.lean:145` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_restart_identity` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityRestart.lean:679` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_restrict_eq` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyCanonicalRestart.lean:241` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_right_generator_pde` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyPositivePDE.lean:1223` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_shift_eq` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyCanonicalRestart.lean:133` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_slice_Ctheta_explicit` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyHolderBootstrap.lean:490` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_slice_contDiff_two_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularitySlice.lean:399` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatialTranslate` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGradientGlobal.lean:246` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_deriv_Ceta` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyC1HolderBootstrap.lean:441` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_deriv_Ceta_window` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyC2Bootstrap.lean:619` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_deriv_bounded_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyFluxC1Bootstrap.lean:343` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_deriv_bounded_positive_window` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyC2Bootstrap.lean:783` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_deriv_jointContinuousAt_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityBoundedDriftRestart.lean:238` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_deriv_uniformContinuousAt_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityBoundedDriftRestart.lean:109` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_differentiableAt_at_negative` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyNonnegativity.lean:18` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyFluxHolderBootstrap.lean:445` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_second_bounded_positive_window` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityUnweightedSecondBound.lean:774` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_second_continuous_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularitySlice.lean:340` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_second_hasDerivAt_at_negative` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyNegativePDE.lean:1700` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_second_hasDerivAt_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyC2Bootstrap.lean:1843` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_spatial_second_time_continuousAt_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyTimeRegularity.lean:892` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_stable_ceiling_Icc` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyStableCeilingCanonical.lean:156` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_stable_ceiling_Ico` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyStableCeilingCanonical.lean:20` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_time_deriv_bounded_positive_window` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityUnweightedSecondBound.lean:908` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_time_hasDerivAt_at_negative` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyNegativePDE.lean:1587` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_time_hasDerivAt_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyTimeRegularity.lean:1091` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_time_hasDerivWithinAt_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyPositivePDE.lean:1145` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_weightedEnergy_data_chi_zero_natural` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityChiZeroCoreAssemblyNatural.lean:21` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_weightedEnergy_data_chi_zero_sharp_of_realized_window` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityChiZeroSharpEnergyNatural.lean:227` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_weightedEnergy_deriv_le_common_of_target_bound_natural` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityEnergyNatural.lean:19` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_weightedEnergy_differentiableAt_natural` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGlobalEnergyDifferentiableNatural.lean:19` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_weightedEnergy_regularHypotheses_natural` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityNaturalCoreProducer.lean:529` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_weightedEnergy_regularHypotheses_of_realized_window` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityNaturalCoreProducer.lean:433` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedPoint_weighted_generator_restart` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGeneratorRestartWindowNatural.lean:521` |
| `ShenWork.Paper1.wholeLineCauchyBUCMildFixedReference_zero_eq_data` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityActualL2History.lean:1621` |
| `ShenWork.Paper1.wholeLineCauchyFluxGradientOld_time_hasDerivWithinAt_positive` | old — Earlier history integral, complementary to the recent time window | `ShenWork/Paper1/WholeLineCauchyPositivePDE.lean:262` |
| `ShenWork.Paper1.wholeLineCauchyGlobalBUC_eq_fixedPoint_localTime` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGlobalRestart.lean:19` |
| `ShenWork.Paper1.wholeLineCauchyGlobalCoMovingR` | R — Co-moving elliptic profile minus one | `ShenWork/Paper1/WholeLineChiPosWeightedEntropyOrbit.lean:37` |
| `ShenWork.Paper1.wholeLineCauchyGlobalU_eq_fixedPoint_localTime` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGlobalRestart.lean:37` |
| `ShenWork.Paper1.wholeLineCauchyGlobal_coMoving_eq_fixedPointCoMoving_localTime` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityGlobalRestart.lean:56` |
| `ShenWork.Paper1.wholeLineCauchyGradientDuhamelBUC_restart_fixedPoint` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchySemigroupRestart.lean:473` |
| `ShenWork.Paper1.wholeLineCauchyGradientHistory_eq_old_add_recent` | old — Earlier history integral, complementary to the recent time window | `ShenWork/Paper1/WholeLineCauchyPositivePDE.lean:544` |
| `ShenWork.Paper1.wholeLineCauchyGradientOld_hasDerivWithinAt` | old — Earlier history integral, complementary to the recent time window | `ShenWork/Paper1/WholeLineCauchyPositivePDE.lean:80` |
| `ShenWork.Paper1.wholeLineCauchyGradientRecentAverage_tendsto_fixedPoint` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineCauchyTerminalAverages.lean:268` |
| `ShenWork.Paper1.wholeLineCauchyReactionValueOld_time_hasDerivWithinAt_positive` | old — Earlier history integral, complementary to the recent time window | `ShenWork/Paper1/WholeLineCauchyPositivePDE.lean:149` |
| `ShenWork.Paper1.wholeLineCauchyValueHistory_eq_old_add_recent` | old — Earlier history integral, complementary to the recent time window | `ShenWork/Paper1/WholeLineCauchyPositivePDE.lean:496` |
| `ShenWork.Paper1.wholeLineCauchyValueOld_hasDerivWithinAt` | old — Earlier history integral, complementary to the recent time window | `ShenWork/Paper1/WholeLineCauchyPositivePDE.lean:11` |
| `ShenWork.Paper1.wholeLineFixedPoint_restrict_eq_canonical` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLinePhysicalMildUniqueness.lean:600` |
| `ShenWork.Paper1.wholeLinePhysicalFixedPoint_exists_canonical_chart` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLinePhysicalMildUniqueness.lean:824` |
| `ShenWork.Paper1.wholeLinePhysicalFixedPoint_fluxSource_spatialC1_positive` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLinePhysicalMildUniqueness.lean:651` |
| `ShenWork.Paper1.wholeLinePhysicalFixedPoint_pos_and_left_of_posAtBot` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineChiPosPhysicalSegmentStrictPositivity.lean:20` |
| `ShenWork.Paper1.wholeLinePhysicalFixedPoint_shift_eq_of_fluxC1` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLinePhysicalMildUniqueness.lean:495` |
| `ShenWork.Paper1.wholeLinePhysicalOriginalMild_isFixedPt` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLinePhysicalMildUniqueness.lean:108` |
| `ShenWork.Paper1.wholeLineTranslatedProfileTrajectoryFrom_isFixedPt` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper1/WholeLineWeightedRegularityWaveTrajectory.lean:181` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.NeumannLinearDriftComparisonForRegularSolutions.perturb_residual_ge_at_interior_max` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormLinearDriftComparisonRegularDischarge.lean:746` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.NeumannLinearDriftComparisonForRegularSolutions.residual_driftExpDiff_shift_nonpos_of_interior` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormLinearDriftComparisonRegularDischarge.lean:396` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.NeumannLinearDriftComparisonForRegularSolutions.residual_eq_dt_dx_dxx` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormLinearDriftComparisonRegularDischarge.lean:255` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.NeumannLinearDriftComparisonForRegularSolutions.residual_perturb_shift_upper_bound_of_interior` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormLinearDriftComparisonRegularDischarge.lean:553` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.NeumannLinearDriftComparisonForRegularSolutions.residual_sub_eq_of_interior` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormLinearDriftComparisonRegularDischarge.lean:301` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.NeumannLinearDriftComparisonForRegularSolutions.residual_sub_nonpos_of_interior` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormLinearDriftComparisonRegularDischarge.lean:323` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.SquareHeatRestartCalculus.residual_eq` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormSquareHeatT0Restart.lean:29` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.neumannLinearDriftResidual` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormSquareHeatSubsolution.lean:97` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.neumannLinearDriftResidual.eq_1` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormSquareHeatSubsolution.lean:97` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.restarted_squareHeatBarrier_subsolution_residual_nonpos` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormSquareHeatT0Restart.lean:401` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.squareHeatResidualCore` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormSquareHeatSubsolution.lean:106` |
| `ShenWork.Paper2.BFormPositiveDatumNegPart.squareHeatResidualCore_nonpos_of_bounds` | residual — Equation defect or remainder estimated in the statement | `ShenWork/Paper2/IntervalBFormSquareHeatSubsolution.lean:110` |
| `ShenWork.Paper2.CorrectedTheorem_1_2` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/Statements.lean:1247` |
| `ShenWork.Paper2.GlueExtension.OverlapUniqueForPID` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainGlueExtension.lean:40` |
| `ShenWork.Paper2.GlueExtension.TimeShiftInitialTraceWorks` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainGlueExtension.lean:54` |
| `ShenWork.Paper2.GlueExtension.overlapUniqueForPID_of_l2EnergyMethod` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainGlueExtension.lean:306` |
| `ShenWork.Paper2.GlueExtension.restartAndGlueWorks_of_hypotheses` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainGlueExtension.lean:63` |
| `ShenWork.Paper2.GlueExtension.restartAndGlue_small_TZero` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainGlueExtension.lean:21` |
| `ShenWork.Paper2.GlueExtension.timeShiftInitialTraceWorks` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainGlueExtension.lean:218` |
| `ShenWork.Paper2.GlueExtension.timeShiftInitialTraceWorks.match_1_1` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainGlueExtension.lean:218` |
| `ShenWork.Paper2.IntervalDomainCorrectedProposition11` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedProposition11.lean` |
| `ShenWork.Paper2.IntervalDomainCorrectedProposition11.FiniteHorizonAlternativeForAllSolutions` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedProposition11.lean:29` |
| `ShenWork.Paper2.IntervalDomainCorrectedProposition11.correctedProposition_1_1_local_part_allExponents` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedProposition11.lean:97` |
| `ShenWork.Paper2.IntervalDomainCorrectedProposition11.not_finiteHorizonAlternativeForAllSolutions_of_positive_equilibrium` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedProposition11.lean:42` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.CorrectedLemma_2_1` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:81` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.CorrectedLemma_2_1_FractionalDifference` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:52` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.CorrectedLemma_2_1_NoSpectralGap` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:41` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.CorrectedLemma_2_1_WithSpectralGap` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:64` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.CorrectedLemma_2_2` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:107` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.CorrectedLemma_2_3` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:129` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.CorrectedLemma_2_4` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:144` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_1` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:89` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_2` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:123` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_3` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:139` |
| `ShenWork.Paper2.IntervalDomainCorrectedSemigroupLemmas.intervalDomain_CorrectedLemma_2_4` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:156` |
| `ShenWork.Paper2.IntervalDomainGlobalWellposed.boundedBefore_nonminimal_of_corrected_initial_approach` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainGlobalWellposed.lean:126` |
| `ShenWork.Paper2.IntervalDomainGlobalWellposed.nonminimal_supNorm_bound_of_corrected_initial_approach` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainGlobalWellposed.lean:80` |
| `ShenWork.Paper2.IntervalDomainGlueExtension` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainGlueExtension.lean` |
| `ShenWork.Paper2.IntervalDomainM.fixedHeatKernelBound` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalDomainMSlowLinfBound.lean:26` |
| `ShenWork.Paper2.IntervalDomainM.fixedHeatKernelBound_anti` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalDomainMSlowLinfBound.lean:35` |
| `ShenWork.Paper2.IntervalDomainM.fixedHeatKernelBound_nonneg` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalDomainMSlowLinfBound.lean:31` |
| `ShenWork.Paper2.IntervalDomainM.intervalNeumannFullKernel_abs_le_fixed` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalDomainMSlowLinfBound.lean:141` |
| `ShenWork.Paper2.IntervalDomainMContinuation.CorrectedProposition_1_1_intervalDomainM` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainMMaximalContinuationAlternative.lean:365` |
| `ShenWork.Paper2.IntervalDomainMContinuation.correctedProposition_1_1_intervalDomainM` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainMMaximalContinuationAlternative.lean:373` |
| `ShenWork.Paper2.IntervalDomainMPiecewiseClassical.continuousOn_prod_glue` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainMPiecewiseClassical.lean:59` |
| `ShenWork.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_criticalBranch_intervalDomainM` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainMTheorem12Headline.lean:69` |
| `ShenWork.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainMTheorem12Headline.lean:106` |
| `ShenWork.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_slowBranch_intervalDomainM` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainMTheorem12Headline.lean:46` |
| `ShenWork.Paper2.IntervalDomainMoserClosure.Theorem_1_1_intervalDomain_of_corrected_existence` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainMoserClosure.lean:739` |
| `ShenWork.Paper2.IntervalDomainPiecewiseGlue` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainPiecewiseGlue.lean` |
| `ShenWork.Paper2.IntervalDomainTheorem12SlowBranchClosure.correctedTheorem12_intervalDomainM_model` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem12SlowBranchClosure.lean:146` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedBoundedness` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedBoundedness.lean` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedBoundedness.CorrectedStrongLogisticCondition` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedBoundedness.lean:28` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedBoundedness.boundedBefore_of_correctedStrongLogistic_positive_chi` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedBoundedness.lean:48` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedContinuation` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedContinuation.lean` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedContinuation.globalSolution_of_correctedStrongLogistic_positive_chi` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedContinuation.lean:57` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedContinuation.reachableArbitrarilyLong_of_correctedStrongLogistic_positive_chi` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedContinuation.lean:23` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.CorrectedTheorem_1_3_OneDimensional` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedHeadline.lean:32` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.boundedGlobal_of_correctedStrongLogistic_positive_chi` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedHeadline.lean:78` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.classicalSolutionM_u_range_bddAbove` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedHeadline.lean:57` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedHeadline.lean:141` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.every_maximalContinuation_global_bounded_of_correctedStrongLogistic` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedHeadline.lean:101` |
| `ShenWork.Paper2.IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CorrectedHeadline.lean` |
| `ShenWork.Paper2.IntervalDomainTheorem13CriticalBootstrap.boundedBefore_critical_case_iv_corrected` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CriticalBootstrap.lean:748` |
| `ShenWork.Paper2.IntervalDomainTheorem13CriticalGlobalBoundedness.boundedGlobal_critical_case_iv_corrected` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13CriticalGlobalBoundedness.lean:201` |
| `ShenWork.Paper2.IntervalDomainTheorem13MinimalHypotheses.correctedStrongLogisticCondition_of_minimalLogisticCondition` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainTheorem13MinimalResidual.lean:88` |
| `ShenWork.Paper2.PiecewiseClassical.continuousOn_prod_glue` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainPiecewiseClassical.lean:59` |
| `ShenWork.Paper2.PiecewiseGlue.PiecewiseClassicalWorks` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainPiecewiseGlue.lean:13` |
| `ShenWork.Paper2.ResolverTimeFromJointUTData.coupledChemical_timeDeriv_continuousOn_fixed_x` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalResolverTimeFromJointUT.lean:469` |
| `ShenWork.Paper2.RestartExtension.RestartAndGlueWorks` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainRestartExtension.lean:16` |
| `ShenWork.Paper2.StrongPath.restartAndGlueWorks_ppid` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainTheorem11StrongPath.lean:173` |
| `ShenWork.Paper2.StrongPath.restartAndGlue_small_TZero_ppid` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalDomainTheorem11StrongPath.lean:155` |
| `ShenWork.Paper2.TruncatedGradientWindow.EqualStepGradientWindowChain.fixedG_eq_zero` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalTruncatedGradientWindowChain.lean:123` |
| `ShenWork.Paper2.TruncatedGradientWindow.IterGradOnWindow.glue_left` | glue — Pasting compatible functions or solutions across a join | `ShenWork/Paper2/IntervalTruncatedGradientWindow.lean:84` |
| `ShenWork.Paper2.TruncatedGradientWindow.affine_fixed_closes` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalTruncatedGradientWindow.lean:59` |
| `ShenWork.Paper2.TruncatedGradientWindow.truncWindowFixedG` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalTruncatedGradientWindow.lean:55` |
| `ShenWork.Paper2.TruncatedGradientWindow.truncWindowFixedG.eq_1` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalTruncatedGradientWindow.lean:55` |
| `ShenWork.Paper2.conjugateFixedOldHistory_hasDerivAt` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper2/IntervalConjugateSemigroupTimeDerivative.lean:236` |
| `ShenWork.Paper2.conjugateOldHessIntegrand` | old — Previous iterate in the implicit step | `ShenWork/Paper2/IntervalConjugateSemigroupTimeDerivative.lean:214` |
| `ShenWork.Paper2.conjugateOldValueIntegrand` | old — Previous iterate in the implicit step | `ShenWork/Paper2/IntervalConjugateSemigroupTimeDerivative.lean:210` |
| `ShenWork.Paper2.conjugateOldValueIntegrand_hasDerivAt_time` | old — Previous iterate in the implicit step | `ShenWork/Paper2/IntervalConjugateSemigroupTimeDerivative.lean:219` |
| `ShenWork.Paper2.fixedHess_intervalIntegrable` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalFullDuhamelTimeDerivativeHolder.lean:738` |
| `ShenWork.Paper2.fixedHess_intervalIntegrable._simp_1_3` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalFullDuhamelTimeDerivativeHolder.lean:738` |
| `ShenWork.Paper2.fixedOldHistory_hasDerivAt` | fixed — Fixed point, frozen source, prescribed step or parameter. old — Previous iterate in the implicit step | `ShenWork/Paper2/IntervalFullDuhamelTimeDerivativeHolder.lean:63` |
| `ShenWork.Paper2.fullSemigroup_fixedSource_jointContinuousOn` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalConjugateMildTimeContinuity.lean:50` |
| `ShenWork.Paper2.fullSemigroup_fixedSource_jointContinuousOnM` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalDomainMConjugateMildTimeContinuity.lean:54` |
| `ShenWork.Paper2.intervalConjugateDuhamel_fixedHistory_hasDerivAt_time` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalConjugateSemigroupTimeDerivative.lean:373` |
| `ShenWork.Paper2.intervalConjugateDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalConjugateMildJointTimeDerivativeInterior.lean:380` |
| `ShenWork.Paper2.intervalFullDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalConjugateMildJointTimeDerivativeInterior.lean:255` |
| `ShenWork.Paper2.intervalFullDuhamel_fixedHistory_secondDeriv_intervalIntegrable` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper2/IntervalConjugateMildJointTimeDerivativeInterior.lean:611` |
| `ShenWork.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.CorrectedLemma_A_2` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:172` |
| `ShenWork.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.CorrectedLemma_A_3` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:173` |
| `ShenWork.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.CorrectedLemma_A_4` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:174` |
| `ShenWork.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.intervalDomain_CorrectedLemma_A_2` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:176` |
| `ShenWork.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.intervalDomain_CorrectedLemma_A_3` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:179` |
| `ShenWork.Paper3.IntervalDomainCorrectedAppendixSemigroupLemmas.intervalDomain_CorrectedLemma_A_4` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper2/IntervalDomainCorrectedSemigroupLemmas.lean:182` |
| `ShenWork.Paper3.IntervalDomainPersistenceGeneralMPart1Corrected` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainPersistenceGeneralMPart1Corrected.lean` |
| `ShenWork.Paper3.IntervalDomainSectorialCorrectedObstruction` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainSectorialCorrectedObstruction.lean` |
| `ShenWork.Paper3.IntervalDomainTheorem21CorrectedPersistence` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainTheorem21CorrectedHeadline.lean` |
| `ShenWork.Paper3.Theorem_2_1_corrected` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainTheorem21CorrectedHeadline.lean:21` |
| `ShenWork.Paper3.Theorem_2_1_corrected_intervalDomainM` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainTheorem21CorrectedHeadline.lean:28` |
| `ShenWork.Paper3.Theorem_2_1_part1_corrected` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainPersistencePart1StatementObstruction.lean:23` |
| `ShenWork.Paper3.Theorem_2_1_part1_corrected_intervalDomainM` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainPersistenceGeneralMPart1Corrected.lean:120` |
| `ShenWork.Paper3.abs_rpow_sub_fixed_le` | fixed — Fixed point, frozen source, prescribed step or parameter | `ShenWork/Paper3/IntervalDomainMinimalPowerDifference.lean:68` |
| `ShenWork.Paper3.correctedObstruction_constant_global` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainSectorialCorrectedObstruction.lean:88` |
| `ShenWork.Paper3.correctedObstruction_constant_trace` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainSectorialCorrectedObstruction.lean:100` |
| `ShenWork.Paper3.correctedObstruction_linearlyStable` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainSectorialCorrectedObstruction.lean:66` |
| `ShenWork.Paper3.correctedObstruction_linearlyStable_wrong_vStar` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainSectorialCorrectedObstruction.lean:77` |
| `ShenWork.Paper3.correctedObstruction_minimal_equilibrium` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainSectorialCorrectedObstruction.lean:239` |
| `ShenWork.Paper3.correctedObstruction_minimal_linearlyStable` | corrected — Distinguishes a corrected paper statement, constant or obstruction from the printed formula | `ShenWork/Paper3/IntervalDomainSectorialCorrectedObstruction.lean:230` |
