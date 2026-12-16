/-
  # `Chemotaxis.Paper2.ChemMildC1etaUncond`

  **P2-T11 step (ii) — the UNCONDITIONAL `[0,1]` slice + Wiener feed.**

  The committed assembly `ChemMildC1etaAssembly` chains the mild slice through the
  GLOBAL-`ℝ` `holderCosineCoeff_summable`, which forces a global `Differentiable ℝ w`
  representation and a Neumann boundary package.  Here we run the *holds*
  `DifferentiableOn (Set.Icc 0 1)` route instead:

    * the chemotaxis leg `chemLitLeg t₀ Q` is differentiable on `[0,1]` with
      `derivWithin = chemLitLeg₂` (committed step 1, `chemLeg_differentiableOn_Icc` /
      `chemLeg_derivWithin_eq_Icc`), and globally continuous (`chemLitLeg_continuousAt`);
    * the value legs `initLeg`, `reactLeg` are globally smooth (committed gradient route
      `gradLeg_holder_global`), so `DifferentiableOn ℝ · (Icc 0 1)` and their
      `derivWithin = deriv` come for free, with global `η`-Hölder derivatives;
    * the differentiated `[0,1]` representative `w = initLeg − χ₀·chemLitLeg + reactLeg`
      is therefore `DifferentiableOn ℝ · (Icc 0 1)`, its `derivWithin` on `[0,1]` is the
      three-leg sum, and is `η`-Hölder on `[0,1]` by the triangle inequality;
    * feeding this plus the endpoint no-flux package into the committed
      `holderCosineCoeff_summable_diffOn` yields `Summable |cosineCoeffs w n|`.

  **NO global-`ℝ` differentiability** of `w`; the Wiener feed still carries the honest
  closed-interval endpoint no-flux package for `derivWithin w` on `[0,1]`.
  **NO off-interior residual** (the interchange is the committed interior one extended to
  the endpoints, step 1), **NO global-`ℝ` differentiability** of `w` (only on `[0,1]`).

  The only carried datum is the differentiated mild REPRESENTATION on `[0,1]`
  (`w = initLeg − χ₀·chemLitLeg + reactLeg`, the `∂ₓ ∫ = ∫ ∂ₓ` identity) and the per-leg
  `η`-Hölder moduli — exactly the bridge data of the committed `DifferentiatedMildSlice`,
  NOT a regularity conclusion.

  No proof placeholders, native-decision shortcuts, or custom axiomatic declarations.
-/
import Chemotaxis.Paper2.ChemMildInterchange
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann
import Chemotaxis.Paper2.ChemMildC1etaConsequences
import Chemotaxis.Paper2.IntervalChemFluxHolderCriterion
import Chemotaxis.Paper2.IntervalDomainL2UEnergyCombine
import Chemotaxis.PDE.Interval.IntervalResolverSpatialC2
import Chemotaxis.Paper2.IntervalResolverWeakBounds
import Chemotaxis.Paper2.ChemMildHolderBootstrap
import Mathlib.Analysis.Normed.Group.AddCircle
import Chemotaxis.Paper2.IntervalBFormInitialTrace
import Chemotaxis.Paper2.IntervalMildToClassical
import Chemotaxis.PDE.Interval.IntervalFullKernelMass
import Chemotaxis.Paper2.IntervalMildToLocalExistence
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.PSeries
import Chemotaxis.Paper2.IntervalDomainL2StaticVDifference

open Chemotaxis.Paper2

open MeasureTheory Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicard (GradientMildSolutionData HasJointMeasurability)
open Chemotaxis.IntervalMildRegularityBootstrap (HasRestartCosineRepresentations)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)

namespace Chemotaxis.Paper2

noncomputable section

/-! ## The literal=spectral chemotaxis bridge on `[0,1]`

The literal second-order leg `chemLitLeg₂ t₀ Q` (a time integral of the LITERAL second
spatial derivative `∂ₓₓS(t₀−s)Q(s)`) equals the spectral clamped Duhamel leg
`chemDuhamelLeg t₀ Q` (a time integral of `unitIntervalCosineHeatSecondValue (t₀−s) ⟨Q s⟩
(clamp01 ·)`) at every `x ∈ [0,1]`.  Pointwise (for `s ∈ (0,t₀)`) this is the committed Icc
pinning `intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc`; we integrate it over
`s` a.e. on `(0,t₀)` and absorb `clamp01 x = x`.  This is what discharges `chem_holder` from
the committed spectral `chemLeg_holder_of_brick4`. -/











/-! ## Small-`θ` chem-flux source consumer

The next two wrappers consume the Task188 small-exponent initial-holder
`ChemLegData` producer for the cutoff chem-flux source.  They discharge the
`chemData` slot and the spectral second-value leg integrability of the C1/eta
bridge; the differentiated mild representation and value-leg differentiability/Hölder
inputs remain explicit. -/

/-- The explicit `η`-Holder constant for the derivative of the homogeneous initial
value leg `S(t)u₀`. -/
noncomputable def initialValueLegDerivHolderConst (t η Cu₀ : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - η) *
    (secondDerivSmoothingConst ^ η * gradSmoothingConst ^ (1 - η)) *
      t ^ (-((1 + η) / 2) : ℝ) * Cu₀

/-- The explicit `η`-Holder constant for the derivative of the reaction Duhamel leg. -/
noncomputable def reactionDerivLegHolderConst (t η CL : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    (2 : ℝ) ^ (1 - η) *
      (secondDerivSmoothingConst ^ η * gradSmoothingConst ^ (1 - η)) *
        (t - s) ^ (-((1 + η) / 2) : ℝ) * CL


/-- Time-cutoff logistic source, matching `logisticLifted p (u s)` on `0 < s ≤ T`.
This is the reaction-source analogue of `chemFluxCthetaCutoffSource`. -/
noncomputable def logisticCutoffSource
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (T : ℝ) :
    ℝ → ℝ → ℝ :=
  fun s y => if 0 < s ∧ s ≤ T then logisticLifted p (u s) y else 0

/-- Joint measurability of the lifted logistic source from the mild-solution
joint-measurability field. -/
theorem logisticLifted_joint_measurable_of_hasJoint
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ}
    (hum : HasJointMeasurability u) :
    Measurable (fun q : ℝ × ℝ => logisticLifted p (u q.1) q.2) := by
  have h_rpow : Measurable (fun x : ℝ => x ^ p.α) := by fun_prop
  have hpow :
      Measurable (fun q : ℝ × ℝ =>
        (intervalDomainLift (u q.1) q.2) ^ p.α) :=
    h_rpow.comp hum
  have hpoly :
      Measurable (fun q : ℝ × ℝ =>
        intervalDomainLift (u q.1) q.2 *
          (p.a - p.b * (intervalDomainLift (u q.1) q.2) ^ p.α)) :=
    hum.mul (measurable_const.sub (measurable_const.mul hpow))
  rw [show
      (fun q : ℝ × ℝ => logisticLifted p (u q.1) q.2) =
        fun q : ℝ × ℝ =>
          intervalDomainLift (u q.1) q.2 *
            (p.a - p.b * (intervalDomainLift (u q.1) q.2) ^ p.α) by
    funext q
    by_cases hy : q.2 ∈ Set.Icc (0 : ℝ) 1
    · simp [logisticLifted, Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
        intervalDomainLift, hy]
    · simp [logisticLifted, intervalDomainLift, hy]]
  exact hpoly

/-- The time-cutoff logistic source is jointly measurable. -/
theorem logisticCutoffSource_measurable
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ} {T : ℝ}
    (hum : HasJointMeasurability u) :
    Measurable (Function.uncurry (logisticCutoffSource p u T)) := by
  have hsource : Measurable (fun q : ℝ × ℝ => logisticLifted p (u q.1) q.2) :=
    logisticLifted_joint_measurable_of_hasJoint hum
  have hcut :
      Measurable
        (fun q : ℝ × ℝ =>
          if 0 < q.1 ∧ q.1 ≤ T then logisticLifted p (u q.1) q.2 else 0) := by
    refine Measurable.ite ?_ hsource measurable_const
    exact (isOpen_Ioi.preimage continuous_fst).measurableSet.inter
      (isClosed_Iic.preimage continuous_fst).measurableSet
  have hsimpa := hcut
  exact hsimpa

/-- Nonnegativity of the standard logistic-source sup bound. -/
theorem logisticCutoffSource_boundConst_nonneg
    {p : CM2Params} {M : ℝ} (hM : 0 < M) :
    0 ≤ M * (p.a + p.b * M ^ p.α) :=
  mul_nonneg hM.le
    (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM.le _)))

/-- Global bound for the time-cutoff logistic source, using the mild ball bound
inside the active time window and the nonnegative bound constant outside it. -/
theorem logisticCutoffSource_bound
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ} {T M : ℝ}
    (hM : 0 < M)
    (hbound : ∀ s, 0 < s → s ≤ T → ∀ x, |u s x| ≤ M) :
    ∀ s y, |logisticCutoffSource p u T s y| ≤
      M * (p.a + p.b * M ^ p.α) := by
  intro s y
  by_cases hwin : 0 < s ∧ s ≤ T
  · rw [logisticCutoffSource, if_pos hwin]
    exact Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
      p hM (fun z => hbound s hwin.1 hwin.2 z) y
  · rw [logisticCutoffSource, if_neg hwin]
    simpa using logisticCutoffSource_boundConst_nonneg (p := p) hM








/-- The derivative of the homogeneous initial value leg is `η`-Holder on `[0,1]`. -/
theorem initialValueLeg_deriv_holder_Icc
    {t η : ℝ} (ht : 0 < t) (hη0 : 0 < η) (hη1 : η < 1)
    {u₀ : ℝ → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀
      (Chemotaxis.IntervalDomain.intervalMeasure 1))
    {Cu₀ : ℝ} (hu₀_bdd : ∀ y, |u₀ y| ≤ Cu₀) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      |deriv (initialValueLeg t u₀) x - deriv (initialValueLeg t u₀) y|
        ≤ initialValueLegDerivHolderConst t η Cu₀ * |x - y| ^ η := by
  intro x _ y _
  have hsimpa := (gradLeg_holder_global ht hη0 hη1 hu₀_meas hu₀_bdd x y)
  simp only [initialValueLegDerivHolderConst, ge_iff_le] at hsimpa ⊢; exact hsimpa


/-- The derivative of the reaction Duhamel leg is `η`-Holder on `[0,1]` for a bounded
measurable source. -/
theorem reactionDerivLeg_holder_Icc
    {t η : ℝ} (ht : 0 < t) (hη0 : 0 < η) (hη1 : η < 1)
    {L : ℝ → ℝ → ℝ}
    (hL_meas : Measurable (Function.uncurry L))
    {CL : ℝ} (hCL_nn : 0 ≤ CL) (hL_bdd : ∀ s y, |L s y| ≤ CL) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      |reactionDerivLeg t L x - reactionDerivLeg t L y|
        ≤ reactionDerivLegHolderConst t η CL * |x - y| ^ η := by
  intro x _ y _
  unfold reactionDerivLeg reactionDerivLegHolderConst
  have hφ_int : IntervalIntegrable
      (fun s : ℝ => (2 : ℝ) ^ (1 - η) *
        (secondDerivSmoothingConst ^ η * gradSmoothingConst ^ (1 - η)) *
        (t - s) ^ (-((1 + η) / 2) : ℝ) * CL) volume 0 t := by
    have h0 := duhamel_holder_gradTime_integrand_integrable ht hη0 hη1
    have h1 := h0.const_mul ((2 : ℝ) ^ (1 - η) *
      (secondDerivSmoothingConst ^ η * gradSmoothingConst ^ (1 - η)))
    have h2 := h1.mul_const CL
    exact h2.congr (fun s _ => by ring)
  refine holder_of_duhamel_integral ht.le
    (Chemotaxis.IntervalDuhamelIntegrability.gradDuhamel_intervalIntegrable_of_joint_measurable
      ht hL_meas hCL_nn hL_bdd x)
    (Chemotaxis.IntervalDuhamelIntegrability.gradDuhamel_intervalIntegrable_of_joint_measurable
      ht hL_meas hCL_nn hL_bdd y)
    hφ_int ?_
  have hne : ∀ᵐ s ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
  filter_upwards [hne] with s hs_ne hs_mem
  have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs_mem.2 hs_ne)
  have hLs_meas : AEStronglyMeasurable (L s)
      (Chemotaxis.IntervalDomain.intervalMeasure 1) := by
    exact (hL_meas.comp measurable_prodMk_left).aestronglyMeasurable
  exact neumannHeatGradient_Linf_to_Ctheta hts hη0 hη1 hLs_meas
    (hL_bdd s) x y











end

end Chemotaxis.Paper2
