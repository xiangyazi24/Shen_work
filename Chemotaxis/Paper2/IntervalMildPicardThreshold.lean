/-
  Chemotaxis/Paper2/IntervalMildPicardThreshold.lean

  **Threshold-uniform Picard existence time** (Q2 / hQuant core).

  `intervalMildSolution_exists_picard` (IntervalMildPicard.lean) chooses
  the Picard horizon `T₀` PER DATUM: the contraction target is
  `min 1 (inf u₀)`, because the crude mild-formulation positivity
  argument needs the Duhamel correction `A·√T + B·T` to stay below
  `inf u₀`.  Hence the horizon degenerates as `inf u₀ → 0` and no
  uniform δ(M) is obtained.

  This file re-runs the same construction with the quantifiers REORDERED:
  on the threshold class `{u₀ : |u₀| ≤ M_in, c ≤ u₀}` the constants
  `A(M), B(M)` and the contraction target `min 1 c` are datum-free, so
  ONE horizon `δ = δ(p, M_in, c) > 0` works for every datum in the
  class.  Output: `MildExistenceData p u₀` (hence
  `GradientMildSolutionData p u₀` via `gradientMildSolutionData_of_data`)
  with `D.T = δ`.

  The construction body is the proof of
  `intervalMildSolution_exists_picard` verbatim, with:
  * the datum bound `B` replaced by the class bound `M_in`
    (ball radius `M = 2·max M_in 1`);
  * `c_u₀ = sInf (range u₀)` replaced by the class threshold `c`
    (`hLift_lower` from `c ≤ u₀`, `hc_le_M` from `c ≤ u₀ x₀ ≤ M/2`);
  * the horizon `T₀` chosen ONCE before the datum is introduced.

  The file-private measurability lemmas of IntervalMildPicard.lean are
  copied verbatim (they are `private`, hence not importable).

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalMildPicard
import Chemotaxis.PDE.Interval.IntervalSemigroupUniform

open Chemotaxis.PDE
open Chemotaxis.Paper2

open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.IntervalChemFluxLipschitz
open Chemotaxis.IntervalMildPicard

noncomputable section

namespace Chemotaxis.IntervalMildPicardThreshold

/-! ## File-private measurability lemmas (verbatim copies)

These are `private` in IntervalMildPicard.lean and therefore not
importable; they are reproduced verbatim. -/

private theorem logisticLifted_joint_measurable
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

private theorem logisticLifted_time_cutoff_measurable
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ} {T : ℝ}
    (hum : HasJointMeasurability u) :
    Measurable
      (fun q : ℝ × ℝ =>
        if 0 < q.1 ∧ q.1 ≤ T then logisticLifted p (u q.1) q.2 else 0) := by
  have hsource : Measurable (fun q : ℝ × ℝ => logisticLifted p (u q.1) q.2) :=
    logisticLifted_joint_measurable hum
  refine Measurable.ite ?_ hsource measurable_const
  have htime :
      MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ T} := by
    exact (isOpen_Ioi.preimage continuous_fst).measurableSet.inter
      (isClosed_Iic.preimage continuous_fst).measurableSet
  exact htime

private theorem intervalDomainLift_measurable_of_continuous
    {f : intervalDomainPoint → ℝ} (hf : Continuous f) :
    Measurable (intervalDomainLift f) := by
  have hcont_on : ContinuousOn (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift f) = f := by
      ext ⟨x, hx⟩
      change intervalDomainLift f x = f ⟨x, hx⟩
      rw [intervalDomainLift, dif_pos hx]
    rw [heq]
    exact hf
  have hpiece :
      (Set.Icc (0 : ℝ) 1).piecewise (intervalDomainLift f) (fun _ : ℝ => 0) =
        intervalDomainLift f := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      simp [intervalDomainLift, hx]
  rw [← hpiece]
  exact ContinuousOn.measurable_piecewise hcont_on continuousOn_const measurableSet_Icc

private theorem intervalNeumannFullKernel_joint_measurable :
    Measurable (fun q : (ℝ × ℝ) × ℝ =>
      intervalNeumannFullKernel q.1.1 q.1.2 q.2) := by
  open Chemotaxis.IntervalNeumannFullKernel in
  set g : ℤ → (ℝ × ℝ) × ℝ → ℝ :=
    fun k q =>
      heatKernel q.1.1 (q.1.2 - q.2 + 2 * (k : ℝ)) +
        heatKernel q.1.1 (q.1.2 + q.2 + 2 * (k : ℝ)) with hg_def
  have hg_meas : ∀ k, Measurable (g k) := by
    intro k
    change Measurable (fun q : (ℝ × ℝ) × ℝ =>
      heatKernel q.1.1 (q.1.2 - q.2 + 2 * (k : ℝ)) +
        heatKernel q.1.1 (q.1.2 + q.2 + 2 * (k : ℝ)))
    unfold heatKernel
    fun_prop
  have hg_sum : ∀ q : (ℝ × ℝ) × ℝ, Summable (fun k : ℤ => g k q) := by
    intro q
    rcases lt_or_ge 0 q.1.1 with ht | ht
    · exact (latticeGaussianSummable ht (q.1.2 - q.2)).add
        (latticeGaussianSummable ht (q.1.2 + q.2))
    · have hzero : (fun k : ℤ => g k q) = fun _ : ℤ => (0 : ℝ) := by
        funext k
        simp [hg_def, Chemotaxis.IntervalNeumannFullKernel.heatKernel_of_nonpos ht]
      rw [hzero]
      exact summable_zero
  have hmeas := Chemotaxis.IntervalNeumannFullKernel.measurable_tsum_int_of_summable
    hg_meas hg_sum
  have hfun :
      (fun q : (ℝ × ℝ) × ℝ => intervalNeumannFullKernel q.1.1 q.1.2 q.2) =
        fun q : (ℝ × ℝ) × ℝ => ∑' k : ℤ, g k q := by
    funext q
    rfl
  rw [hfun]
  exact hmeas

private theorem intervalFullSemigroupOperator_joint_measurable
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun q : ℝ × ℝ => intervalFullSemigroupOperator q.1 f q.2) := by
  have hprod : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      intervalNeumannFullKernel q.1.1 q.1.2 q.2 * f q.2) :=
    intervalNeumannFullKernel_joint_measurable.mul (hf.comp measurable_snd)
  have hstrong : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
      intervalNeumannFullKernel q.1.1 q.1.2 q.2 * f q.2) :=
    hprod.stronglyMeasurable
  have hI : StronglyMeasurable (fun q : ℝ × ℝ =>
      ∫ y, intervalNeumannFullKernel q.1 q.2 y * f y ∂ intervalMeasure 1) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right'
      (ν := intervalMeasure 1) hstrong
  simpa [intervalFullSemigroupOperator] using hI.measurable

private theorem variable_interval_integral_measurable
    {G : (ℝ × ℝ) × ℝ → ℝ} (hG : Measurable G) :
    Measurable (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.1, G (q, s)) := by
  set A : Set ((ℝ × ℝ) × ℝ) := {r | 0 < r.2 ∧ r.2 ≤ r.1.1}
  set B : Set ((ℝ × ℝ) × ℝ) := {r | r.1.1 < r.2 ∧ r.2 ≤ 0}
  have hA : MeasurableSet A := by
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hB : MeasurableSet B := by
    exact (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  set IA : ℝ × ℝ → ℝ := fun q =>
    ∫ s : ℝ, A.indicator G (q, s) ∂volume
  set IB : ℝ × ℝ → ℝ := fun q =>
    ∫ s : ℝ, B.indicator G (q, s) ∂volume
  have hIA : Measurable IA := by
    have hstrong : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ => A.indicator G r) :=
      (hG.indicator hA).stronglyMeasurable
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
      (ν := volume) hstrong).measurable
  have hIB : Measurable IB := by
    have hstrong : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ => B.indicator G r) :=
      (hG.indicator hB).stronglyMeasurable
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
      (ν := volume) hstrong).measurable
  have h_eq :
      (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.1, G (q, s)) =
        fun q : ℝ × ℝ => if 0 ≤ q.1 then IA q else -IB q := by
    funext q
    by_cases ht : 0 ≤ q.1
    · simp only [if_pos ht]
      rw [intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr
    · simp only [if_neg ht]
      have hqle : q.1 ≤ 0 := (not_le.mp ht).le
      rw [intervalIntegral.integral_of_ge hqle,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr
  rw [h_eq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
    hIA hIB.neg

private theorem intervalFullSemigroupOperator_s_param_joint_measurable
    {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun r : (ℝ × ℝ) × ℝ =>
      intervalFullSemigroupOperator (r.1.1 - r.2) (F r.2) r.1.2) := by
  have hprod : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      intervalNeumannFullKernel (q.1.1.1 - q.1.2) q.1.1.2 q.2 * F q.1.2 q.2) := by
    have hK : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        intervalNeumannFullKernel (q.1.1.1 - q.1.2) q.1.1.2 q.2) :=
      intervalNeumannFullKernel_joint_measurable.comp
        (((measurable_fst.fst.fst.sub measurable_fst.snd).prodMk measurable_fst.fst.snd).prodMk
          measurable_snd)
    have hsrc : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ => F q.1.2 q.2) :=
      hF.comp (measurable_fst.snd.prodMk measurable_snd)
    exact hK.mul hsrc
  have hI : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ =>
      ∫ y, intervalNeumannFullKernel (r.1.1 - r.2) r.1.2 y * F r.2 y
        ∂ intervalMeasure 1) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right'
      (ν := intervalMeasure 1) hprod.stronglyMeasurable
  simpa [intervalFullSemigroupOperator] using hI.measurable

private theorem chemFluxLifted_bound_of_ball
    (p : CM2Params) {M : ℝ} (hM_nonneg : 0 ≤ M)
    {w : intervalDomainPoint → ℝ}
    (hw_bound : ∀ x, |w x| ≤ M)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_cont : Continuous w) :
    ∀ y : ℝ,
      |chemFluxLifted p w y| ≤
        M * (Real.sqrt (∑' k : ℕ,
          (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
            (2 * (p.ν * M ^ p.γ))) := by
  intro y
  set C_RG := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
    (2 * (p.ν * M ^ p.γ))
  have hC_RG_nn : 0 ≤ C_RG :=
    mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM_nonneg _)))
  unfold chemFluxLifted
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · have hcont_on : ContinuousOn (intervalDomainLift w) (Set.Icc (0 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift w) = w := by
        ext ⟨x, hx⟩
        simp [Set.domRestrict, intervalDomainLift, hx]
      rw [this]
      exact hw_cont
    have hlb : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ intervalDomainLift w x := by
      intro x hx
      simp only [intervalDomainLift, dif_pos hx]
      exact hw_nonneg ⟨x, hx⟩
    have hub : ∀ x ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift w x ≤ M := by
      intro x hx
      simp only [intervalDomainLift, dif_pos hx]
      exact (abs_le.mp (hw_bound ⟨x, hx⟩)).2
    have hgrad : |Chemotaxis.Paper2.resolverGradReal p w y| ≤ C_RG := by
      simpa [C_RG] using
        Chemotaxis.IntervalResolverWeakBounds.resolverGrad_sup_le_of_bounded
          p hcont_on hlb hub hy
    have hlift : |intervalDomainLift w y| ≤ M := by
      simp only [intervalDomainLift, dif_pos hy]
      exact hw_bound ⟨y, hy⟩
    open Chemotaxis.PDE Chemotaxis.IntervalResolverGradientTransfer
        Chemotaxis.IntervalResolverWeakBounds Chemotaxis.Paper2
        Chemotaxis.IntervalNeumannFullKernel Chemotaxis.IntervalResolverPositivity in
    have hR_nonneg_pt : 0 ≤ intervalNeumannResolverR p w ⟨y, hy⟩ := by
      have hcont_src : Continuous
          (fun x : intervalDomainPoint ↦ p.ν * (w x) ^ p.γ) :=
        continuous_const.mul (hw_cont.rpow_const (fun x ↦ Or.inr p.hγ.le))
      set clip : ℝ → intervalDomainPoint := fun x ↦
        ⟨max 0 (min x 1), le_max_left 0 _,
          max_le (by norm_num) (min_le_right x 1)⟩
      have hclip_cont : Continuous clip :=
        Continuous.subtype_mk
          (continuous_const.max (continuous_id.min continuous_const)) _
      set f : ℝ → ℝ :=
        (fun x : intervalDomainPoint ↦ p.ν * (w x) ^ p.γ) ∘ clip
      have hf_cont : Continuous f := hcont_src.comp hclip_cont
      have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦
        mul_nonneg p.hν.le (Real.rpow_nonneg (hw_nonneg _) _)
      have hf_coeff : ∀ k, cosineCoeffs f k =
          (intervalNeumannResolverSourceCoeff p w k).re := by
        intro k
        have hsrc_eq :
            (intervalNeumannResolverSourceCoeff p w k).re =
            cosineCoeffs (fun x ↦ p.ν * intervalDomainLift w x ^ p.γ) k := by
          simp [cosineCoeffs, intervalNeumannResolverSourceCoeff,
            Complex.ofReal_re]
        rw [hsrc_eq]
        exact cosineCoeffs_congr_on_Icc (fun x hx ↦ by
          simp only [f, Function.comp, clip]
          have hclip_eq : max 0 (min x 1) = x := by
            rw [min_eq_left hx.2, max_eq_right hx.1]
          simp only [hclip_eq, intervalDomainLift,
            dif_pos (Set.mem_Icc.mpr hx)]) k
      have hâ : Summable (fun k ↦ (cosineCoeffs f k) ^ 2) := by
        have h := resolverSourceCoeff_re_sq_summable_of_continuousOn p hcont_on
        simp only [intervalNeumannResolverSourceCoeff_zero, sub_zero] at h
        exact h.congr (fun k ↦ by rw [hf_coeff])
      exact intervalNeumannResolverR_nonneg_of_nonneg_source
        hf_cont hf_nonneg hf_coeff hâ ⟨y, hy⟩
    have hR_lift_eq :
        intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p w) y =
          Chemotaxis.PDE.intervalNeumannResolverR p w ⟨y, hy⟩ := by
      simp [intervalDomainLift, hy]
    have hden_ge_one :
        1 ≤ (1 + intervalDomainLift
          (Chemotaxis.PDE.intervalNeumannResolverR p w) y) ^ p.β := by
      rw [hR_lift_eq]
      exact Real.one_le_rpow (by linarith [hR_nonneg_pt]) p.hβ
    calc
      |intervalDomainLift w y * Chemotaxis.Paper2.resolverGradReal p w y /
          (1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p w) y) ^ p.β|
          = |intervalDomainLift w y * Chemotaxis.Paper2.resolverGradReal p w y| /
            |(1 + intervalDomainLift (Chemotaxis.PDE.intervalNeumannResolverR p w) y) ^ p.β| :=
            abs_div _ _
      _ ≤ |intervalDomainLift w y * Chemotaxis.Paper2.resolverGradReal p w y| / 1 := by
          apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos
          rwa [abs_of_nonneg (le_of_lt (Real.rpow_pos_of_pos
            (by rw [hR_lift_eq]; linarith [hR_nonneg_pt]) p.β))]
      _ = |intervalDomainLift w y * Chemotaxis.Paper2.resolverGradReal p w y| := by
          rw [div_one]
      _ ≤ |intervalDomainLift w y| * |Chemotaxis.Paper2.resolverGradReal p w y| :=
          le_of_eq (abs_mul _ _)
      _ ≤ M * C_RG := by
          exact mul_le_mul hlift hgrad (abs_nonneg _) hM_nonneg
      _ = M * (Real.sqrt (∑' k : ℕ,
            (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
              (2 * (p.ν * M ^ p.γ))) := by
          rfl
  · simp only [intervalDomainLift, dif_neg hy, zero_mul, zero_div, abs_zero]
    exact mul_nonneg hM_nonneg hC_RG_nn

/-! ## The threshold-uniform existence theorem -/

/-! ## Gradient mild solution data at the uniform horizon -/

/-! ## Initial approach for any packaged mild solution (G5 + O(√t) corrections)

This discharges the `hInitialApproach` component of the per-datum
frontier interfaces (`PerDatumSpectralFrontier`,
`IntervalDomainGradientMildHalfStep*FrontierCoreLocalData`,
`PicardRestartFrontier`) for every continuous positive datum: it holds
GENERICALLY for any `GradientMildSolutionData`, with no reference to
how the data was constructed. -/

/-- Clamp a real to the unit-interval subtype. -/
def unitClip (y : ℝ) : intervalDomainPoint :=
  ⟨max 0 (min y 1), le_max_left 0 _,
    max_le (by norm_num) (min_le_right y 1)⟩

theorem unitClip_continuous :
    Continuous fun y : ℝ => unitClip y := by
  unfold unitClip
  exact Continuous.subtype_mk
    (continuous_const.max (continuous_id.min continuous_const)) _

theorem unitClip_of_mem {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    unitClip y = ⟨y, hy⟩ := by
  apply Subtype.ext
  simp only [unitClip]
  rw [min_eq_left hy.2, max_eq_right hy.1]

/-- **Initial approach of the gradient mild map, generically.**  For ANY
packaged mild solution `D : GradientMildSolutionData p u₀` with
continuous datum, `Φ(u₀, D.u)(t, ·) → u₀` uniformly as `t → 0⁺`:

* the semigroup part converges uniformly by G5
  (`intervalFullSemigroup_tendstoUniformlyOn`, applied to the clipped
  continuous extension of `u₀`, which agrees with the lift on `[0,1]`);
* the Duhamel corrections are `≤ A·√t + B·t` with constants depending
  only on `D.M`, by the universal Duhamel bounds instantiated at the
  horizon `t` itself. -/
theorem gradientMildSolutionData_initialApproach (p : CM2Params)
    {u₀ : intervalDomainPoint → ℝ} (hu₀_cont : Continuous u₀)
    (D : GradientMildSolutionData p u₀) :
    ∀ ε, 0 < ε → ∃ δ > 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint,
        |intervalGradientDuhamelMap p u₀ D.u t x - u₀ x| < ε := by
  intro ε hε
  -- Constants from the ball radius D.M.
  set M := D.M with hMdef
  have hM : 0 < M := D.hM
  set C_L_val := M * (p.a + p.b * M ^ p.α) with hCLval
  have hC_L_val_nn : (0 : ℝ) ≤ C_L_val :=
    mul_nonneg hM.le (add_nonneg p.ha
      (mul_nonneg p.hb (Real.rpow_nonneg hM.le _)))
  set C_RG := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
    (2 * (p.ν * M ^ p.γ)) with hCRG
  have hC_RG_nn : (0 : ℝ) ≤ C_RG :=
    mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM.le _)))
  set C_Q_unif := M * C_RG with hCQunif
  have hC_Q_unif_nn : (0 : ℝ) ≤ C_Q_unif := mul_nonneg hM.le hC_RG_nn
  set C_grad := Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
    with hCgrad
  have hC_grad_nn : (0 : ℝ) ≤ C_grad :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  set A_corr := 2 * |p.χ₀| * C_grad * C_Q_unif with hAcorr
  set B_corr := C_L_val with hBcorr
  have hA_nn : (0 : ℝ) ≤ A_corr := by positivity
  have hB_nn : (0 : ℝ) ≤ B_corr := hC_L_val_nn
  -- δ₂: correction horizon with A√t + Bt < ε/2.
  obtain ⟨δ₂, hδ₂, hδ₂small⟩ :=
    exists_small_contraction_time_target hA_nn hB_nn
      (show (0:ℝ) < ε / 2 by linarith)
  -- δ₁: G5 horizon for the clipped extension.
  set f : ℝ → ℝ := fun y => u₀ (unitClip y) with hfdef
  have hf_cont : Continuous f := hu₀_cont.comp unitClip_continuous
  have hG5 :=
    Chemotaxis.IntervalSemigroupUniform.intervalFullSemigroup_tendstoUniformlyOn
      f hf_cont
  rw [Metric.tendstoUniformlyOn_iff] at hG5
  have hev := hG5 (ε / 2) (by linarith)
  rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨δ₁, hδ₁mem, hδ₁sub⟩ := hev
  have hδ₁ : 0 < δ₁ := hδ₁mem
  -- The combined horizon.
  refine ⟨min (min δ₁ δ₂) D.T, lt_min (lt_min hδ₁ hδ₂) D.hT, ?_⟩
  intro t ht htδ x
  have htδ₁ : t < δ₁ := lt_of_lt_of_le htδ ((min_le_left _ _).trans (min_le_left _ _))
  have htδ₂ : t < δ₂ := lt_of_lt_of_le htδ ((min_le_left _ _).trans (min_le_right _ _))
  have htT : t ≤ D.T := le_of_lt (lt_of_lt_of_le htδ (min_le_right _ _))
  -- Semigroup part: S(t)(lift u₀) = S(t)f on the subtype, and G5 bounds it.
  have hlift_eq_f : ∀ y ∈ Set.Icc (0:ℝ) 1, intervalDomainLift u₀ y = f y := by
    intro y hy
    simp only [intervalDomainLift, dif_pos hy, hfdef, unitClip_of_mem hy]
  have hSg_eq : intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
      = intervalFullSemigroupOperator t f x.1 := by
    unfold intervalFullSemigroupOperator
    apply MeasureTheory.integral_congr_ae
    have : ∀ᵐ y ∂(Chemotaxis.IntervalDomain.intervalMeasure 1),
        y ∈ Set.Icc (0:ℝ) 1 := by
      simp only [Chemotaxis.IntervalDomain.intervalMeasure,
        Chemotaxis.IntervalDomain.intervalSet]
      exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun y hy => hy)
    filter_upwards [this] with y hy
    rw [hlift_eq_f y hy]
  have hSg_close : |intervalFullSemigroupOperator t
      (intervalDomainLift u₀) x.1 - u₀ x| < ε / 2 := by
    rw [hSg_eq]
    have hfx : f x.1 = u₀ x := by
      simp only [hfdef, unitClip_of_mem x.2]
    have hdist := hδ₁sub ⟨ht, htδ₁⟩ x.1 x.2
    rw [Real.dist_eq] at hdist
    calc |intervalFullSemigroupOperator t f x.1 - u₀ x|
        = |f x.1 - intervalFullSemigroupOperator t f x.1| := by
          rw [hfx, abs_sub_comm]
      _ < ε / 2 := hdist
  -- Correction part: extended sources bounded for ALL (s, y).
  set r_val : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ D.T then logisticLifted p (D.u s) y else 0 with hrval
  have hr_val_bound : ∀ s y, |r_val s y| ≤ C_L_val := by
    intro s y; simp only [hrval]
    split_ifs with h
    · exact Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
        p hM (fun z => D.hbound s h.1 h.2 z) y
    · simp only [abs_zero]; exact hC_L_val_nn
  set r_grad : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ D.T then chemFluxLifted p (D.u s) y else 0 with hrgrad
  have hr_grad_bound : ∀ s y, |r_grad s y| ≤ C_Q_unif := by
    intro s y; simp only [hrgrad]
    split_ifs with h
    · simpa [C_Q_unif, C_RG] using
        chemFluxLifted_bound_of_ball p hM.le
          (D.hbound s h.1 h.2) (D.hnonneg s h.1 h.2)
          (D.hcont s h.1 h.2) y
    · simp only [abs_zero]; exact hC_Q_unif_nn
  have hval_eq : (∫ s in (0:ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (D.u s)) x.1)
      = ∫ s in (0:ℝ)..t,
        intervalFullSemigroupOperator (t - s) (r_val s) x.1 := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    simp only [hrval, if_pos (And.intro hs.1 (hs.2.trans htT))]
  have hgrad_eq : (∫ s in (0:ℝ)..t,
        deriv (fun z => intervalFullSemigroupOperator (t - s)
          (chemFluxLifted p (D.u s)) z) x.1)
      = ∫ s in (0:ℝ)..t,
        deriv (fun z => intervalFullSemigroupOperator (t - s)
          (r_grad s) z) x.1 := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    simp only [hrgrad, if_pos (And.intro hs.1 (hs.2.trans htT))]
  -- Universal bounds at the horizon t itself.
  have hterm3 : |(∫ s in (0:ℝ)..t,
      intervalFullSemigroupOperator (t - s)
        (logisticLifted p (D.u s)) x.1)| ≤ t * C_L_val := by
    rw [hval_eq]
    exact Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_sup_bound_universal
      ht le_rfl hC_L_val_nn hr_val_bound x.1
  have hterm2 : |(-p.χ₀) * (∫ s in (0:ℝ)..t,
      deriv (fun z => intervalFullSemigroupOperator (t - s)
        (chemFluxLifted p (D.u s)) z) x.1)|
      ≤ |p.χ₀| * (C_grad * (2 * Real.sqrt t) * C_Q_unif) := by
    rw [abs_mul, abs_neg]
    gcongr
    rw [hgrad_eq]
    exact Chemotaxis.IntervalDuhamelIntegrability.gradDuhamel_sup_bound_universal
      ht le_rfl hC_Q_unif_nn hr_grad_bound x.1
  -- The corrections are at most A√t + Bt < ε/2.
  have hcorr : |(-p.χ₀) * (∫ s in (0:ℝ)..t,
        deriv (fun z => intervalFullSemigroupOperator (t - s)
          (chemFluxLifted p (D.u s)) z) x.1)
      + (∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) x.1)| < ε / 2 := by
    have hsqrt_le : Real.sqrt t ≤ Real.sqrt δ₂ := Real.sqrt_le_sqrt htδ₂.le
    have hAB : A_corr * Real.sqrt t + B_corr * t
        ≤ A_corr * Real.sqrt δ₂ + B_corr * δ₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hsqrt_le hA_nn)
        (mul_le_mul_of_nonneg_left htδ₂.le hB_nn)
    calc |(-p.χ₀) * (∫ s in (0:ℝ)..t,
          deriv (fun z => intervalFullSemigroupOperator (t - s)
            (chemFluxLifted p (D.u s)) z) x.1)
        + (∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s)
            (logisticLifted p (D.u s)) x.1)|
        ≤ |(-p.χ₀) * (∫ s in (0:ℝ)..t,
            deriv (fun z => intervalFullSemigroupOperator (t - s)
              (chemFluxLifted p (D.u s)) z) x.1)|
          + |(∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) x.1)| := abs_add_le _ _
      _ ≤ |p.χ₀| * (C_grad * (2 * Real.sqrt t) * C_Q_unif)
          + t * C_L_val := add_le_add hterm2 hterm3
      _ = A_corr * Real.sqrt t + B_corr * t := by
          simp only [hAcorr, hBcorr]; ring
      _ ≤ A_corr * Real.sqrt δ₂ + B_corr * δ₂ := hAB
      _ < ε / 2 := hδ₂small
  -- Assemble.
  unfold intervalGradientDuhamelMap
  have habs := abs_add_le
    (intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1 - u₀ x)
    ((-p.χ₀) * (∫ s in (0:ℝ)..t,
        deriv (fun z => intervalFullSemigroupOperator (t - s)
          (chemFluxLifted p (D.u s)) z) x.1)
      + (∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) x.1))
  calc |intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
        + (-p.χ₀) * (∫ s in (0:ℝ)..t,
            deriv (fun z => intervalFullSemigroupOperator (t - s)
              (chemFluxLifted p (D.u s)) z) x.1)
        + (∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s)
            (logisticLifted p (D.u s)) x.1) - u₀ x|
      = |(intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1 - u₀ x)
        + ((-p.χ₀) * (∫ s in (0:ℝ)..t,
            deriv (fun z => intervalFullSemigroupOperator (t - s)
              (chemFluxLifted p (D.u s)) z) x.1)
          + (∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) x.1))| := by congr 1; ring
    _ ≤ |intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1 - u₀ x|
        + |(-p.χ₀) * (∫ s in (0:ℝ)..t,
            deriv (fun z => intervalFullSemigroupOperator (t - s)
              (chemFluxLifted p (D.u s)) z) x.1)
          + (∫ s in (0:ℝ)..t, intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) x.1)| := habs
    _ < ε / 2 + ε / 2 := add_lt_add hSg_close hcorr
    _ = ε := by ring

/-! ## Public re-exports of the file-private measurability lemmas

The cone-invariance development (IntervalMildPicardCone) needs these; the
originals are `private` in IntervalMildPicard.lean (and re-copied privately
above), so we expose public wrappers here. -/

/-- Joint measurability of the lifted logistic source (public). -/
theorem logisticLifted_joint_measurable_prime
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ}
    (hum : HasJointMeasurability u) :
    Measurable (fun q : ℝ × ℝ => logisticLifted p (u q.1) q.2) :=
  logisticLifted_joint_measurable hum

/-- Joint measurability of the time-cutoff lifted logistic source
(public). -/
theorem logisticLifted_time_cutoff_measurable_prime
    {p : CM2Params} {u : ℝ → intervalDomainPoint → ℝ} {T : ℝ}
    (hum : HasJointMeasurability u) :
    Measurable
      (fun q : ℝ × ℝ =>
        if 0 < q.1 ∧ q.1 ≤ T then logisticLifted p (u q.1) q.2 else 0) :=
  logisticLifted_time_cutoff_measurable hum

/-- Measurability of the lift of a continuous function (public). -/
theorem intervalDomainLift_measurable_of_continuous_prime
    {f : intervalDomainPoint → ℝ} (hf : Continuous f) :
    Measurable (intervalDomainLift f) :=
  intervalDomainLift_measurable_of_continuous hf

/-- Joint measurability of the propagator applied to a fixed measurable
input (public). -/
theorem intervalFullSemigroupOperator_joint_measurable_prime
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun q : ℝ × ℝ => intervalFullSemigroupOperator q.1 f q.2) :=
  intervalFullSemigroupOperator_joint_measurable hf

/-- Measurability of a variable-endpoint interval integral of a jointly
measurable integrand (public). -/
theorem variable_interval_integral_measurable_prime
    {G : (ℝ × ℝ) × ℝ → ℝ} (hG : Measurable G) :
    Measurable (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.1, G (q, s)) :=
  variable_interval_integral_measurable hG

/-- Joint measurability of the s-parameterised propagator of a jointly
measurable source family (public). -/
theorem intervalFullSemigroupOperator_s_param_joint_measurable_prime
    {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun r : (ℝ × ℝ) × ℝ =>
      intervalFullSemigroupOperator (r.1.1 - r.2) (F r.2) r.1.2) :=
  intervalFullSemigroupOperator_s_param_joint_measurable hF

end Chemotaxis.IntervalMildPicardThreshold
