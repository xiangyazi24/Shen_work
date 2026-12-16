import Chemotaxis.Paper2.IntervalBFormSquareHeatT0RestartDerivativeData
import Chemotaxis.PDE.Interval.IntervalFullKernelRegularity
import Chemotaxis.Paper2.IntervalNegativePartWeakEnergy
import Chemotaxis.Paper2.IntervalChiNegCloseBaseSeed
import Chemotaxis.PDE.Interval.IntervalSemigroupC1ApproxIdentity

open Chemotaxis.PDE
open Chemotaxis.FullKernelCosineExpansion

open Filter Topology Set MeasureTheory
open scoped BigOperators Topology

noncomputable section

namespace Chemotaxis.Paper2.IntervalMatchedDivergenceBarrierAtoms

open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)

private theorem gradientMajorant_summable
    {K δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ =>
      ((n : ℝ) * Real.pi) *
        Real.exp (-δ * ((n : ℝ) * Real.pi) ^ 2) * |K|) := by
  have hr : 0 < δ * Real.pi ^ 2 := mul_pos hδ (sq_pos_of_pos Real.pi_pos)
  have hbase := (Real.summable_pow_mul_exp_neg_nat_mul 1 hr).mul_left
    (Real.pi * |K|)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · simp [hn0]
    · exact le_self_pow₀ (Nat.one_le_cast.2 hn0) (by norm_num)
  have hexp : Real.exp (-δ * ((n : ℝ) * Real.pi) ^ 2) ≤
      Real.exp (-(δ * Real.pi ^ 2) * (n : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hδπ : 0 ≤ δ * Real.pi ^ 2 := hr.le
    rw [show -δ * ((n : ℝ) * Real.pi) ^ 2 =
      -(δ * Real.pi ^ 2) * (n : ℝ) ^ 2 by ring]
    nlinarith
  calc
    (n : ℝ) * Real.pi * Real.exp (-δ * ((n : ℝ) * Real.pi) ^ 2) * |K|
        ≤ (n : ℝ) * Real.pi *
            Real.exp (-(δ * Real.pi ^ 2) * (n : ℝ)) * |K| := by
          gcongr
    _ = Real.pi * |K| *
        ((n : ℝ) ^ 1 * Real.exp (-(δ * Real.pi ^ 2) * (n : ℝ))) := by
          ring

theorem cosineHeatGradientValue_continuousOn_Ici
    {f : ℝ → ℝ} {K δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ n, |cosineCoeffs f n| ≤ K) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        unitIntervalCosineHeatGradientValue p.1 (cosineCoeffs f) p.2)
      (Set.Ici δ ×ˢ Set.univ) := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg (cosineCoeffs f 0)) (hK 0)
  have hterm : ∀ n : ℕ, Continuous (fun p : ℝ × ℝ =>
      unitIntervalCosineHeatGradientPointWeight p.1 p.2 n *
        cosineCoeffs f n) := by
    intro n
    change Continuous (fun p : ℝ × ℝ =>
      Real.exp (-p.1 * unitIntervalCosineEigenvalue n) *
        (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * p.2)) *
          cosineCoeffs f n)
    fun_prop
  apply continuousOn_tsum
    (fun n => (hterm n).continuousOn)
    (gradientMajorant_summable (K := K) hδ)
  intro n p hp
  rw [Real.norm_eq_abs, abs_mul]
  have ht : δ ≤ p.1 := hp.1
  have hlam : 0 ≤ unitIntervalCosineEigenvalue n := by
    dsimp [unitIntervalCosineEigenvalue]
    positivity
  have hexp : Real.exp (-p.1 * unitIntervalCosineEigenvalue n) ≤
      Real.exp (-δ * unitIntervalCosineEigenvalue n) := by
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hweight :
      |unitIntervalCosineHeatGradientPointWeight p.1 p.2 n| ≤
        (n : ℝ) * Real.pi *
          Real.exp (-δ * ((n : ℝ) * Real.pi) ^ 2) := by
    rw [unitIntervalCosineHeatGradientPointWeight, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _), abs_mul, abs_neg,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos Real.pi_pos]
    calc
      Real.exp (-p.1 * unitIntervalCosineEigenvalue n) *
          ((n : ℝ) * Real.pi * |Real.sin ((n : ℝ) * Real.pi * p.2)|)
          ≤ Real.exp (-δ * unitIntervalCosineEigenvalue n) *
              ((n : ℝ) * Real.pi * 1) := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = (n : ℝ) * Real.pi *
          Real.exp (-δ * ((n : ℝ) * Real.pi) ^ 2) := by
            dsimp [unitIntervalCosineEigenvalue]
            ring
  calc
    |unitIntervalCosineHeatGradientPointWeight p.1 p.2 n| *
        |cosineCoeffs f n|
      ≤ ((n : ℝ) * Real.pi *
          Real.exp (-δ * ((n : ℝ) * Real.pi) ^ 2)) * K :=
        mul_le_mul hweight (hK n) (abs_nonneg _) (by positivity)
    _ ≤ (n : ℝ) * Real.pi *
          Real.exp (-δ * ((n : ℝ) * Real.pi) ^ 2) * |K| := by
        rw [abs_of_nonneg hK0]

def barrierSpaceDerivRep (M : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-M * t) *
    (2 * unitIntervalCosineHeatValue t (cosineCoeffs f) x *
      unitIntervalCosineHeatGradientValue t (cosineCoeffs f) x)

def barrierTimeDerivRep (M : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-M * t) *
    (-M * unitIntervalCosineHeatValue t (cosineCoeffs f) x ^ 2 +
      2 * unitIntervalCosineHeatValue t (cosineCoeffs f) x *
        Chemotaxis.IntervalDomainRegularityBootstrap.unitIntervalCosineHeatSecondValue
          t (cosineCoeffs f) x)

theorem barrierSpaceDerivRep_continuousOn_Ici
    {M : ℝ} {f : ℝ → ℝ} {K δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ n, |cosineCoeffs f n| ≤ K) :
    ContinuousOn (fun p : ℝ × ℝ => barrierSpaceDerivRep M f p.1 p.2)
      (Set.Ici δ ×ˢ Set.univ) := by
  have hsub : Set.Ici δ ×ˢ (Set.univ : Set ℝ) ⊆
      Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    intro p hp
    exact ⟨hδ.trans_le hp.1, Set.mem_univ _⟩
  have hval : ContinuousOn
      (fun p : ℝ × ℝ =>
        unitIntervalCosineHeatValue p.1 (cosineCoeffs f) p.2)
      (Set.Ici δ ×ˢ Set.univ) :=
    (Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatValue_continuousOn_Ioi_prod
      hK).mono hsub
  have hgrad := cosineHeatGradientValue_continuousOn_Ici hδ hK
  have hexp : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-M * p.1))
      (Set.Ici δ ×ˢ Set.univ) := by fun_prop
  exact hexp.mul (continuousOn_const.mul hval |>.mul hgrad)

theorem barrierTimeDerivRep_continuousOn_Ioi
    {M : ℝ} {f : ℝ → ℝ} {K : ℝ}
    (hK : ∀ n, |cosineCoeffs f n| ≤ K) :
    ContinuousOn (fun p : ℝ × ℝ => barrierTimeDerivRep M f p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hval :=
    Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatValue_continuousOn_Ioi_prod
      hK
  have hsecond :=
    Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatSecondValue_continuousOn_Ioi_prod
      hK
  have hexp : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-M * p.1))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by fun_prop
  have h1 : ContinuousOn (fun p : ℝ × ℝ =>
      -M * unitIntervalCosineHeatValue p.1 (cosineCoeffs f) p.2 ^ 2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (hval.pow 2).const_mul (-M)
  have h2 : ContinuousOn (fun p : ℝ × ℝ =>
      2 * unitIntervalCosineHeatValue p.1 (cosineCoeffs f) p.2 *
        Chemotaxis.IntervalDomainRegularityBootstrap.unitIntervalCosineHeatSecondValue
          p.1 (cosineCoeffs f) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (hval.const_mul (2 : ℝ)).mul hsecond
  exact hexp.mul (h1.add h2)

open Chemotaxis.FullKernelCosineExpansion
  (intervalFullSemigroupOperator_eq_cosineHeatValue_of_continuous) in
theorem semigroup_space_hasDerivAt_gradientValue
    {t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => intervalFullSemigroupOperator t f y)
      (unitIntervalCosineHeatGradientValue t (cosineCoeffs f) x) x := by
  have hC2 :=
    intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
      ht hf hK
  have hbase := (hC2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).hasDerivAt
  have hderiv : deriv (fun y : ℝ => intervalFullSemigroupOperator t f y) x =
      unitIntervalCosineHeatGradientValue t (cosineCoeffs f) x := by
    rcases eq_or_lt_of_le hx.1 with hx0 | hx0
    · subst x
      rw [Chemotaxis.IntervalSemigroupNeumann.intervalFullSemigroupOperator_neumann_at_zero
        ht hf hK,
        Chemotaxis.IntervalFullKernelRegularity.unitIntervalCosineHeatGradientValue_eq_zero_at_zero]
    · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
      · subst x
        rw [Chemotaxis.IntervalSemigroupNeumann.intervalFullSemigroupOperator_neumann_at_one
          ht hf hK,
          IntervalFullKernelRegularity.unitIntervalCosineHeatGradientValue_eq_zero_at_one]
      · have hEqOn : Set.EqOn
            (fun y : ℝ => intervalFullSemigroupOperator t f y)
            (fun y : ℝ => unitIntervalCosineHeatValue t (cosineCoeffs f) y)
            (Set.Ioo (0 : ℝ) 1) := by
          intro y hy
          exact
            intervalFullSemigroupOperator_eq_cosineHeatValue_of_continuous
              ht hf hy
        have hev := Filter.eventuallyEq_of_mem
          (isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩) hEqOn
        rw [hev.deriv_eq]
        exact unitIntervalCosineHeatValue_deriv_of_l2 ht
          Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineReciprocalEigenvalueTerm_summable
            hl2
  simpa [hderiv] using hbase

theorem squareHeatBarrier_space_hasDerivAt_rep
    {M t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun y : ℝ =>
        Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier M f t y)
      (barrierSpaceDerivRep M f t x) x := by
  have hS := semigroup_space_hasDerivAt_gradientValue ht hf hK hl2 hx
  have hsq := hS.mul hS
  have h := hsq.const_mul (Real.exp (-M * t))
  have hSval :=
    Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
      ht hf hK hx
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp [Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier, pow_two]
  · (try simp [barrierSpaceDerivRep, hSval])
    ring

theorem squareHeatBarrier_time_hasDerivAt_rep
    {M t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ =>
        Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier M f r x)
      (barrierTimeDerivRep M f t x) t := by
  have hcos :=
    Chemotaxis.IntervalDuhamelClosedC2.unitIntervalCosineHeatValue_hasDerivAt_time
      (r := t) (x := x) ht hK
  have hS : HasDerivAt
      (fun r : ℝ => intervalFullSemigroupOperator r f x)
      (Chemotaxis.IntervalDomainRegularityBootstrap.unitIntervalCosineHeatSecondValue
        t (cosineCoeffs f) x) t := by
    refine hcos.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact
      Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
        hr hf hK hx
  have hinner : HasDerivAt (fun r : ℝ => -M * r) (-M) t := by
    refine ((hasDerivAt_id t).const_mul (-M)).congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-M * r))
      (Real.exp (-M * t) * (-M)) t := by
    exact (Real.hasDerivAt_exp (-M * t)).comp t hinner
  have h := hexp.mul (hS.mul hS)
  have hSval :=
    Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
      ht hf hK hx
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · simp [Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier, pow_two]
  · (try simp [barrierTimeDerivRep, hSval])
    ring

/-! ## Positive-time squared-barrier slices -/

/-- Spatial regularity data for one strictly positive squared-heat barrier
slice.  The derivative is recorded by the spectral representative used in the
moving-source weak-generator limit below. -/
structure SquareHeatBarrierSliceRegularData
    (M t : ℝ) (f : ℝ → ℝ) : Prop where
  time_pos : 0 < t
  continuous : Continuous
    (fun x =>
      Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier M f t x)
  deriv_rep_continuous : ContinuousOn
    (barrierSpaceDerivRep M f t) (Set.Icc (0 : ℝ) 1)
  hasDerivAt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt
      (fun y =>
        Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier M f t y)
      (barrierSpaceDerivRep M f t x) x
  deriv_bounded : ∃ G : ℝ, 0 ≤ G ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |barrierSpaceDerivRep M f t x| ≤ G
  absolutelyContinuous : AbsolutelyContinuousOnInterval
    (fun x =>
      Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier M f t x)
    0 1

/-- Construct the spatial regularity record of a positive squared-heat
barrier slice from the semigroup coefficient bounds. -/
theorem squareHeatBarrierSliceRegularData_of_semigroup
    {M t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Continuous f) {Cf K : ℝ} (hCf : 0 ≤ Cf)
    (hf_bound : ∀ y, |f y| ≤ Cf)
    (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2) :
    SquareHeatBarrierSliceRegularData M t f := by
  let w : ℝ → ℝ := fun x =>
    Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier M f t x
  have hf_meas : AEStronglyMeasurable f
      (Chemotaxis.IntervalDomain.intervalMeasure 1) :=
    hf.aestronglyMeasurable
  have hScont : Continuous
      (fun x => intervalFullSemigroupOperator t f x) :=
    Chemotaxis.IntervalDuhamelIntegrability.intervalFullSemigroupOperator_continuous_of_bounded
      ht hCf hf_bound hf_meas
  have hwcont : Continuous w := by
    exact continuous_const.mul (hScont.pow 2)
  have hrepcont : ContinuousOn (barrierSpaceDerivRep M f t)
      (Set.Icc (0 : ℝ) 1) := by
    have hjoint := barrierSpaceDerivRep_continuousOn_Ici (M := M) ht hK
    have hcomp : Continuous (fun x : ℝ => ((t, x) : ℝ × ℝ)) := by
      fun_prop
    exact hjoint.comp hcomp.continuousOn
      (fun x hx => ⟨Set.mem_Ici.mpr le_rfl, Set.mem_univ x⟩)
  have hhas : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt w (barrierSpaceDerivRep M f t x) x := by
    intro x hx
    simpa [w] using
      squareHeatBarrier_space_hasDerivAt_rep ht hf hK hl2 hx
  obtain ⟨G0, hG0⟩ := isCompact_Icc.bddAbove_image
    hrepcont.abs
  let G : ℝ := max G0 0
  have hG : 0 ≤ G := le_max_right _ _
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |barrierSpaceDerivRep M f t x| ≤ G := by
    intro x hx
    exact (hG0 (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hlip : LipschitzOnWith ⟨G, hG⟩ w (Set.Icc (0 : ℝ) 1) := by
    apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (convex_Icc (0 : ℝ) 1)
    · intro x hx
      exact (hhas x hx).hasDerivWithinAt
    · intro x hx
      exact_mod_cast hbound x hx
  have hIcc : Set.Icc (0 : ℝ) 1 = Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num)]
  have hwac : AbsolutelyContinuousOnInterval w 0 1 := by
    rw [hIcc] at hlip
    exact hlip.absolutelyContinuousOnInterval
  exact
    { time_pos := ht
      continuous := by simpa [w] using hwcont
      deriv_rep_continuous := hrepcont
      hasDerivAt := by simpa [w] using hhas
      deriv_bounded := ⟨G, hG, hbound⟩
      absolutelyContinuous := by simpa [w] using hwac }

/-- Backward time difference quotients of a positive squared-barrier slice
converge after pairing with any bounded measurable spatial test. -/
theorem squareHeatBarrier_timeIncrement_pairing_tendsto
    {M t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hf : Continuous f) {Cf K : ℝ} (hCf : 0 ≤ Cf)
    (hf_bound : ∀ y, |f y| ≤ Cf)
    (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    {φ : ℝ → ℝ} {Cφ : ℝ}
    (hφ_meas : AEStronglyMeasurable φ
      (Chemotaxis.IntervalDomain.intervalMeasure 1))
    (hCφ : 0 ≤ Cφ) (hφ_bound : ∀ y, |φ y| ≤ Cφ) :
    Tendsto
      (fun q : ℝ => q⁻¹ * ∫ x,
        (Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier M f t x -
          Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier
            M f (t - q) x) * φ x
        ∂Chemotaxis.IntervalDomain.intervalMeasure 1)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, barrierTimeDerivRep M f t x * φ x
        ∂Chemotaxis.IntervalDomain.intervalMeasure 1)) := by
  have _ := hCφ
  let μ := Chemotaxis.IntervalDomain.intervalMeasure 1
  let W : ℝ → ℝ → ℝ := fun r x =>
    Chemotaxis.Paper2.BFormPositiveDatumNegPart.squareHeatBarrier M f r x
  let V : ℝ → ℝ → ℝ := fun q x => q⁻¹ * (W t x - W (t - q) x) * φ x
  let v : ℝ → ℝ := fun x => barrierTimeDerivRep M f t x * φ x
  have hhalf : 0 < t / 2 := half_pos ht
  let Krect : Set (ℝ × ℝ) :=
    Set.Icc (t / 2) t ×ˢ Set.Icc (0 : ℝ) 1
  have hcompact : IsCompact Krect := isCompact_Icc.prod isCompact_Icc
  have htime_cont : ContinuousOn
      (fun p : ℝ × ℝ => barrierTimeDerivRep M f p.1 p.2) Krect := by
    exact (barrierTimeDerivRep_continuousOn_Ioi (M := M) hK).mono
      (fun p hp => ⟨hhalf.trans_le hp.1.1, Set.mem_univ p.2⟩)
  obtain ⟨B0, hB0⟩ := hcompact.bddAbove_image htime_cont.abs
  let B : ℝ := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  have htime_bound : ∀ r ∈ Set.Icc (t / 2) t,
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |barrierTimeDerivRep M f r x| ≤ B := by
    intro r hr x hx
    have hp : (r, x) ∈ Krect := ⟨hr, hx⟩
    exact (hB0 (Set.mem_image_of_mem _ hp)).trans (le_max_left _ _)
  have hWlip : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      LipschitzOnWith ⟨B, hB⟩ (fun r => W r x) (Set.Icc (t / 2) t) := by
    intro x hx
    apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (convex_Icc (t / 2) t)
    · intro r hr
      exact (squareHeatBarrier_time_hasDerivAt_rep
        (M := M) (t := r) (x := x) (hhalf.trans_le hr.1) hf hK hx).hasDerivWithinAt
    · intro r hr
      exact_mod_cast htime_bound r hr x hx
  have hsmall : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), q < t / 2 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hhalf)
  have hVmeas : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (V q) μ := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with q hq hqhalf
    have htq : 0 < t - q := by linarith [show 0 < q from hq]
    have hWt := squareHeatBarrierSliceRegularData_of_semigroup
      (M := M) ht hf hCf hf_bound hK
      (by
        have hmem :=
          Chemotaxis.Paper2.ChiNegCloseBaseSeed.memHSigma_zero_of_continuousOn
            hf.continuousOn
        simpa [Chemotaxis.Paper2.HSigmaScale.memHSigma_zero] using hmem)
    have hWq := squareHeatBarrierSliceRegularData_of_semigroup
      (M := M) htq hf hCf hf_bound hK
      (by
        have hmem :=
          Chemotaxis.Paper2.ChiNegCloseBaseSeed.memHSigma_zero_of_continuousOn
            hf.continuousOn
        simpa [Chemotaxis.Paper2.HSigmaScale.memHSigma_zero] using hmem)
    exact ((hWt.continuous.aestronglyMeasurable.sub
      hWq.continuous.aestronglyMeasurable).const_mul q⁻¹).mul hφ_meas
  have hVbound : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ x ∂μ, ‖V q x‖ ≤ B * Cφ := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with q hq hqhalf
    have hqpos : 0 < q := hq
    simp only [μ, Chemotaxis.IntervalDomain.intervalMeasure,
      Chemotaxis.IntervalDomain.intervalSet]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have htmq : t - q ∈ Set.Icc (t / 2) t := by
      constructor <;> linarith
    have htmem : t ∈ Set.Icc (t / 2) t :=
      ⟨half_le_self ht.le, le_rfl⟩
    have hdist : |W t x - W (t - q) x| ≤ B * q := by
      have hd := (hWlip x hx).dist_le_mul (t - q) htmq t htmem
      rw [Real.dist_eq, Real.dist_eq] at hd
      have htimeabs : |t - q - t| = q := by
        rw [show t - q - t = -q by ring, abs_neg, abs_of_pos hqpos]
      rw [htimeabs] at hd
      have hsimpa := hd; simp only [abs_sub_comm, ge_iff_le] at hsimpa ⊢; exact hsimpa
    change |q⁻¹ * (W t x - W (t - q) x) * φ x| ≤ B * Cφ
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hqpos.le)]
    have hslope : q⁻¹ * |W t x - W (t - q) x| ≤ B := by
      calc
        q⁻¹ * |W t x - W (t - q) x| ≤ q⁻¹ * (B * q) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hqpos.le)
        _ = B := by field_simp
    exact mul_le_mul hslope (hφ_bound x) (abs_nonneg _) hB
  have hVlim : ∀ᵐ x ∂μ,
      Tendsto (fun q => V q x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (v x)) := by
    simp only [μ, Chemotaxis.IntervalDomain.intervalMeasure,
      Chemotaxis.IntervalDomain.intervalSet]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hslope :=
      Chemotaxis.Paper2.IntervalNegativePartWeakEnergy.HasDerivAt.tendsto_backwardSlope
        (squareHeatBarrier_time_hasDerivAt_rep
          (M := M) (t := t) (x := x) ht hf hK hx)
    have hmul := hslope.mul_const (φ x)
    simpa [V, v, W] using hmul
  have hdom : Integrable (fun _ : ℝ => B * Cφ) μ := integrable_const _
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => B * Cφ) hVmeas hVbound hdom hVlim
  have heq :
      (fun q : ℝ => q⁻¹ * ∫ x, (W t x - W (t - q) x) * φ x ∂μ) =
      fun q : ℝ => ∫ x, V q x ∂μ := by
    funext q
    symm
    calc
      (∫ x, V q x ∂μ) =
          ∫ x, q⁻¹ * ((W t x - W (t - q) x) * φ x) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp [V]
            ring
      _ = q⁻¹ * ∫ x, (W t x - W (t - q) x) * φ x ∂μ :=
        MeasureTheory.integral_const_mul q⁻¹
          (fun x => (W t x - W (t - q) x) * φ x)
  rw [heq]
  simpa [V, v, W, μ] using hlim

end Chemotaxis.Paper2.IntervalMatchedDivergenceBarrierAtoms
