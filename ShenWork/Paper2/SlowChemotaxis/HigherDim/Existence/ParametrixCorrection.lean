import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.ApproximateBounds
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.HeatInterface
import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.SingularConvolution
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Volterra correction of the approximate Neumann operator

P11 and P12. The correction is the sum of an explicit iterated-convolution
series. The approximation package contains only estimates for the approximate
kernel and its error; it does not contain an exact heat solution.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ}

/-- The estimates for the concrete P05 approximate operator and its P09 error. -/
structure ParametrixBounds (Ω : Set (E n)) (φ : E n → ℝ)
    (Z Zd R : ℝ → KFun Ω →L[ℝ] KFun Ω) (T CZ CR : ℝ) : Prop where
  /-- A positive construction interval. -/
  time_pos : 0 < T
  /-- The short-time estimates are stated below one. -/
  time_le_one : T ≤ 1
  /-- A nonnegative approximate-operator bound. -/
  CZ_nonneg : 0 ≤ CZ
  /-- A nonnegative error bound. -/
  CR_nonneg : 0 ≤ CR
  /-- Positive-time norm continuity of the approximate operator. -/
  Z_continuous : ContinuousOn Z (Ioi 0)
  /-- Positive-time norm continuity of its derivative. -/
  Zd_continuous : ContinuousOn Zd (Ioi 0)
  /-- The derivative is the actual operator-norm derivative. -/
  Z_hasDeriv : ∀ t, 0 < t → HasDerivAt Z (Zd t) t
  /-- Classical spatial jets for the approximate operator. -/
  Z_classical : ∀ f, C2TimeContinuous Ω (Ioi 0) (fun t => Z t f)
  /-- The approximate operator already satisfies the boundary condition. -/
  Z_neumann : ∀ t, 0 < t → ∀ f, NeumannBC Ω φ (ambient Ω (Z t f))
  /-- The initial trace is strong, not operator-norm convergence to the identity. -/
  Z_initial : ∀ f, Tendsto (fun t => Z t f) (𝓝[>] 0) (𝓝 f)
  /-- The error is the actual heat residual. -/
  residual : ∀ t, 0 < t → ∀ f, ∀ x ∈ closure Ω,
    ambient Ω (R t f) x =
      ambient Ω (Zd t f) x - heatLaplacian Ω (ambient Ω (Z t f)) x
  /-- The error is norm-continuous at positive times. -/
  R_continuous : ContinuousOn R (Ioi 0)
  /-- Uniform sup-norm boundedness of the approximate family. -/
  Z_bound : ∀ t ∈ Ioc 0 T, ‖Z t‖ ≤ CZ
  /-- Its first-derivative smoothing bound. -/
  Z_first : ∀ t ∈ Ioc 0 T, ∀ f,
    c1Norm Ω (ambient Ω (Z t f)) ≤ CZ * t ^ (-(1 / 2 : ℝ)) * ‖f‖
  /-- Its second-derivative and time-derivative bound. -/
  Z_second : ∀ t ∈ Ioc 0 T, ∀ f,
    c2Norm Ω (ambient Ω (Z t f)) + ‖Zd t f‖ ≤ CZ * t ^ (-1 : ℝ) * ‖f‖
  /-- The cancellation gain for Hölder inputs. -/
  Z_holder : ∀ θ, 0 < θ → θ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ f,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (Z t f)) + ‖Zd t f‖ ≤
        C * t ^ (-1 + θ / 2) * holderNorm Ω θ (ambient Ω f)
  /-- The quantitative initial trace on Hölder inputs. -/
  Z_holder_initial : ∀ θ, 0 < θ → θ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ f,
      HolderFinite Ω θ (ambient Ω f) →
      ‖Z t f - f‖ ≤ C * t ^ (θ / 2) * holderNorm Ω θ (ambient Ω f)
  /-- The error loses only half a time power. -/
  R_bound : ∀ t ∈ Ioc 0 T, ‖R t‖ ≤ CR * t ^ (-(1 / 2 : ℝ))
  /-- The Hölder mapping bound for the error. -/
  R_holder : ∀ θ, 0 < θ → θ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T,
      HolderOperatorFinite Ω θ (R t) ∧
        holderOperatorNorm Ω θ (R t) ≤ C * t ^ (-(1 + θ) / 2)
  /-- Positive-time continuity of the error in the stronger operator norm. -/
  R_holder_continuous : ∀ θ, 0 < θ → θ < 1 → ∀ t ∈ Ioc 0 T,
    Tendsto (fun s => holderOperatorNorm Ω θ (R s - R t))
      (𝓝[Ioc 0 T] t) (𝓝 0)

/-- All data used by the correction, with the estimates already proved. -/
structure ParametrixData (Ω : Set (E n)) (φ : E n → ℝ) where
  /-- The approximate operator. -/
  Z : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- Its time derivative. -/
  Zd : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- Its heat residual. -/
  R : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- The short construction time. -/
  T : ℝ
  /-- A common approximate-operator bound. -/
  CZ : ℝ
  /-- The error bound. -/
  CR : ℝ
  /-- The P05--P10 conclusions. -/
  bounds : ParametrixBounds Ω φ Z Zd R T CZ CR


/-- P05--P10 packaged for the particular operators defined by the reflected kernels. -/
theorem parametrix_bounds_from_operators {Ω : Set (E n)} {φ : Scalar n}
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) :
    ∃ CZ CR : ℝ, ParametrixBounds Ω φ O.Z O.Zd O.E 1 CZ CR := by
  sorry

/-- Construct correction data whose operator fields are exactly the kernel operators. -/
def parametrixDataOfOperators {Ω : Set (E n)} {φ : Scalar n}
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) : ParametrixData Ω φ :=
  let h := parametrix_bounds_from_operators hn hΩ A a O
  { Z := O.Z
    Zd := O.Zd
    R := O.E
    T := 1
    CZ := Classical.choose h
    CR := Classical.choose (Classical.choose_spec h)
    bounds := Classical.choose_spec (Classical.choose_spec h) }

/-- Assembly of P05--P10 for the explicit reflected approximate kernel.
The proof packages the concrete operators from ApproximateBounds. -/
theorem exists_parametrix_data {Ω : Set (E n)} {φ : E n → ℝ}
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) :
    Nonempty (ParametrixData Ω φ) := by
  obtain ⟨k, ⟨A⟩⟩ := exists_normal_atlas hn hΩ
  let a := extendedAtlasCoefficients hn hΩ A
  exact ⟨parametrixDataOfOperators hn hΩ A a (parametrixOperators hn hΩ A a)⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- The signed iterated convolutions in the Neumann series for the correction. -/
def volterraTerm (R : ℝ → X →L[ℝ] X) : ℕ → ℝ → X →L[ℝ] X
  | 0, t => -R t
  | k + 1, t => -opConvolution R (volterraTerm R k) t

/-- The actual Volterra correction, defined independently of a convergence proof. -/
def volterraQ (R : ℝ → X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  ∑' k : ℕ, volterraTerm R k t

/-- The half-power weight and its reciprocal cancel at positive times. -/
private lemma pc_half_cancel {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * t ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
    mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne']

/-- Convert a weighted nonnegative-time estimate to its unweighted form. -/
private lemma pc_unweight {t x B : ℝ} (ht : 0 < t)
    (h : Real.sqrt t * x ≤ B) :
    x ≤ B * t ^ (-(1 / 2 : ℝ)) := by
  refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.2 ht)
  calc
    Real.sqrt t * x ≤ B := h
    _ = B * (Real.sqrt t * t ^ (-(1 / 2 : ℝ))) := by
      rw [pc_half_cancel ht, mul_one]
    _ = Real.sqrt t * (B * t ^ (-(1 / 2 : ℝ))) := by ring

/-- Inductively each signed convolution is continuous and has the same
inverse-square-root profile, with a geometric coefficient. -/
private lemma pc_term_data
    {R : ℝ → X →L[ℝ] X} {τ C : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C)
    (hRc : ContinuousOn R (Ioc 0 τ))
    (hR : ∀ t ∈ Ioc 0 τ, ‖R t‖ ≤ C * t ^ (-(1 / 2 : ℝ))) :
    ∀ k : ℕ, ContinuousOn (volterraTerm R k) (Ioc 0 τ) ∧
      ∀ t ∈ Ioc 0 τ, ‖volterraTerm R k t‖ ≤
        C * (C * Real.pi * Real.sqrt τ) ^ k * t ^ (-(1 / 2 : ℝ)) := by
  let ρ : ℝ := C * Real.pi * Real.sqrt τ
  have hρ : 0 ≤ ρ := by
    dsimp only [ρ]
    positivity
  intro k
  induction k with
  | zero =>
    constructor
    · simpa only [volterraTerm] using hRc.neg
    · intro t ht
      simpa only [volterraTerm, norm_neg, pow_zero, mul_one] using hR t ht
  | succ k ih =>
    have hk : 0 ≤ C * ρ ^ k := mul_nonneg hC (pow_nonneg hρ k)
    have hc := opConvolution_continuousOn (p := 1 / 2) (q := 1 / 2)
      hτ hC hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hRc ih.1 hR ih.2
    constructor
    · simpa only [volterraTerm] using hc.neg
    · intro t ht
      have hb := (opConvolution_integrable_bound (p := 1 / 2) (q := 1 / 2)
        hτ hC hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hRc ih.1 hR ih.2 t ht).2
      have he : (1 : ℝ) - 1 / 2 - 1 / 2 = 0 := by norm_num
      rw [singularBeta_special_values.2, he, Real.rpow_zero, mul_one] at hb
      apply pc_unweight ht.1
      calc
        _ ≤ Real.sqrt t * (C * (C * ρ ^ k) * Real.pi) := by
          rw [volterraTerm, norm_neg]
          exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg t)
        _ ≤ Real.sqrt τ * (C * (C * ρ ^ k) * Real.pi) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (by positivity)
        _ = C * ρ ^ (k + 1) := by
          rw [pow_succ]
          dsimp only [ρ]
          ring

/-- The sum of the geometric coefficients, including the zero-error case. -/
private lemma pc_geometric {τ C : ℝ} (hC : 0 ≤ C)
    (hsmall : C * Real.pi * Real.sqrt τ < 1) :
    HasSum (fun k : ℕ => C * (C * Real.pi * Real.sqrt τ) ^ k)
      (C / (1 - C * Real.pi * Real.sqrt τ)) := by
  have hρ : 0 ≤ C * Real.pi * Real.sqrt τ := by positivity
  have habs : |C * Real.pi * Real.sqrt τ| < 1 := by
    rw [abs_of_nonneg hρ]
    exact hsmall
  simpa only [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one habs).mul_left C

/-- Geometric bounds and summability of the explicit correction series. -/
theorem volterraTerm_summable
    {R : ℝ → X →L[ℝ] X} {τ C : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C)
    (hRc : ContinuousOn R (Ioc 0 τ))
    (hR : ∀ t ∈ Ioc 0 τ, ‖R t‖ ≤ C * t ^ (-(1 / 2 : ℝ)))
    (hsmall : C * Real.pi * Real.sqrt τ < 1) :
    (∀ k : ℕ, ∀ t ∈ Ioc 0 τ,
      Real.sqrt t * ‖volterraTerm R k t‖ ≤
        C * (C * Real.pi * Real.sqrt τ) ^ k) ∧
    ∀ t ∈ Ioc 0 τ, Summable (fun k => volterraTerm R k t) := by
  have hdata := pc_term_data hτ hC hRc hR
  have hgeom := pc_geometric hC hsmall
  constructor
  · intro k t ht
    calc
      _ ≤ Real.sqrt t *
          (C * (C * Real.pi * Real.sqrt τ) ^ k * t ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left ((hdata k).2 t ht) (Real.sqrt_nonneg t)
      _ = C * (C * Real.pi * Real.sqrt τ) ^ k := by
        rw [mul_left_comm (Real.sqrt t), pc_half_cancel ht.1, mul_one]
  · intro t ht
    exact (hgeom.mul_right (t ^ (-(1 / 2 : ℝ)))).summable.of_norm_bounded
      (fun k => (hdata k).2 t ht)

/-- P11: the series is continuous, obeys its weighted bound, and solves the
Volterra equation with the stated composition order. -/
theorem volterraQ_spec
    {R : ℝ → X →L[ℝ] X} {τ C : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C)
    (hRc : ContinuousOn R (Ioc 0 τ))
    (hR : ∀ t ∈ Ioc 0 τ, ‖R t‖ ≤ C * t ^ (-(1 / 2 : ℝ)))
    (hsmall : C * Real.pi * Real.sqrt τ < 1) :
    ContinuousOn (volterraQ R) (Ioc 0 τ) ∧
    ∀ t ∈ Ioc 0 τ,
      ‖volterraQ R t‖ ≤
        C / (1 - C * Real.pi * Real.sqrt τ) * t ^ (-(1 / 2 : ℝ)) ∧
      IntegrableOn
        (fun s => (R (t - s)).comp (volterraQ R s)) (Ioo 0 t) ∧
      volterraQ R t = -R t - opConvolution R (volterraQ R) t := by
  let ρ : ℝ := C * Real.pi * Real.sqrt τ
  let B : ℝ := C / (1 - ρ)
  have hB : 0 ≤ B := div_nonneg hC (sub_pos.mpr hsmall).le
  have hgeom : HasSum (fun k : ℕ => C * ρ ^ k) B :=
    pc_geometric hC hsmall
  have hdata := pc_term_data hτ hC hRc hR
  obtain ⟨hw, hsum⟩ := volterraTerm_summable hτ hC hRc hR hsmall
  have hQb (t : ℝ) (ht : t ∈ Ioc 0 τ) :
      ‖volterraQ R t‖ ≤ B * t ^ (-(1 / 2 : ℝ)) := by
    unfold volterraQ
    exact tsum_of_norm_bounded (hgeom.mul_right (t ^ (-(1 / 2 : ℝ))))
      (fun k => (hdata k).2 t ht)
  have hW : ContinuousOn
      (fun t : ℝ => ∑' k : ℕ, Real.sqrt t • volterraTerm R k t) (Ioc 0 τ) := by
    refine continuousOn_tsum
      (fun k => Real.continuous_sqrt.continuousOn.smul (hdata k).1)
      hgeom.summable ?_
    intro k t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    exact hw k t ht
  have hpow : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 τ) :=
    continuous_id.continuousOn.rpow_const (fun _ ht => Or.inl ht.1.ne')
  have hQc : ContinuousOn (volterraQ R) (Ioc 0 τ) := by
    refine (hpow.smul hW).congr ?_
    intro t ht
    have hs : HasSum (fun k : ℕ => Real.sqrt t • volterraTerm R k t)
        (Real.sqrt t • volterraQ R t) :=
      (hsum t ht).hasSum.const_smul (Real.sqrt t)
    change volterraQ R t = t ^ (-(1 / 2 : ℝ)) •
      (∑' k : ℕ, Real.sqrt t • volterraTerm R k t)
    rw [hs.tsum_eq, smul_smul, mul_comm (t ^ (-(1 / 2 : ℝ))) (Real.sqrt t),
      pc_half_cancel ht.1, one_smul]
  refine ⟨hQc, fun t ht => ⟨hQb t ht, ?_, ?_⟩⟩
  · exact (opConvolution_integrable_bound (p := 1 / 2) (q := 1 / 2)
      hτ hC hB (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hRc hQc hR hQb t ht).1
  · let F : ℕ → ℝ → X →L[ℝ] X :=
      fun k s => (R (t - s)).comp (volterraTerm R k s)
    let K : ℝ → ℝ :=
      fun s => (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))
    let M : ℕ → ℝ → ℝ := fun k s => (C * (C * ρ ^ k)) * K s
    have hm (s : ℝ) (hs : s ∈ Ioo 0 t) :
        t - s ∈ Ioc 0 τ ∧ s ∈ Ioc 0 τ :=
      ⟨⟨sub_pos.mpr hs.2, by linarith only [ht.2, hs.1]⟩,
        ⟨hs.1, hs.2.le.trans ht.2⟩⟩
    have hFc (k : ℕ) : ContinuousOn (F k) (Ioo 0 t) := by
      have h1 : ContinuousOn (fun s : ℝ => R (t - s)) (Ioo 0 t) :=
        hRc.comp' (continuous_const.sub continuous_id).continuousOn
          (fun s hs => (hm s hs).1)
      have h2 : ContinuousOn (volterraTerm R k) (Ioo 0 t) :=
        (hdata k).1.mono (fun s hs => (hm s hs).2)
      exact h1.clm_comp h2
    have hdom (k : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖F k s‖ ≤ M k s := by
      have hms := hm s hs
      calc
        _ ≤ ‖R (t - s)‖ * ‖volterraTerm R k s‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (C * (t - s) ^ (-(1 / 2 : ℝ))) *
            (C * ρ ^ k * s ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul (hR _ hms.1) ((hdata k).2 _ hms.2) (norm_nonneg _)
            (mul_nonneg hC (Real.rpow_nonneg hms.1.1.le _))
        _ = M k s := by
          dsimp only [M, K]
          ring
    have hMs (s : ℝ) : HasSum (fun k => M k s) ((C * B) * K s) :=
      (hgeom.mul_left C).mul_right (K s)
    have hKi : IntegrableOn K (Ioo 0 t) :=
      (singularBeta_scaling (p := 1 / 2) (q := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht.1).1
    have hMi : IntegrableOn (fun s => ∑' k : ℕ, M k s) (Ioo 0 t) := by
      have he : (fun s => ∑' k : ℕ, M k s) = fun s => (C * B) * K s :=
        funext (fun s => (hMs s).tsum_eq)
      rw [he]
      exact hKi.const_mul _
    have hlim (s : ℝ) (hs : s ∈ Ioo 0 t) :
        HasSum (fun k => F k s) ((R (t - s)).comp (volterraQ R s)) := by
      let L := ContinuousLinearMap.compL ℝ X X X (R (t - s))
      change HasSum (fun k => L (volterraTerm R k s)) (L (volterraQ R s))
      exact L.hasSum (hsum s (hm s hs).2).hasSum
    have hI : HasSum (fun k : ℕ => ∫ s in Ioo 0 t, F k s)
        (opConvolution R (volterraQ R) t) :=
      hasSum_integral_of_dominated_convergence M
        (fun k => (hFc k).aestronglyMeasurable measurableSet_Ioo)
        (fun k => ae_restrict_of_forall_mem measurableSet_Ioo (hdom k))
        (Eventually.of_forall (fun s => (hMs s).summable))
        hMi (ae_restrict_of_forall_mem measurableSet_Ioo hlim)
    have htail : HasSum (fun k : ℕ => volterraTerm R (k + 1) t)
        (-opConvolution R (volterraQ R) t) := by
      simpa only [volterraTerm, opConvolution, F, Pi.neg_apply] using hI.neg
    calc
      volterraQ R t = volterraTerm R 0 t + ∑' k : ℕ, volterraTerm R (k + 1) t :=
        (hsum t ht).tsum_eq_zero_add
      _ = -R t - opConvolution R (volterraQ R) t := by
        rw [htail.tsum_eq, volterraTerm, sub_eq_add_neg]

/-- A concrete time on which the Volterra series has contraction factor below one. -/
def correctionTime (T C : ℝ) : ℝ :=
  min T ((1 / (2 * (C + 1) * (Real.pi + 1))) ^ (2 : ℕ))

/-- The concrete time is positive and satisfies every required smallness bound. -/
theorem correctionTime_spec {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) :
    0 < correctionTime T C ∧
      correctionTime T C ≤ T ∧
      C * Real.pi * Real.sqrt (correctionTime T C) < 1 := by
  let d : ℝ := 2 * (C + 1) * (Real.pi + 1)
  let u : ℝ := 1 / d
  have hd : 0 < d := by
    dsimp only [d]
    positivity
  have hu : 0 < u := one_div_pos.mpr hd
  change 0 < min T (u ^ 2) ∧ min T (u ^ 2) ≤ T ∧
    C * Real.pi * Real.sqrt (min T (u ^ 2)) < 1
  refine ⟨lt_min hT (pow_pos hu _), min_le_left _ _, ?_⟩
  have hs : Real.sqrt (min T (u ^ 2)) ≤ u := by
    have h := Real.sqrt_le_sqrt (min_le_right T (u ^ 2))
    rwa [Real.sqrt_sq hu.le] at h
  have hprod : C * Real.pi < d := by
    dsimp only [d]
    nlinarith only [hC, Real.pi_pos, mul_nonneg hC Real.pi_pos.le]
  calc
    _ ≤ C * Real.pi * u :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hC Real.pi_pos.le)
    _ < 1 := by
      dsimp only [u]
      rw [mul_one_div]
      exact (div_lt_one hd).mpr hprod

/-- P12: the same correction has the required Hölder mapping bound. -/
theorem volterraQ_holder {Ω : Set (E n)} {φ : E n → ℝ}
    (D : ParametrixData Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
        HolderOperatorFinite Ω θ (volterraQ D.R t) ∧
        holderOperatorNorm Ω θ (volterraQ D.R t) ≤
          C * t ^ (-(1 + θ) / 2) := by
  sorry

/-- P12: continuity is also valid in the Hölder operator norm. -/
theorem volterraQ_holder_continuous {Ω : Set (E n)} {φ : E n → ℝ}
    (D : ParametrixData Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      Tendsto (fun s =>
        holderOperatorNorm Ω θ (volterraQ D.R s - volterraQ D.R t))
        (𝓝[Ioc 0 (correctionTime D.T D.CR)] t) (𝓝 0) := by
  sorry

end ShenWork.HigherDim.Existence
