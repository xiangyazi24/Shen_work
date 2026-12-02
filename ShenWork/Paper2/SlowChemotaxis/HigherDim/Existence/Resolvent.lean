import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.Duhamel
import ShenWork.Paper2.SlowChemotaxis.HigherDim.NeumannLipschitz
import ShenWork.Paper2.SlowChemotaxis.HigherDim.NeumannSupBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Resolvent by heat integration: E01--E03

Integrals are in KFun; convergence of derivative traces supplies stronger regularity.
-/

open Set Filter Topology MeasureTheory Laplacian
open InnerProductSpace MeasureTheory.Measure
open scoped ContDiff

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- The exponentially weighted heat integral. -/
noncomputable def resolventValue (H : NeumannHeat Ω φ) (μ : ℝ)
    (f : KFun Ω) : KFun Ω :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-μ * s) • H.op s f

/-- The heat contraction bounds the weighted integrand by a scalar exponential. -/
private lemma rv_majorant (H : NeumannHeat Ω φ) (μ : ℝ) (f : KFun Ω) :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖Real.exp (-μ * s) • H.op s f‖ ≤ Real.exp (-μ * s) * ‖f‖ := by
  refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
  intro s hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (H.spec.contractive s (le_of_lt hs) f)
    (Real.exp_pos _).le

/-- The exponential weight has total mass equal to the reciprocal parameter. -/
private lemma rv_exp_mass {μ : ℝ} (hμ : 0 < μ) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-μ * s)) = μ⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hμ)]
  simp [one_div]

/-- E01: integrability of the resolvent integrand. -/
theorem resolvent_integrable (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) (f : KFun Ω) :
    IntegrableOn (fun s => Real.exp (-μ * s) • H.op s f) (Ioi 0) := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) (0 : ℝ)
  have he : Continuous (fun s : ℝ => Real.exp (-μ * s)) := by fun_prop
  have hc : ContinuousOn (fun s => Real.exp (-μ * s) • H.op s f) (Ioi 0) :=
    he.continuousOn.smul
      ((H.spec.continuous f).mono
        (fun _ hs => Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hs))))
  exact (hi.mul_const ‖f‖).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) (rv_majorant H μ f)

/-- Integration against the scalar majorant gives the sharp value estimate. -/
private lemma rv_value_bound (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) (f : KFun Ω) :
    ‖resolventValue H μ f‖ ≤ ‖f‖ / μ := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) (0 : ℝ)
  unfold resolventValue
  calc
    _ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-μ * s) * ‖f‖ :=
      norm_integral_le_of_norm_le (hi.mul_const ‖f‖) (rv_majorant H μ f)
    _ = ‖f‖ / μ := by
      rw [integral_mul_const, rv_exp_mass hμ, div_eq_mul_inv]
      exact mul_comm _ _

/-- E01: the prescribed integral is a bounded linear operator. -/
theorem exists_resolvent_operator (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ R : KFun Ω →L[ℝ] KFun Ω, ∀ f, R f = resolventValue H μ f := by
  let A : KFun Ω →ₗ[ℝ] KFun Ω :=
    { toFun := resolventValue H μ
      map_add' := by
        intro f g
        unfold resolventValue
        simp_rw [map_add, smul_add]
        exact integral_add (resolvent_integrable H hμ f)
          (resolvent_integrable H hμ g)
      map_smul' := by
        intro a f
        change resolventValue H μ (a • f) = a • resolventValue H μ f
        unfold resolventValue
        calc
          _ = ∫ s in Ioi (0 : ℝ), a • (Real.exp (-μ * s) • H.op s f) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro s _
            change Real.exp (-μ * s) • H.op s (a • f) =
              a • (Real.exp (-μ * s) • H.op s f)
            rw [map_smul, smul_comm (Real.exp (-μ * s)) a]
          _ = _ := integral_smul a _ }
  have hA (f : KFun Ω) : ‖A f‖ ≤ μ⁻¹ * ‖f‖ := by
    change ‖resolventValue H μ f‖ ≤ μ⁻¹ * ‖f‖
    simpa only [div_eq_mul_inv, mul_comm] using rv_value_bound H hμ f
  exact ⟨A.mkContinuous μ⁻¹ hA, fun _ => rfl⟩

/-- The operator selected from its uniquely prescribed integral action. -/
noncomputable def resolventOperator (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) : KFun Ω →L[ℝ] KFun Ω :=
  Classical.choose (exists_resolvent_operator H hμ)

/-- The selected operator has the displayed integral action. -/
theorem resolventOperator_apply (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) (f : KFun Ω) :
    resolventOperator H hμ f = resolventValue H μ f := by
  exact Classical.choose_spec (exists_resolvent_operator H hμ) f

/-- The prescribed integral commutes with subtraction by linearity. -/
private lemma rv_sub (H : NeumannHeat Ω φ) {μ : ℝ} (hμ : 0 < μ)
    (f g : KFun Ω) :
    resolventValue H μ (f - g) = resolventValue H μ f - resolventValue H μ g := by
  rw [← resolventOperator_apply H hμ (f - g), map_sub,
    resolventOperator_apply H hμ f, resolventOperator_apply H hμ g]

/-- E01: positivity, the sharp value bound, and the action on constants. -/
theorem resolvent_order_bound (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) (f : KFun Ω) :
    ‖resolventValue H μ f‖ ≤ ‖f‖ / μ ∧
      ((∀ x, 0 ≤ f x) → ∀ x, 0 ≤ resolventValue H μ f x) ∧
      resolventValue H μ (1 : KFun Ω) = μ⁻¹ • (1 : KFun Ω) := by
  refine ⟨rv_value_bound H hμ f, ?_, ?_⟩
  · intro hf x
    let L : KFun Ω →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    change 0 ≤ L (resolventValue H μ f)
    unfold resolventValue
    rw [← L.integral_comp_comm (resolvent_integrable H hμ f)]
    apply integral_nonneg_of_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro s hs
    change 0 ≤ Real.exp (-μ * s) * H.op s f x
    exact mul_nonneg (Real.exp_pos _).le
      (H.spec.positive s (le_of_lt hs) f hf x)
  · unfold resolventValue
    calc
      _ = ∫ s in Ioi (0 : ℝ), Real.exp (-μ * s) • (1 : KFun Ω) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        change Real.exp (-μ * s) • H.op s (1 : KFun Ω) =
          Real.exp (-μ * s) • (1 : KFun Ω)
        rw [H.spec.constant s (le_of_lt hs)]
      _ = (∫ s in Ioi (0 : ℝ), Real.exp (-μ * s)) • (1 : KFun Ω) :=
        integral_smul_const _ _
      _ = _ := by rw [rv_exp_mass hμ]

/-- Translation of a right half-line preserves the Lebesgue integral. -/
private lemma rv_translate (G : ℝ → KFun Ω) (t : ℝ) :
    (∫ s in Ioi t, G s) = ∫ s in Ioi (0 : ℝ), G (s + t) := by
  have A : MeasurableEmbedding (fun s : ℝ => s + t) :=
    (Homeomorph.addRight t).isClosedEmbedding.measurableEmbedding
  have hp : (fun s : ℝ => s + t) ⁻¹' Ioi t = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro hs <;> linarith
  calc
    _ = ∫ s in Ioi t, G s ∂(Measure.map (fun s : ℝ => s + t) volume) := by
      rw [map_add_right_eq_self]
    _ = _ := by rw [A.setIntegral_map G (Ioi t), hp]

/-- At time one the resolvent is an inhomogeneous heat evolution: its
initial datum supplies the translated infinite tail of the integral. -/
private lemma rv_evolution_one (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) (f : KFun Ω) :
    evolutionFrom H 0 (Real.exp (-μ) • resolventValue H μ f)
      (fun s => Real.exp (μ * (s - 1)) • f) 1 = resolventValue H μ f := by
  let G : ℝ → KFun Ω := fun s => Real.exp (-μ * s) • H.op s f
  have hi : IntegrableOn G (Ioi 0) := resolvent_integrable H hμ f
  have hi1 : IntegrableOn G (Ioi 1) :=
    hi.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hsplit :
      (∫ s in Ioo (0 : ℝ) 1, G s) + (∫ s in Ioi (1 : ℝ), G s) =
        resolventValue H μ f := by
    have hs := intervalIntegral.integral_interval_add_Ioi hi hi1
    simpa only [resolventValue, G, intervalIntegral.integral_of_le
      (show (0 : ℝ) ≤ 1 by norm_num), integral_Ioc_eq_integral_Ioo] using hs
  have htail : (∫ s in Ioi (1 : ℝ), G s) =
      H.op 1 (Real.exp (-μ) • resolventValue H μ f) := by
    calc
      _ = ∫ s in Ioi (0 : ℝ), G (s + 1) := rv_translate G 1
      _ = ∫ s in Ioi (0 : ℝ), Real.exp (-μ) • H.op 1 (G s) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        change Real.exp (-μ * (s + 1)) • H.op (s + 1) f =
          Real.exp (-μ) • H.op 1 (Real.exp (-μ * s) • H.op s f)
        rw [show s + 1 = 1 + s by ring, H.spec.add 1 s zero_le_one (le_of_lt hs),
          ContinuousLinearMap.comp_apply, show -μ * (1 + s) = -μ + -μ * s by ring,
          Real.exp_add, map_smul, smul_smul]
      _ = _ := by
        rw [integral_smul, (H.op 1).integral_comp_comm hi, map_smul] <;> rfl
  have hprefix : duhamelFrom H 0 (fun s => Real.exp (μ * (s - 1)) • f) 1 =
      ∫ s in Ioo (0 : ℝ) 1, G s := by
    unfold duhamelFrom
    calc
      _ = ∫ s in Ioo (0 : ℝ) 1, G (1 - s) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s _
        change H.op (1 - s) (Real.exp (μ * (s - 1)) • f) =
          Real.exp (-μ * (1 - s)) • H.op (1 - s) f
        rw [map_smul, show μ * (s - 1) = -μ * (1 - s) by ring]
      _ = _ := by
        have he := intervalIntegral.integral_comp_sub_left
          (a := (0 : ℝ)) (b := 1) G 1
        simpa only [sub_self, sub_zero,
          intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
          integral_Ioc_eq_integral_Ioo] using he
  unfold evolutionFrom
  rw [sub_zero, hprefix, ← htail]
  exact (add_comm _ _).trans hsplit

/-- Adding two regular value-space functions preserves homogeneous Neumann data. -/
private lemma rv_neumann_add (hΩ : IsSmoothBoundedDomain Ω φ) {u v : KFun Ω}
    (hu : C1Regular Ω (ambient Ω u)) (hv : C1Regular Ω (ambient Ω v))
    (hbu : NeumannBC Ω φ (ambient Ω u)) (hbv : NeumannBC Ω φ (ambient Ω v)) :
    NeumannBC Ω φ (ambient Ω (u + v)) := by
  have he : EqOn (ambient Ω (u + v))
      (fun x => ambient Ω u x + ambient Ω v x) (closure Ω) := by
    intro x hx
    change ambient Ω (u + v) x = ambient Ω u x + ambient Ω v x
    rw [ambient_apply (u + v) hx, ambient_apply u hx, ambient_apply v hx] <;> rfl
  intro x hx
  have hxc := frontier_subset_closure hx
  change dWithin Ω (ambient Ω (u + v)) x (gradient φ x) = 0
  rw [(within_jets_congr hΩ he).1 hxc]
  change fderivWithin ℝ (fun y => ambient Ω u y + ambient Ω v y)
    (closure Ω) x (gradient φ x) = 0
  rw [fderivWithin_fun_add (uniqueDiffOn_closure hΩ x hxc)
    (hu.1.differentiableOn (by norm_num) x hxc)
    (hv.1.differentiableOn (by norm_num) x hxc),
    ContinuousLinearMap.add_apply, hbu x hx, hbv x hx, add_zero]

/-- E01: continuous inputs have first derivative Hölder traces and Neumann data. -/
theorem resolvent_first_holder (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : KFun Ω,
      C1HolderRegular Ω θ (ambient Ω (resolventValue H μ f)) ∧
      NeumannBC Ω φ (ambient Ω (resolventValue H μ f)) ∧
      c1HolderNorm Ω θ (ambient Ω (resolventValue H μ f)) ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hupgrade⟩ := evolution_first_upgrade hn hΩ H
    (a := 0) (a' := 1 / 2) (b := 1) (by norm_num) (by norm_num) hθ hθ1
  refine ⟨C * (μ⁻¹ + 1), by positivity, ?_⟩
  intro f
  let h : KFun Ω := Real.exp (-μ) • resolventValue H μ f
  let F : ℝ → KFun Ω := fun s => Real.exp (μ * (s - 1)) • f
  have hFc : Continuous F := by
    dsimp only [F]
    fun_prop
  have hFb (s : ℝ) (hs : s ≤ 1) : ‖F s‖ ≤ ‖f‖ := by
    have he : Real.exp (μ * (s - 1)) ≤ 1 := by
      calc
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr
          (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr hs))
        _ = 1 := Real.exp_zero
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg f)
  have hh : ‖h‖ ≤ ‖f‖ / μ := by
    have he : Real.exp (-μ) ≤ 1 := by
      calc
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr hμ.le)
        _ = 1 := Real.exp_zero
    dsimp only [h]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ 1 * ‖resolventValue H μ f‖ :=
        mul_le_mul_of_nonneg_right he (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact rv_value_bound H hμ f
  obtain ⟨hC1, hbound⟩ := hupgrade h F ‖f‖ (norm_nonneg _)
    hFc.continuousOn (fun s hs => hFb s hs.2)
  have ht : (1 : ℝ) ∈ Icc (1 / 2) 1 := by norm_num
  have he : evolutionFrom H 0 h F 1 = resolventValue H μ f :=
    rv_evolution_one H hμ f
  have hr := hC1.1 1 ht
  obtain ⟨hfinite, hb⟩ := hbound 1 ht
  rw [he] at hr hfinite hb
  obtain ⟨_, _, _, hDreg, hDbc⟩ := duhamel_weighted_regular hn hΩ H
    (F := F) (τ := 1) (A := 0) (B := ‖f‖)
    zero_lt_one le_rfl le_rfl (norm_nonneg _) hFc.continuousOn
    (fun s hs => by simpa only [zero_mul, zero_add] using hFb s hs.2)
  have ht' : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have ht1 : (1 : ℝ) ∈ Ioi 0 := Set.mem_Ioi.mpr zero_lt_one
  have hHreg : C1Regular Ω (ambient Ω (H.op 1 h)) :=
    c1Regular_of_contDiffOn hΩ
      (((H.spec.classical h).1 1 ht1).1.of_le (by norm_num))
  have hbc := rv_neumann_add hΩ hHreg (hDreg.1 1 ht')
    (H.spec.neumann 1 zero_lt_one h) (hDbc 1 ht')
  have hRbc : NeumannBC Ω φ (ambient Ω (resolventValue H μ f)) := by
    rw [← he]
    simpa only [evolutionFrom, sub_zero] using hbc
  refine ⟨⟨hr, hfinite⟩, hRbc, ?_⟩
  calc
    _ ≤ C * (‖h‖ + ‖f‖) := hb
    _ ≤ C * (‖f‖ / μ + ‖f‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hh (le_refl ‖f‖)) hC.le
    _ = C * (μ⁻¹ + 1) * ‖f‖ := by
      rw [div_eq_mul_inv]
      ring

/-- E02: Hölder inputs give the classical elliptic inverse on the closure. -/
theorem resolvent_classical (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : KFun Ω,
      HolderRegular Ω η (ambient Ω f) →
      C2Regular Ω (ambient Ω (resolventValue H μ f)) ∧
      NeumannBC Ω φ (ambient Ω (resolventValue H μ f)) ∧
      c2Norm Ω (ambient Ω (resolventValue H μ f)) ≤
        C * holderNorm Ω η (ambient Ω f) ∧
      ∀ x ∈ closure Ω,
        μ * ambient Ω (resolventValue H μ f) x -
          lapWithin Ω (ambient Ω (resolventValue H μ f)) x = ambient Ω f x := by
  sorry

/-- E02: uniqueness follows from the existing Neumann sup estimate. -/
theorem resolvent_classical_unique (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hη1 : η < 1)
    {f : KFun Ω} (hf : HolderRegular Ω η (ambient Ω f))
    {w : Scalar n} (hw : C2Regular Ω w) (hbc : NeumannBC Ω φ w)
    (heq : ∀ x ∈ Ω, μ * w x - Δ w x = ambient Ω f x) :
    EqOn w (ambient Ω (resolventValue H μ f)) (closure Ω) := by
  obtain ⟨_, _, hR⟩ := resolvent_classical hn hΩ H hμ hη hη1
  obtain ⟨hreg, hbcR, _, heqR⟩ := hR f hf
  let u : Scalar n := ambient Ω (resolventValue H μ f)
  change C2Regular Ω u at hreg
  change NeumannBC Ω φ u at hbcR
  change ∀ x ∈ closure Ω, μ * u x - lapWithin Ω u x = ambient Ω f x at heqR
  have hdiff : ContDiffOn ℝ 2 (w - u) (closure Ω) := hw.1.sub hreg.1
  have hbcDiff : NeumannBC Ω φ (w - u) := by
    intro x hx
    have hxc := frontier_subset_closure hx
    change fderivWithin ℝ (w - u) (closure Ω) x (gradient φ x) = 0
    rw [fderivWithin_sub (uniqueDiffOn_closure hΩ x hxc)
      (hw.1.differentiableOn (by norm_num) x hxc)
      (hreg.1.differentiableOn (by norm_num) x hxc),
      ContinuousLinearMap.sub_apply, hbc x hx, hbcR x hx, sub_zero]
  have hF : ∀ x ∈ Ω, |μ * (w - u) x - Δ (w - u) x| ≤ 0 := by
    intro x hx
    have hN : closure Ω ∈ 𝓝 x :=
      mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
    have hwAt := (hw.1 x (subset_closure hx)).contDiffAt hN
    have huAt := (hreg.1 x (subset_closure hx)).contDiffAt hN
    rw [hwAt.laplacian_sub huAt]
    change |μ * (w x - u x) - (Δ w x - Δ u x)| ≤ 0
    have he := heqR x (subset_closure hx)
    rw [lapWithin_eq_laplacian hΩ hreg hx] at he
    have hz : μ * (w x - u x) - (Δ w x - Δ u x) = 0 := by
      linarith only [heq x hx, he]
    rw [hz, abs_zero]
  intro x hx
  have hb := neumann_abs_le hΩ hμ hdiff hbcDiff hF x hx
  have hb' : |w x - u x| ≤ 0 := by simpa only [Pi.sub_apply, zero_div] using hb
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb' (abs_nonneg _)))

/-- E03: first-derivative stability uses only an input value-norm difference. -/
theorem resolvent_c1_difference (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : KFun Ω,
      c1Norm Ω (ambient Ω (resolventValue H μ f - resolventValue H μ g)) ≤
        C * ‖f - g‖ := by
  obtain ⟨C, hC, hR⟩ := resolvent_first_holder hn hΩ H
    (θ := 1 / 2) hμ (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro f g
  rw [← rv_sub H hμ f g]
  obtain ⟨hr, _, hb⟩ := hR (f - g)
  exact (c1Holder_controls_c1 hr).2.trans hb

/-- E03: sharp sup stability and a uniform value-Lipschitz bound. -/
theorem resolvent_value_lipschitz (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : KFun Ω,
      ‖resolventValue H μ f - resolventValue H μ g‖ ≤ ‖f - g‖ / μ ∧
      ∀ x y : ↥(closure Ω),
        |(resolventValue H μ f x - resolventValue H μ g x) -
          (resolventValue H μ f y - resolventValue H μ g y)| ≤
            C * ‖f - g‖ * ‖(x : E n) - (y : E n)‖ := by
  obtain ⟨C, hC, hL⟩ := exists_neumann_lipschitz_values hΩ hμ
  obtain ⟨_, _, hclass⟩ := resolvent_classical hn hΩ H
    (η := 1 / 2) hμ (by norm_num) (by norm_num)
  obtain ⟨_, _, hholder⟩ := c1_to_holder_interpolation hΩ
    (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro f g
  constructor
  · rw [← rv_sub H hμ f g]
    exact rv_value_bound H hμ (f - g)
  · intro x y
    change |(resolventValue H μ f - resolventValue H μ g) x -
      (resolventValue H μ f - resolventValue H μ g) y| ≤ _
    rw [← rv_sub H hμ f g]
    let L : KFun Ω →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ x - BoundedContinuousFunction.evalCLM ℝ y
    change |L (resolventValue H μ (f - g))| ≤ _
    have hlim : Tendsto (fun t : ℝ => H.op t (f - g))
        (𝓝[>] (0 : ℝ)) (𝓝 (f - g)) := by
      have hzero : H.op 0 (f - g) = f - g := by
        rw [H.spec.zero] <;> rfl
      have hc : Tendsto (fun t : ℝ => H.op t (f - g))
          (𝓝[Ici (0 : ℝ)] 0) (𝓝 (H.op 0 (f - g))) :=
        H.spec.continuous (f - g) 0 (by simp)
      rw [hzero] at hc
      exact hc.mono_left (nhdsWithin_mono _
        (fun _ ht => Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht))))
    have hlimR : Tendsto (fun t : ℝ => resolventValue H μ (H.op t (f - g)))
        (𝓝[>] (0 : ℝ)) (𝓝 (resolventValue H μ (f - g))) := by
      have hc := ((resolventOperator H hμ).continuous.tendsto (f - g)).comp hlim
      change Tendsto (fun t : ℝ => resolventOperator H hμ (H.op t (f - g)))
        (𝓝[>] (0 : ℝ)) (𝓝 (resolventOperator H hμ (f - g))) at hc
      simpa only [resolventOperator_apply H hμ] using hc
    have hlimL : Tendsto (fun t : ℝ => L (resolventValue H μ (H.op t (f - g))))
        (𝓝[>] (0 : ℝ)) (𝓝 (L (resolventValue H μ (f - g)))) :=
      (L.continuous.tendsto _).comp hlimR
    have hlimAbs : Tendsto
        (fun t : ℝ => |L (resolventValue H μ (H.op t (f - g)))|)
        (𝓝[>] (0 : ℝ)) (𝓝 (|L (resolventValue H μ (f - g))|)) := by
      simpa only [Real.norm_eq_abs] using hlimL.norm
    apply le_of_tendsto hlimAbs
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    let a := H.op t (f - g)
    have hC1 : C1Regular Ω (ambient Ω a) :=
      c1Regular_of_contDiffOn hΩ
        (((H.spec.classical (f - g)).1 t (Set.mem_Ioi.mpr htpos)).1.of_le (by norm_num))
    have ha := (hholder (ambient Ω a) hC1).1
    obtain ⟨hC2, hbc, _, heq⟩ := hclass a ha
    have hF : ∀ z ∈ Ω, |μ * ambient Ω (resolventValue H μ a) z -
        Δ (ambient Ω (resolventValue H μ a)) z| ≤ ‖f - g‖ := by
      intro z hz
      have hzcl := subset_closure hz
      have he := heq z hzcl
      rw [lapWithin_eq_laplacian hΩ hC2 hz] at he
      rw [he, ambient_apply a hzcl]
      have hpt := (BoundedContinuousFunction.norm_coe_le_norm a ⟨z, hzcl⟩).trans
        (H.spec.contractive t htpos.le (f - g))
      simpa only [Real.norm_eq_abs] using hpt
    have hl := hL (ambient Ω (resolventValue H μ a)) ‖f - g‖
      hC2.1 hbc hF x.1 x.2 y.1 y.2
    change |resolventValue H μ a x - resolventValue H μ a y| ≤ _
    simpa only [ambient_apply (resolventValue H μ a) x.2,
      ambient_apply (resolventValue H μ a) y.2] using hl

/-- Value-Lipschitz control bounds the first derivative trace at boundary points too. -/
theorem derivative_trace_of_lipschitz
    (hΩ : IsSmoothBoundedDomain Ω φ) {w : Scalar n}
    (hw : C1Regular Ω w) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |w x - w y| ≤ L * ‖x - y‖) :
    ∀ x ∈ closure Ω, ‖dWithin Ω w x‖ ≤ L := by
  have hinterior : ∀ x ∈ Ω, ‖dWithin Ω w x‖ ≤ L := by
    intro x hx
    rw [dWithin_eq_fderiv hΩ.isOpen w hx]
    exact norm_fderiv_le_of_lipschitz_on_closure hΩ hL hLip hx
  have hcontinuous : ContinuousOn (fun x => ‖dWithin Ω w x‖) (closure Ω) :=
    (hw.1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl).norm
  intro x hx
  exact le_on_closure hinterior hcontinuous continuousOn_const hx

end

end ShenWork.HigherDim.Existence
