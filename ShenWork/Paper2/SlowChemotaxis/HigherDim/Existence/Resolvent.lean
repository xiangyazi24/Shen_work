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

/-- The concrete supremum dominates each pointwise norm. -/
private lemma rv_norm_le_sup {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) {x : E n} (hx : x ∈ closure Ω) :
    ‖g x‖ ≤ supNorm Ω g := by
  apply le_csSup hg
  exact Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩

/-- A nonnegative pointwise bound gives the same bound on the concrete supremum. -/
private lemma rv_sup_le {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x ∈ closure Ω, ‖g x‖ ≤ C) :
    supNorm Ω g ≤ C := by
  unfold supNorm
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro v hv
  change v ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖g x‖} at hv
  rcases Set.mem_insert_iff.mp hv with he | he
  · rw [he]
    exact hC
  · obtain ⟨x, hx, rfl⟩ := he
    exact hg x hx

/-- The inserted zero makes the concrete supremum nonnegative. -/
private lemma rv_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] (f : E n → Y) :
    0 ≤ supNorm Ω f := by
  unfold supNorm normValues
  exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩

/-- The zero ambient representative commutes with subtraction. -/
private lemma rv_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp only [Pi.sub_apply, ambient_apply _ hx]
    rfl
  · simp [ambient, hx]

/-- Subtraction preserves classical data and subtracts both derivative traces. -/
private lemma rv_sub_jets (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hg : C2Regular Ω (ambient Ω g)) :
    C2Regular Ω (ambient Ω (f - g)) ∧
      EqOn (dWithin Ω (ambient Ω (f - g)))
        (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) ∧
      EqOn (d2Within Ω (ambient Ω (f - g)))
        (d2Within Ω (ambient Ω f) - d2Within Ω (ambient Ω g)) (closure Ω) := by
  have hu := uniqueDiffOn_closure hΩ
  have hc : ContDiffOn ℝ 2 (ambient Ω (f - g)) (closure Ω) := by
    rw [rv_ambient_sub]
    exact hf.1.sub hg.1
  have hd : EqOn (dWithin Ω (ambient Ω (f - g)))
      (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) := by
    intro x hx
    change fderivWithin ℝ (ambient Ω (f - g)) (closure Ω) x = _
    rw [rv_ambient_sub]
    exact fderivWithin_sub (hu x hx)
      (hf.1.differentiableOn (by norm_num) x hx)
      (hg.1.differentiableOn (by norm_num) x hx)
  refine ⟨c2Regular_of_contDiffOn hΩ hc, hd, ?_⟩
  intro x hx
  have hf' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
    hf.1.fderivWithin hu (by norm_num)
  have hg' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω g)) (closure Ω) :=
    hg.1.fderivWithin hu (by norm_num)
  change fderivWithin ℝ (dWithin Ω (ambient Ω (f - g))) (closure Ω) x = _
  rw [fderivWithin_congr' hd hx]
  exact fderivWithin_sub (hu x hx)
    (hf'.differentiableOn (by norm_num) x hx)
    (hg'.differentiableOn (by norm_num) x hx)

/-- Each pointwise jet is bounded by the full second-jet norm. -/
private lemma rv_point_jets {f : Scalar n} (hf : C2Regular Ω f)
    {x : E n} (hx : x ∈ closure Ω) :
    ‖f x‖ ≤ c2Norm Ω f ∧
      ‖dWithin Ω f x‖ ≤ c2Norm Ω f ∧
      ‖d2Within Ω f x‖ ≤ c2Norm Ω f := by
  have h0 := rv_sup_nonneg (Ω := Ω) f
  have h1 := rv_sup_nonneg (Ω := Ω) (dWithin Ω f)
  have h2 := rv_sup_nonneg (Ω := Ω) (d2Within Ω f)
  unfold c2Norm c1Norm
  exact ⟨by linarith only [rv_norm_le_sup hf.2.1 hx, h1, h2],
    by linarith only [rv_norm_le_sup hf.2.2.1 hx, h0, h2],
    by linarith only [rv_norm_le_sup hf.2.2.2 hx, h0, h1]⟩

/-- A single all-positive-lag estimate controls both the spatial second jet
and the time derivative for spatially Hölder data. -/
private lemma rv_second_holder_all (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ f : KFun Ω,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (H.op r f)) + ‖H.dt r f‖ ≤
        C * (1 + r ^ (-(1 - θ / 2))) * holderNorm Ω θ (ambient Ω f) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := heat_holder_second_estimate hn hΩ H hθ0 hθ1
  obtain ⟨C₁, hC₁, hlarge⟩ := heat_large_time_estimates hn hΩ H hθ0 hθ1
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro r hr f hf
  let W := holderNorm Ω θ (ambient Ω f)
  have hWf : ‖f‖ ≤ W := by
    unfold W holderNorm
    rw [(supNorm_ambient Ω f).2]
    exact le_add_of_nonneg_right (le_csSup hf (Set.mem_insert 0 _))
  have hW : 0 ≤ W := (norm_nonneg _).trans hWf
  have hp : 0 ≤ r ^ (-(1 - θ / 2)) := Real.rpow_nonneg hr.le _
  by_cases h : r ≤ 1
  · have he : -1 + θ / 2 = -(1 - θ / 2) := by ring
    have hb := hsmall r ⟨hr, h⟩ f hf
    rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hC₁.le)
        (le_add_of_nonneg_left zero_le_one) hp (add_nonneg hC₀.le hC₁.le)) hW)
  · obtain ⟨hfin, hb⟩ := hlarge r (le_of_not_ge h) f
    have hnon : 0 ≤ c1HolderNorm Ω θ (ambient Ω (H.op r f)) := by
      unfold c1HolderNorm c1Norm
      exact add_nonneg (add_nonneg (rv_sup_nonneg _) (rv_sup_nonneg _))
        (le_csSup hfin (Set.mem_insert 0 _))
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op r f)) + ‖H.dt r f‖ +
          c1HolderNorm Ω θ (ambient Ω (H.op r f)) := le_add_of_nonneg_right hnon
      _ ≤ C₁ * ‖f‖ := hb
      _ ≤ C₁ * W := mul_le_mul_of_nonneg_left hWf hC₁.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (calc
          C₁ = C₁ * 1 := (mul_one _).symm
          _ ≤ (C₀ + C₁) * (1 + r ^ (-(1 - θ / 2))) :=
            mul_le_mul (le_add_of_nonneg_left hC₀.le)
              (le_add_of_nonneg_right hp) zero_le_one (add_nonneg hC₀.le hC₁.le)) hW

/-- Scalar multiplication commutes with the zero ambient extension. -/
private lemma rv_ambient_smul (c : ℝ) (f : KFun Ω) :
    ambient Ω (c • f) = c • ambient Ω f := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]

/-- A scalar multiple of Hölder data has the corresponding Hölder bound. -/
private lemma rv_holder_smul {η : ℝ} {f : KFun Ω}
    (hf : HolderFinite Ω η (ambient Ω f)) (c : ℝ) :
    HolderFinite Ω η (ambient Ω (c • f)) ∧
      holderNorm Ω η (ambient Ω (c • f)) ≤
        ‖c‖ * holderNorm Ω η (ambient Ω f) := by
  have hs : 0 ≤ holderSeminorm Ω η (ambient Ω f) :=
    le_csSup hf (Set.mem_insert 0 _)
  have hb : ∀ r ∈ holderValues Ω η (ambient Ω (c • f)),
      r ≤ ‖c‖ * holderSeminorm Ω η (ambient Ω f) := by
    intro r hr
    change r ∈ insert 0 {z | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ z = ‖ambient Ω (c • f) x - ambient Ω (c • f) y‖ / ‖x - y‖ ^ η} at hr
    rcases Set.mem_insert_iff.mp hr with hzero | hrest
    · rw [hzero]
      exact mul_nonneg (norm_nonneg _) hs
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hrest
      rw [rv_ambient_smul]
      change ‖c • ambient Ω f x - c • ambient Ω f y‖ / ‖x - y‖ ^ η ≤ _
      rw [← smul_sub, norm_smul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_csSup hf (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩))
        (norm_nonneg c)
  have hb' : holderSeminorm Ω η (ambient Ω (c • f)) ≤
      ‖c‖ * holderSeminorm Ω η (ambient Ω f) :=
    csSup_le ⟨0, Set.mem_insert 0 _⟩ hb
  refine ⟨⟨_, hb⟩, ?_⟩
  unfold holderNorm
  rw [(supNorm_ambient Ω (c • f)).2, (supNorm_ambient Ω f).2, norm_smul, mul_add]
  exact add_le_add (le_refl (‖c‖ * ‖f‖)) hb'

/-- A continuous scalar path times fixed Hölder data is Hölder-norm continuous. -/
private lemma rv_holder_path {η : ℝ} {f : KFun Ω} {I : Set ℝ}
    (hf : HolderFinite Ω η (ambient Ω f)) {a : ℝ → ℝ} (ha : Continuous a) :
    HolderTimeContinuous Ω η I (fun t => a t • f) := by
  refine ⟨fun t _ => (rv_holder_smul hf (a t)).1, ?_⟩
  intro t ht
  let W := holderNorm Ω η (ambient Ω f)
  have hc : Continuous (fun s => ‖a s - a t‖ * W) :=
    (ha.sub continuous_const).norm.mul continuous_const
  have hlim : Tendsto (fun s => ‖a s - a t‖ * W) (𝓝[I] t) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (hc.tendsto t).mono_left (nhdsWithin_le_nhds : 𝓝[I] t ≤ 𝓝 t)
  apply squeeze_zero' ?_ ?_ hlim
  · apply Eventually.of_forall
    intro s
    change 0 ≤ holderNorm Ω η (ambient Ω (a s • f - a t • f))
    rw [← sub_smul]
    unfold holderNorm
    exact add_nonneg (rv_sup_nonneg _)
      (le_csSup (rv_holder_smul hf (a s - a t)).1 (Set.mem_insert 0 _))
  · apply Eventually.of_forall
    intro s
    change holderNorm Ω η (ambient Ω (a s • f - a t • f)) ≤ ‖a s - a t‖ * W
    rw [← sub_smul]
    exact (rv_holder_smul hf (a s - a t)).2

/-- The exponential resolvent orbit solves the mild equation at every positive time. -/
private lemma rv_evolution_scaled (H : NeumannHeat Ω φ) {μ : ℝ}
    (hμ : 0 < μ) (f : KFun Ω) {t : ℝ} (ht : 0 < t) :
    evolutionFrom H 0 (Real.exp (-μ) • resolventValue H μ f)
      (fun s => Real.exp (μ * (s - 1)) • f) t =
        Real.exp (μ * (t - 1)) • resolventValue H μ f := by
  let G : ℝ → KFun Ω := fun s => Real.exp (-μ * s) • H.op s f
  let k : ℝ := Real.exp (μ * (t - 1))
  have hi : IntegrableOn G (Ioi 0) := resolvent_integrable H hμ f
  have hit : IntegrableOn G (Ioi t) := hi.mono_set (Ioi_subset_Ioi ht.le)
  have hsplit : (∫ s in Ioo (0 : ℝ) t, G s) + (∫ s in Ioi t, G s) =
      resolventValue H μ f := by
    have hs := intervalIntegral.integral_interval_add_Ioi hi hit
    simpa only [resolventValue, G, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo] using hs
  have htail0 : (∫ s in Ioi t, G s) =
      Real.exp (-μ * t) • H.op t (resolventValue H μ f) := by
    calc
      _ = ∫ s in Ioi (0 : ℝ), G (s + t) := rv_translate G t
      _ = ∫ s in Ioi (0 : ℝ), Real.exp (-μ * t) • H.op t (G s) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        change Real.exp (-μ * (s + t)) • H.op (s + t) f =
          Real.exp (-μ * t) • H.op t (Real.exp (-μ * s) • H.op s f)
        rw [add_comm s t, H.spec.add t s ht.le (le_of_lt hs),
          ContinuousLinearMap.comp_apply, show -μ * (t + s) = -μ * t + -μ * s by ring,
          Real.exp_add, map_smul, smul_smul]
      _ = _ := by rw [integral_smul, (H.op t).integral_comp_comm hi] <;> rfl
  have htail : k • (∫ s in Ioi t, G s) =
      H.op t (Real.exp (-μ) • resolventValue H μ f) := by
    rw [htail0, smul_smul, map_smul]
    dsimp only [k]
    rw [← Real.exp_add, show μ * (t - 1) + -μ * t = -μ by ring]
  have hreflect : (∫ s in Ioo (0 : ℝ) t, G (t - s)) =
      ∫ s in Ioo (0 : ℝ) t, G s := by
    have he := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) G t
    simpa only [sub_self, sub_zero, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo] using he
  have hprefix : duhamelFrom H 0 (fun s => Real.exp (μ * (s - 1)) • f) t =
      k • (∫ s in Ioo (0 : ℝ) t, G s) := by
    unfold duhamelFrom
    calc
      _ = ∫ s in Ioo (0 : ℝ) t, k • G (t - s) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s _
        change H.op (t - s) (Real.exp (μ * (s - 1)) • f) =
          Real.exp (μ * (t - 1)) • (Real.exp (-μ * (t - s)) • H.op (t - s) f)
        rw [map_smul, smul_smul, ← Real.exp_add,
          show μ * (t - 1) + -μ * (t - s) = μ * (s - 1) by ring]
      _ = _ := by rw [integral_smul, hreflect]
  unfold evolutionFrom
  rw [sub_zero, hprefix, ← htail, ← smul_add,
    add_comm (∫ s in Ioi t, G s) (∫ s in Ioo (0 : ℝ) t, G s), hsplit] <;> rfl

/-- Classical lifting of the exponential orbit at the interior time one. -/
private lemma rv_classical_equation (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hη1 : η < 1)
    (f : KFun Ω) (hf : HolderFinite Ω η (ambient Ω f)) :
    C2Regular Ω (ambient Ω (resolventValue H μ f)) ∧
      NeumannBC Ω φ (ambient Ω (resolventValue H μ f)) ∧
      ∀ x ∈ closure Ω,
        μ * ambient Ω (resolventValue H μ f) x -
          lapWithin Ω (ambient Ω (resolventValue H μ f)) x = ambient Ω f x := by
  let R := resolventValue H μ f
  let h : KFun Ω := Real.exp (-μ) • R
  let a : ℝ → ℝ := fun t => Real.exp (μ * (t - 1))
  let F : ℝ → KFun Ω := fun t => a t • f
  have ha : Continuous a := by
    dsimp only [a]
    fun_prop
  have hFc : Continuous F := ha.smul continuous_const
  have hFθ : HolderTimeContinuous Ω η (Icc 0 2) F := rv_holder_path hf ha
  obtain ⟨_, hC2, _, hbc⟩ := evolution_classical_upgrade hn hΩ H
    (a := 0) (a' := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    hη hη1 h F hFc.continuousOn hFθ
  have h1 : (1 : ℝ) ∈ Icc (1 / 2) 2 := by norm_num
  have he : evolutionFrom H 0 h F 1 = R := rv_evolution_one H hμ f
  have hr := hC2.1 1 h1
  have hb := hbc 1 h1
  rw [he] at hr hb
  obtain ⟨hd, heq⟩ := evolution_classical_equation hn hΩ H
    (a := 0) (b := 2) (by norm_num) hη hη1 h F hFc.continuousOn hFθ
    1 (by norm_num)
  have ha' : HasDerivAt a μ 1 := by
    have hh := (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul μ).exp
    simpa [a] using hh
  have hd' : HasDerivAt (evolutionFrom H 0 h F) (μ • R) 1 := by
    apply (ha'.smul_const R).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact rv_evolution_scaled H hμ f ht
  have hdEq := hd.unique hd'
  have hF1 : F 1 = f := by simp [F, a]
  rw [hdEq, he, hF1] at heq
  refine ⟨hr, hb, ?_⟩
  intro x hx
  have hh := heq x hx
  rw [rv_ambient_smul] at hh
  change μ * ambient Ω R x = lapWithin Ω (ambient Ω R) x + ambient Ω f x at hh
  change μ * ambient Ω R x - lapWithin Ω (ambient Ω R) x = ambient Ω f x
  linarith only [hh]

/-- Both within derivative traces scale linearly on classical data. -/
private lemma rv_smul_jets (hΩ : IsSmoothBoundedDomain Ω φ) {f : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (c : ℝ) :
    C2Regular Ω (ambient Ω (c • f)) ∧
      EqOn (dWithin Ω (ambient Ω (c • f))) (c • dWithin Ω (ambient Ω f)) (closure Ω) ∧
      EqOn (d2Within Ω (ambient Ω (c • f))) (c • d2Within Ω (ambient Ω f)) (closure Ω) := by
  have hu := uniqueDiffOn_closure hΩ
  have hc : ContDiffOn ℝ 2 (ambient Ω (c • f)) (closure Ω) := by
    rw [rv_ambient_smul]
    exact contDiffOn_const.smul hf.1
  have hd : EqOn (dWithin Ω (ambient Ω (c • f)))
      (c • dWithin Ω (ambient Ω f)) (closure Ω) := by
    intro x hx
    change fderivWithin ℝ (ambient Ω (c • f)) (closure Ω) x =
      c • fderivWithin ℝ (ambient Ω f) (closure Ω) x
    rw [rv_ambient_smul]
    exact fderivWithin_const_smul (hu x hx)
      (hf.1.differentiableOn (by norm_num) x hx) c
  refine ⟨c2Regular_of_contDiffOn hΩ hc, hd, ?_⟩
  intro x hx
  have hcd : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
    hf.1.fderivWithin hu (by norm_num)
  change fderivWithin ℝ (dWithin Ω (ambient Ω (c • f))) (closure Ω) x =
    c • fderivWithin ℝ (dWithin Ω (ambient Ω f)) (closure Ω) x
  rw [fderivWithin_congr' hd hx]
  exact fderivWithin_const_smul (hu x hx)
    (hcd.differentiableOn (by norm_num) x hx) c

/-- The classical heat orbit is continuous at each fixed spatial jet evaluation. -/
private lemma rv_trace_cont {Y : Type*} [NormedAddCommGroup Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (f : KFun Ω)
    (J : KFun Ω → Y)
    (hJ : ∀ {u : KFun Ω}, C2Regular Ω (ambient Ω u) →
      ‖J u‖ ≤ c2Norm Ω (ambient Ω u))
    (hsub : ∀ {u v : KFun Ω}, C2Regular Ω (ambient Ω u) →
      C2Regular Ω (ambient Ω v) → J (u - v) = J u - J v) :
    ContinuousOn (fun s => J (H.op s f)) (Ioi 0) := by
  intro t ht
  change Tendsto (fun s => J (H.op s f)) (𝓝[Ioi 0] t) (𝓝 (J (H.op t f)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((H.spec.classical f).2 t ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hu := (H.spec.classical f).1 s hs
  have hv := (H.spec.classical f).1 t ht
  rw [← hsub hu hv]
  exact hJ (rv_sub_jets hΩ hu hv).1

/-- The scalar profile is continuous at strictly positive times. -/
private lemma rv_profile_continuous (μ p : ℝ) :
    ContinuousOn (fun s : ℝ => Real.exp (-μ * s) * (1 + s ^ (-p))) (Ioi 0) := by
  have hec : Continuous (fun s : ℝ => Real.exp (-μ * s)) := by fun_prop
  have hpc : ContinuousOn (fun s : ℝ => s ^ (-p)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun _ hs => Or.inl (ne_of_gt (Set.mem_Ioi.mp hs)))
  exact hec.continuousOn.mul (continuousOn_const.add hpc)

/-- At small lags the exponential weight is at most one. -/
private lemma rv_profile_small_le {μ p s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    ‖Real.exp (-μ * s) * (1 + s ^ (-p))‖ ≤ 1 + s ^ (-p) := by
  have hq : 0 ≤ 1 + s ^ (-p) :=
    add_nonneg zero_le_one (Real.rpow_nonneg hs.le _)
  have hexp : Real.exp (-μ * s) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hs.le)
      _ = 1 := Real.exp_zero
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hq)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp hq

/-- At large lags the inverse power is at most one. -/
private lemma rv_profile_large_le {μ p s : ℝ} (hp0 : 0 ≤ p) (hs : 1 < s) :
    ‖Real.exp (-μ * s) * (1 + s ^ (-p))‖ ≤ Real.exp (-μ * s) * 2 := by
  have hp : s ^ (-p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs.le (neg_nonpos.mpr hp0)
  have hq : 0 ≤ 1 + s ^ (-p) :=
    add_nonneg zero_le_one (Real.rpow_nonneg (zero_lt_one.trans hs).le _)
  have hle : 1 + s ^ (-p) ≤ 2 := by linarith only [hp]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hq)]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- The singular power is integrable on the first unit interval. -/
private lemma rv_profile_small_integrable {μ p : ℝ} (hμ : 0 < μ) (hp1 : p < 1) :
    IntegrableOn (fun s : ℝ => Real.exp (-μ * s) * (1 + s ^ (-p))) (Ioc 0 1) := by
  have hpow : IntervalIntegrable (fun s : ℝ => s ^ (-p)) volume 0 1 :=
    ShenWork.PDE.rpow_neg_intervalIntegrable hp1
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hsum : IntervalIntegrable (fun s : ℝ => 1 + s ^ (-p)) volume 0 1 :=
    hconst.add hpow
  have hi : IntegrableOn (fun s : ℝ => 1 + s ^ (-p)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp hsum
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 :=
    fun _ hs => Set.mem_Ioi.mpr (Set.mem_Ioc.mp hs).1
  have hc := (rv_profile_continuous μ p).mono hsub
  exact hi.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      rv_profile_small_le hμ (p := p) (Set.mem_Ioc.mp hs).1)

/-- The tail is dominated by twice an integrable exponential. -/
private lemma rv_profile_large_integrable {μ p : ℝ} (hμ : 0 < μ) (hp0 : 0 ≤ p) :
    IntegrableOn (fun s : ℝ => Real.exp (-μ * s) * (1 + s ^ (-p))) (Ioi 1) := by
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-μ * s) * 2) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) (1 : ℝ)).mul_const 2
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hc := (rv_profile_continuous μ p).mono hsub
  exact hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      rv_profile_large_le (μ := μ) hp0 (Set.mem_Ioi.mp hs))

/-- The scalar majorant for the full resolvent is integrable, including at zero. -/
private lemma rv_profile_integrable {μ p : ℝ} (hμ : 0 < μ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IntegrableOn (fun s : ℝ => Real.exp (-μ * s) * (1 + s ^ (-p))) (Ioi 0) := by
  have hsplit : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext s
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h0, _⟩ | h1)
      · exact h0
      · exact zero_lt_one.trans h1
    · intro h0
      by_cases h1 : s ≤ 1
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
  rw [← hsplit]
  exact (rv_profile_small_integrable hμ hp1).union (rv_profile_large_integrable hμ hp0)

/-- Two dominated spatial differentiations identify both jets in the interior. -/
private lemma rv_integrated_jets (hΩ : IsSmoothBoundedDomain Ω φ)
    {v : KFun Ω}
    (F : ℝ → KFun Ω) (b : ℝ → ℝ) (hb : IntegrableOn b (Ioi (0 : ℝ)))
    (hreg : ∀ s ∈ Ioi (0 : ℝ), C2Regular Ω (ambient Ω (F s)))
    (hbound : ∀ s ∈ Ioi (0 : ℝ), c2Norm Ω (ambient Ω (F s)) ≤ b s)
    (hc : ContinuousOn F (Ioi (0 : ℝ)))
    (hc1 : ∀ x ∈ Ω, ContinuousOn (fun s => dWithin Ω (ambient Ω (F s)) x)
      (Ioi (0 : ℝ)))
    (hc2 : ∀ x ∈ Ω, ContinuousOn (fun s => d2Within Ω (ambient Ω (F s)) x)
      (Ioi (0 : ℝ)))
    (he : ∀ x ∈ closure Ω, ambient Ω v x =
      ∫ s in Ioi (0 : ℝ), ambient Ω (F s) x) :
    ∀ x ∈ Ω,
      dWithin Ω (ambient Ω v) x =
        (∫ s in Ioi (0 : ℝ), dWithin Ω (ambient Ω (F s)) x) ∧
      d2Within Ω (ambient Ω v) x =
        (∫ s in Ioi (0 : ℝ), d2Within Ω (ambient Ω (F s)) x) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F₀ : E n → ℝ → ℝ := fun x s => ambient Ω (F s) x
  let F₁ : E n → ℝ → E n →L[ℝ] ℝ := fun x s => dWithin Ω (ambient Ω (F s)) x
  let F₂ : E n → ℝ → E n →L[ℝ] (E n →L[ℝ] ℝ) :=
    fun x s => d2Within Ω (ambient Ω (F s)) x
  have hae : ∀ᵐ s ∂μ, s ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hb' : Integrable b μ := hb
  have hpoint : ∀ s ∈ Ioi (0 : ℝ), ∀ x ∈ closure Ω,
      ‖F₀ x s‖ ≤ b s ∧ ‖F₁ x s‖ ≤ b s ∧ ‖F₂ x s‖ ≤ b s := by
    intro s hs x hx
    obtain ⟨h0, h1, h2⟩ := rv_point_jets (hreg s hs) hx
    exact ⟨h0.trans (hbound s hs), h1.trans (hbound s hs),
      h2.trans (hbound s hs)⟩
  have hm0 (x : E n) (hx : x ∈ closure Ω) : AEStronglyMeasurable (F₀ x) μ := by
    have h := (BoundedContinuousFunction.evalCLM ℝ
      (⟨x, hx⟩ : ↥(closure Ω))).continuous.comp_continuousOn hc
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply h.congr
    intro s _
    exact ambient_apply (F s) hx
  have hm1 (x : E n) (hx : x ∈ Ω) : AEStronglyMeasurable (F₁ x) μ :=
    (hc1 x hx).aestronglyMeasurable measurableSet_Ioi
  have hm2 (x : E n) (hx : x ∈ Ω) : AEStronglyMeasurable (F₂ x) μ :=
    (hc2 x hx).aestronglyMeasurable measurableSet_Ioi
  have hi0 (x : E n) (hx : x ∈ closure Ω) : Integrable (F₀ x) μ :=
    hb'.mono' (hm0 x hx) (hae.mono fun s hs => (hpoint s hs x hx).1)
  have hi1 (x : E n) (hx : x ∈ Ω) : Integrable (F₁ x) μ :=
    hb'.mono' (hm1 x hx)
      (hae.mono fun s hs => (hpoint s hs x (subset_closure hx)).2.1)
  have hD1 (x : E n) (hx : x ∈ Ω) :
      HasFDerivAt (fun y => ∫ s, F₀ y s ∂μ) (∫ s, F₁ x s ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := F₁) (s := Ω) (hΩ.isOpen.mem_nhds hx)
    · filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hm0 y (subset_closure hy)
    · exact hi0 x (subset_closure hx)
    · exact hm1 x hx
    · exact hae.mono fun s hs y hy => (hpoint s hs y (subset_closure hy)).2.1
    · exact hb'
    · filter_upwards [hae] with s hs y hy
      have hd := ((hreg s hs).1.differentiableOn (by norm_num)
        y (subset_closure hy)).hasFDerivWithinAt
      exact hd.hasFDerivAt (mem_of_superset (hΩ.isOpen.mem_nhds hy) subset_closure)
  have hE1 (x : E n) (hx : x ∈ Ω) :
      dWithin Ω (ambient Ω v) x = ∫ s, F₁ x s ∂μ := by
    have hEq : ambient Ω v =ᶠ[𝓝 x] (fun y => ∫ s, F₀ y s ∂μ) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact he y (subset_closure hy)
    rw [dWithin_eq_fderiv hΩ.isOpen _ hx, ((hD1 x hx).congr_of_eventuallyEq hEq).fderiv]
  have hD2 (x : E n) (hx : x ∈ Ω) :
      HasFDerivAt (fun y => ∫ s, F₁ y s ∂μ) (∫ s, F₂ x s ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := F₂) (s := Ω) (hΩ.isOpen.mem_nhds hx)
    · filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hm1 y hy
    · exact hi1 x hx
    · exact hm2 x hx
    · exact hae.mono fun s hs y hy => (hpoint s hs y (subset_closure hy)).2.2
    · exact hb'
    · filter_upwards [hae] with s hs y hy
      have hcd : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω (F s))) (closure Ω) :=
        (hreg s hs).1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
      have hd := (hcd.differentiableOn (by norm_num)
        y (subset_closure hy)).hasFDerivWithinAt
      exact hd.hasFDerivAt (mem_of_superset (hΩ.isOpen.mem_nhds hy) subset_closure)
  have hE2 (x : E n) (hx : x ∈ Ω) :
      d2Within Ω (ambient Ω v) x = ∫ s, F₂ x s ∂μ := by
    have hEq : dWithin Ω (ambient Ω v) =ᶠ[𝓝 x] (fun y => ∫ s, F₁ y s ∂μ) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hE1 y hy
    rw [d2Within, fderivWithin_of_mem_nhds
      (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure),
      ((hD2 x hx).congr_of_eventuallyEq hEq).fderiv]
  exact fun x hx => ⟨hE1 x hx, hE2 x hx⟩

/-- An integrable majorant for the jets bounds the norm of their value integral. -/
private lemma rv_integrated_norm (hΩ : IsSmoothBoundedDomain Ω φ)
    {v : KFun Ω} (hv : C2Regular Ω (ambient Ω v))
    (F : ℝ → KFun Ω) (b : ℝ → ℝ) (hb : IntegrableOn b (Ioi 0))
    (hbn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ b s)
    (hreg : ∀ s ∈ Ioi (0 : ℝ), C2Regular Ω (ambient Ω (F s)))
    (hbound : ∀ s ∈ Ioi (0 : ℝ), c2Norm Ω (ambient Ω (F s)) ≤ b s)
    (he : ∀ x ∈ closure Ω, ambient Ω v x =
      ∫ s in Ioi (0 : ℝ), ambient Ω (F s) x)
    (hjets : ∀ x ∈ Ω,
      dWithin Ω (ambient Ω v) x =
        (∫ s in Ioi (0 : ℝ), dWithin Ω (ambient Ω (F s)) x) ∧
      d2Within Ω (ambient Ω v) x =
        (∫ s in Ioi (0 : ℝ), d2Within Ω (ambient Ω (F s)) x)) :
    c2Norm Ω (ambient Ω v) ≤ 3 * (∫ s in Ioi (0 : ℝ), b s) := by
  let B := ∫ s in Ioi (0 : ℝ), b s
  have hB : 0 ≤ B :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi hbn)
  have hpoint (s : ℝ) (hs : s ∈ Ioi 0) (x : E n) (hx : x ∈ closure Ω) :
      ‖ambient Ω (F s) x‖ ≤ b s ∧
      ‖dWithin Ω (ambient Ω (F s)) x‖ ≤ b s ∧
      ‖d2Within Ω (ambient Ω (F s)) x‖ ≤ b s := by
    obtain ⟨h0, h1, h2⟩ := rv_point_jets (hreg s hs) hx
    exact ⟨h0.trans (hbound s hs), h1.trans (hbound s hs), h2.trans (hbound s hs)⟩
  have h0 (x : E n) (hx : x ∈ closure Ω) : ‖ambient Ω v x‖ ≤ B := by
    rw [he x hx]
    exact norm_integral_le_of_norm_le hb
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => (hpoint s hs x hx).1)
  have h1 (x : E n) (hx : x ∈ Ω) : ‖dWithin Ω (ambient Ω v) x‖ ≤ B := by
    rw [(hjets x hx).1]
    exact norm_integral_le_of_norm_le hb
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        (hpoint s hs x (subset_closure hx)).2.1)
  have h2 (x : E n) (hx : x ∈ Ω) : ‖d2Within Ω (ambient Ω v) x‖ ≤ B := by
    rw [(hjets x hx).2]
    exact norm_integral_le_of_norm_le hb
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        (hpoint s hs x (subset_closure hx)).2.2)
  have hc : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω v)) (closure Ω) :=
    hv.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hc2 : ContDiffOn ℝ 0 (d2Within Ω (ambient Ω v)) (closure Ω) :=
    hc.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have h1' : ∀ x ∈ closure Ω, ‖dWithin Ω (ambient Ω v) x‖ ≤ B :=
    le_on_closure h1 hc.continuousOn.norm continuousOn_const
  have h2' : ∀ x ∈ closure Ω, ‖d2Within Ω (ambient Ω v) x‖ ≤ B :=
    le_on_closure h2 hc2.continuousOn.norm continuousOn_const
  unfold c2Norm c1Norm
  change _ ≤ 3 * B
  linarith only [rv_sup_le hB h0, rv_sup_le hB h1', rv_sup_le hB h2']

/-- Both jets of the exponentially weighted heat orbit are continuous for positive lags. -/
private lemma rv_weighted_jet_cont (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (μ : ℝ) (f : KFun Ω) :
    (∀ x ∈ Ω, ContinuousOn
      (fun s => dWithin Ω (ambient Ω (Real.exp (-μ * s) • H.op s f)) x) (Ioi 0)) ∧
    (∀ x ∈ Ω, ContinuousOn
      (fun s => d2Within Ω (ambient Ω (Real.exp (-μ * s) • H.op s f)) x) (Ioi 0)) := by
  have hec : Continuous (fun s : ℝ => Real.exp (-μ * s)) := by fun_prop
  constructor
  · intro x hx
    have hc := rv_trace_cont hΩ H f (fun u => dWithin Ω (ambient Ω u) x)
      (fun hu => (rv_point_jets hu (subset_closure hx)).2.1)
      (fun hu hv => (rv_sub_jets hΩ hu hv).2.1 (subset_closure hx))
    apply (hec.continuousOn.smul hc).congr
    intro s hs
    exact (rv_smul_jets hΩ ((H.spec.classical f).1 s hs)
      (Real.exp (-μ * s))).2.1 (subset_closure hx)
  · intro x hx
    have hc := rv_trace_cont hΩ H f (fun u => d2Within Ω (ambient Ω u) x)
      (fun hu => (rv_point_jets hu (subset_closure hx)).2.2)
      (fun hu hv => (rv_sub_jets hΩ hu hv).2.2 (subset_closure hx))
    apply (hec.continuousOn.smul hc).congr
    intro s hs
    exact (rv_smul_jets hΩ ((H.spec.classical f).1 s hs)
      (Real.exp (-μ * s))).2.2 (subset_closure hx)

/-- The resolvent satisfies the uniform second-order bound on Hölder data. -/
private lemma rv_classical_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : KFun Ω, HolderRegular Ω η (ambient Ω f) →
      C2Regular Ω (ambient Ω (resolventValue H μ f)) →
      c2Norm Ω (ambient Ω (resolventValue H μ f)) ≤
        C * holderNorm Ω η (ambient Ω f) := by
  obtain ⟨C, hC, hheat⟩ := rv_second_holder_all hn hΩ H hη hη1
  let p : ℝ := 1 - η / 2
  let m : ℝ → ℝ := fun s => Real.exp (-μ * s) * (1 + s ^ (-p))
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith only [hη1]
  have hp1 : p < 1 := by dsimp only [p]; linarith only [hη]
  have hm : IntegrableOn m (Ioi 0) := rv_profile_integrable hμ hp0 hp1
  have hm0 (s : ℝ) (hs : s ∈ Ioi 0) : 0 ≤ m s :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (Real.rpow_nonneg hs.le _))
  let M := ∫ s in Ioi (0 : ℝ), m s
  have hM : 0 ≤ M :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi hm0)
  refine ⟨3 * M * C, mul_nonneg (mul_nonneg (by norm_num) hM) hC.le, ?_⟩
  intro f hf hv
  let W := holderNorm Ω η (ambient Ω f)
  have hW : 0 ≤ W := (rv_sup_nonneg (ambient Ω f)).trans (holder_controls_values hf)
  let G : ℝ → KFun Ω := fun s => Real.exp (-μ * s) • H.op s f
  let b : ℝ → ℝ := fun s => m s * (C * W)
  have hb : IntegrableOn b (Ioi 0) := hm.mul_const _
  have hb0 (s : ℝ) (hs : s ∈ Ioi 0) : 0 ≤ b s :=
    mul_nonneg (hm0 s hs) (mul_nonneg hC.le hW)
  have hreg (s : ℝ) (hs : s ∈ Ioi 0) : C2Regular Ω (ambient Ω (G s)) :=
    (rv_smul_jets hΩ ((H.spec.classical f).1 s hs) (Real.exp (-μ * s))).1
  have hbound (s : ℝ) (hs : s ∈ Ioi 0) : c2Norm Ω (ambient Ω (G s)) ≤ b s := by
    have hsc := rv_holder_smul hf.2.2 (Real.exp (-μ * s))
    have hsc' : holderNorm Ω η (ambient Ω (Real.exp (-μ * s) • f)) ≤
        Real.exp (-μ * s) * W := by
      simpa only [Real.norm_of_nonneg (Real.exp_pos _).le, W] using hsc.2
    have hh := hheat s hs (Real.exp (-μ * s) • f) hsc.1
    have he : G s = H.op s (Real.exp (-μ * s) • f) := by
      dsimp only [G]
      rw [map_smul]
    rw [← he] at hh
    calc
      _ ≤ _ + ‖H.dt s (Real.exp (-μ * s) • f)‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C * (1 + s ^ (-p)) *
          holderNorm Ω η (ambient Ω (Real.exp (-μ * s) • f)) := hh
      _ ≤ C * (1 + s ^ (-p)) * (Real.exp (-μ * s) * W) :=
        mul_le_mul_of_nonneg_left hsc'
          (mul_nonneg hC.le (add_nonneg zero_le_one (Real.rpow_nonneg hs.le _)))
      _ = b s := by dsimp only [b, m]; ring
  have hec : Continuous (fun s : ℝ => Real.exp (-μ * s)) := by fun_prop
  have hc : ContinuousOn G (Ioi 0) :=
    hec.continuousOn.smul
      ((H.spec.continuous f).mono
        (fun _ hs => Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hs))))
  obtain ⟨hc1, hc2⟩ := rv_weighted_jet_cont hΩ H μ f
  have he (x : E n) (hx : x ∈ closure Ω) : ambient Ω (resolventValue H μ f) x =
      ∫ s in Ioi (0 : ℝ), ambient Ω (G s) x := by
    let L : KFun Ω →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : ↥(closure Ω))
    calc
      _ = L (∫ s in Ioi (0 : ℝ), G s) := ambient_apply _ hx
      _ = ∫ s in Ioi (0 : ℝ), L (G s) :=
        (L.integral_comp_comm (resolvent_integrable H hμ f)).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioi
        (fun s _ => (ambient_apply (G s) hx).symm)
  have hj := rv_integrated_jets hΩ G b hb hreg hbound hc hc1 hc2 he
  have hnorm := rv_integrated_norm hΩ hv G b hb hb0 hreg hbound he hj
  calc
    _ ≤ 3 * (∫ s in Ioi (0 : ℝ), b s) := hnorm
    _ = (3 * M * C) * W := by
      dsimp only [b]
      rw [integral_mul_const]
      change 3 * (M * (C * W)) = _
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
  obtain ⟨C, hC, hbound⟩ := rv_classical_bound hn hΩ H hμ hη hη1
  refine ⟨C, hC, ?_⟩
  intro f hf
  obtain ⟨hr, hb, heq⟩ := rv_classical_equation hn hΩ H hμ hη hη1 f hf.2.2
  exact ⟨hr, hb, hbound f hf hr, heq⟩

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
