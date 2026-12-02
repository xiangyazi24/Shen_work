import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.HeatOperator

/-!
# Quantitative Neumann heat estimates

H03. The estimates are proved first for the explicit construction and then
transported to any NeumannHeat by uniqueness.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

/-- The inserted zero is a member of the set defining the value norm. -/
private lemma he_zero_mem {Y : Type*} [NormedAddCommGroup Y] (f : E n → Y) :
    0 ∈ normValues Ω f := Set.mem_insert 0 _

/-- Finiteness makes the concrete value norm nonnegative. -/
private lemma he_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] {f : E n → Y}
    (hf : ValuesBounded Ω f) : 0 ≤ supNorm Ω f :=
  le_csSup hf (he_zero_mem f)

/-- Every pointwise norm on the closure is bounded by the concrete value norm. -/
private lemma he_norm_le_sup {Y : Type*} [NormedAddCommGroup Y] {f : E n → Y}
    (hf : ValuesBounded Ω f) {x : E n} (hx : x ∈ closure Ω) :
    ‖f x‖ ≤ supNorm Ω f := by
  apply le_csSup hf
  exact Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩

/-- A pointwise bound on a sum controls the corresponding value norm. -/
private lemma he_sup_add_le {Y : Type*} [NormedAddCommGroup Y]
    {f g h : E n → Y} (hf : ValuesBounded Ω f) (hg : ValuesBounded Ω g)
    (he : ∀ x ∈ closure Ω, h x = f x + g x) :
    supNorm Ω h ≤ supNorm Ω f + supNorm Ω g := by
  apply csSup_le ⟨0, he_zero_mem h⟩
  intro z hz
  change z ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖h x‖} at hz
  rcases Set.mem_insert_iff.mp hz with hzero | hmem
  · rw [hzero]
    exact add_nonneg (he_sup_nonneg hf) (he_sup_nonneg hg)
  · obtain ⟨x, hx, rfl⟩ := hmem
    rw [he x hx]
    exact (norm_add_le _ _).trans
      (add_le_add (he_norm_le_sup hf hx) (he_norm_le_sup hg hx))

/-- The first-jet norm of classical data is nonnegative. -/
private lemma he_c1_nonneg {f : Scalar n} (hf : C2Regular Ω f) :
    0 ≤ c1Norm Ω f :=
  add_nonneg (he_sup_nonneg hf.2.1) (he_sup_nonneg hf.2.2.1)

/-- The second-jet norm of classical data is nonnegative. -/
private lemma he_c2_nonneg {f : Scalar n} (hf : C2Regular Ω f) :
    0 ≤ c2Norm Ω f :=
  add_nonneg (he_c1_nonneg hf) (he_sup_nonneg hf.2.2.2)

/-- The Hölder norm dominates the Banach value norm when its seminorm is finite. -/
private lemma he_holder_value_le {θ : ℝ} {f : KFun Ω}
    (hf : HolderFinite Ω θ (ambient Ω f)) :
    ‖f‖ ≤ holderNorm Ω θ (ambient Ω f) := by
  have hs : 0 ≤ holderSeminorm Ω θ (ambient Ω f) :=
    le_csSup hf (Set.mem_insert 0 _)
  unfold holderNorm
  rw [(supNorm_ambient Ω f).2]
  exact le_add_of_nonneg_right hs

/-- The two powers in the first-jet interpolation estimate combine exactly. -/
private lemma he_interp_scale {A t θ : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (hθ1 : θ < 1) :
    (A * t ^ (-(1 / 2 : ℝ))) ^ (1 - θ) *
        (A * t ^ (-1 : ℝ)) ^ θ =
      A * t ^ (-(1 + θ) / 2) := by
  have ha : A ^ (1 - θ) * A ^ θ = A := by
    rcases eq_or_lt_of_le hA with hz | hp
    · have hA0 : A = 0 := hz.symm
      rw [hA0, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hθ1)),
        zero_mul]
    · rw [← Real.rpow_add hp]
      have he : 1 - θ + θ = (1 : ℝ) := by ring
      rw [he, Real.rpow_one]
  rw [Real.mul_rpow hA (Real.rpow_nonneg ht.le _),
    Real.mul_rpow hA (Real.rpow_nonneg ht.le _)]
  calc
    _ = (A ^ (1 - θ) * A ^ θ) *
        ((t ^ (-(1 / 2 : ℝ))) ^ (1 - θ) * (t ^ (-1 : ℝ)) ^ θ) := by ring
    _ = A * t ^ (-(1 + θ) / 2) := by
      rw [ha, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
        ← Real.rpow_add ht]
      have he : -(1 / 2 : ℝ) * (1 - θ) + (-1 : ℝ) * θ =
          -(1 + θ) / 2 := by ring
      rw [he]

/-- The second-order norm is subadditive on classical value-space elements. -/
private lemma he_c2_add (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hg : C2Regular Ω (ambient Ω g)) :
    c2Norm Ω (ambient Ω (f + g)) ≤
      c2Norm Ω (ambient Ω f) + c2Norm Ω (ambient Ω g) := by
  have hu := uniqueDiffOn_closure hΩ
  have hv : EqOn (ambient Ω (f + g))
      (fun x => ambient Ω f x + ambient Ω g x) (closure Ω) := by
    intro x hx
    change ambient Ω (f + g) x = ambient Ω f x + ambient Ω g x
    rw [ambient_apply (f + g) hx, ambient_apply f hx, ambient_apply g hx] <;>
      rfl
  have hd : EqOn (dWithin Ω (ambient Ω (f + g)))
      (fun x => dWithin Ω (ambient Ω f) x + dWithin Ω (ambient Ω g) x)
      (closure Ω) := by
    intro x hx
    calc
      dWithin Ω (ambient Ω (f + g)) x =
          dWithin Ω (fun y => ambient Ω f y + ambient Ω g y) x :=
        (within_jets_congr hΩ hv).1 hx
      _ = _ := fderivWithin_fun_add (hu x hx)
        (hf.1.differentiableOn (by norm_num) x hx)
        (hg.1.differentiableOn (by norm_num) x hx)
  have hfd : DifferentiableOn ℝ (dWithin Ω (ambient Ω f)) (closure Ω) := by
    have hc : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
      hf.1.fderivWithin hu (by norm_num)
    exact hc.differentiableOn (by norm_num)
  have hgd : DifferentiableOn ℝ (dWithin Ω (ambient Ω g)) (closure Ω) := by
    have hc : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω g)) (closure Ω) :=
      hg.1.fderivWithin hu (by norm_num)
    exact hc.differentiableOn (by norm_num)
  have hd2 : EqOn (d2Within Ω (ambient Ω (f + g)))
      (fun x => d2Within Ω (ambient Ω f) x + d2Within Ω (ambient Ω g) x)
      (closure Ω) := by
    intro x hx
    change fderivWithin ℝ (dWithin Ω (ambient Ω (f + g))) (closure Ω) x = _
    rw [fderivWithin_congr' hd hx]
    exact fderivWithin_fun_add (hu x hx) (hfd x hx) (hgd x hx)
  have h0 := he_sup_add_le hf.2.1 hg.2.1 hv
  have h1 := he_sup_add_le hf.2.2.1 hg.2.2.1 hd
  have h2 := he_sup_add_le hf.2.2.2 hg.2.2.2 hd2
  unfold c2Norm c1Norm
  linarith only [h0, h1, h2]

/-- Equality of positive-time spatial outputs forces equality of their time derivatives,
by the actual heat equation on the closure. -/
private lemma he_dt_of_op_eq (H : NeumannHeat Ω φ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {f g : KFun Ω}
    (he : H.op s f = H.op t g) : H.dt s f = H.dt t g := by
  apply BoundedContinuousFunction.ext
  intro x
  have h1 := H.spec.equation s hs f x.1 x.2
  have h2 := H.spec.equation t ht g x.1 x.2
  rw [he] at h1
  rw [ambient_apply (H.dt s f) x.2] at h1
  rw [ambient_apply (H.dt t g) x.2] at h2
  exact h1.trans h2.symm

/-- The second-order size includes the actual time derivative. -/
private def he_secondSize (H : NeumannHeat Ω φ) (t : ℝ) (f : KFun Ω) : ℝ :=
  c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖

/-- The heat equation and the semigroup law transfer the second-order size. -/
private lemma he_second_shift (H : NeumannHeat Ω φ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 ≤ t) (f : KFun Ω) :
    he_secondSize H (s + t) f = he_secondSize H s (H.op t f) := by
  have he : H.op (s + t) f = H.op s (H.op t f) := by
    rw [H.spec.add s t hs.le ht, ContinuousLinearMap.comp_apply]
  have hd := he_dt_of_op_eq H (add_pos_of_pos_of_nonneg hs ht) hs he
  unfold he_secondSize
  rw [he, hd]

/-- The second-order size is subadditive in the initial datum. -/
private lemma he_second_add (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (t : ℝ) (ht : 0 < t) (f g : KFun Ω) :
    he_secondSize H t (f + g) ≤ he_secondSize H t f + he_secondSize H t g := by
  have hf := (H.spec.classical f).1 t ht
  have hg := (H.spec.classical g).1 t ht
  have hc := he_c2_add hΩ hf hg
  have hd := norm_add_le (H.dt t f) (H.dt t g)
  unfold he_secondSize
  rw [map_add, map_add]
  linarith only [hc, hd]

/-- The exact heat family has a quantitative initial trace on Hölder data.
The Volterra correction contributes only a square-root error in the value norm. -/
private lemma he_holder_initial (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ τ K : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ K ∧
      ∀ t ∈ Ioc 0 τ, ∀ f : KFun Ω, HolderFinite Ω θ (ambient Ω f) →
        ‖H.op t f - f‖ ≤ K * t ^ (θ / 2) * holderNorm Ω θ (ambient Ω f) := by
  obtain ⟨D⟩ := exists_parametrix_data hn hΩ
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, hsmall⟩ :=
    correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have hτ1 : τ ≤ 1 := hτT.trans D.bounds.time_le_one
  have hsub : Ioc (0 : ℝ) τ ⊆ Ioc 0 D.T :=
    fun _ ht => ⟨ht.1, ht.2.trans hτT⟩
  have hsub' : Ioc (0 : ℝ) τ ⊆ Ioi 0 := fun _ ht => ht.1
  let A := D.CR / (1 - D.CR * Real.pi * Real.sqrt τ)
  have hA : 0 ≤ A := div_nonneg D.bounds.CR_nonneg (sub_pos.mpr hsmall).le
  obtain ⟨hQc, hQ⟩ := volterraQ_spec hτ D.bounds.CR_nonneg
    (D.bounds.R_continuous.mono hsub')
    (fun t ht => D.bounds.R_bound t (hsub ht)) hsmall
  have hZ : ∀ t ∈ Ioc 0 τ, ‖D.Z t‖ ≤ D.CZ * t ^ (-(0 : ℝ)) := by
    intro t ht
    simpa only [neg_zero, Real.rpow_zero, mul_one] using D.bounds.Z_bound t (hsub ht)
  have hQb : ∀ t ∈ Ioc 0 τ, ‖volterraQ D.R t‖ ≤ A * t ^ (-(1 / 2 : ℝ)) :=
    fun t ht => (hQ t ht).1
  have hconv := opConvolution_integrable_bound
    (A := D.Z) (B := volterraQ D.R) (T := τ)
    (a := D.CZ) (b := A) (p := 0) (q := 1 / 2)
    hτ D.bounds.CZ_nonneg hA (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (D.bounds.Z_continuous.mono hsub') hQc hZ hQb
  obtain ⟨K₀, hK₀, hinit⟩ := D.bounds.Z_holder_initial θ hθ0 hθ1
  let K := K₀ + D.CZ * A * 2
  have hKA : 0 ≤ D.CZ * A * 2 :=
    mul_nonneg (mul_nonneg D.bounds.CZ_nonneg hA) (by norm_num)
  refine ⟨τ, K, hτ, hτ1, add_nonneg hK₀ hKA, ?_⟩
  intro t ht f hf
  let W := holderNorm Ω θ (ambient Ω f)
  have hWf : ‖f‖ ≤ W := he_holder_value_le hf
  have ht1 : t ≤ 1 := ht.2.trans hτ1
  have hb := (hconv t ht).2
  rw [singularBeta_special_values.1] at hb
  have hexp : (1 : ℝ) - 0 - 1 / 2 = 1 / 2 := by norm_num
  rw [hexp] at hb
  have hp : t ^ (1 / 2 : ℝ) ≤ t ^ (θ / 2) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (by linarith only [hθ1])
  have hcorr : ‖opConvolution D.Z (volterraQ D.R) t f‖ ≤
      D.CZ * A * 2 * t ^ (θ / 2) * W := by
    calc
      _ ≤ ‖opConvolution D.Z (volterraQ D.R) t‖ * ‖f‖ :=
        (opConvolution D.Z (volterraQ D.R) t).le_opNorm f
      _ ≤ (D.CZ * A * 2 * t ^ (1 / 2 : ℝ)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ ≤ (D.CZ * A * 2 * t ^ (θ / 2)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hKA) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hWf
        (mul_nonneg hKA (Real.rpow_nonneg ht.1.le _))
  let J := heatFromParametrix hn hΩ D
  have he : H.op t f = correctedHeat D t f := by
    have hHJ := (neumannHeat_unique hn hΩ H J).1 t ht.1.le
    rw [hHJ]
    have hstep : t / ((1 : ℕ) : ℝ) ≤ correctionTime D.T D.CR := by
      simpa only [Nat.cast_one, div_one] using ht.2
    have hh := extendedHeat_subdivision hn hΩ D (k := 1)
      (by norm_num) ht.1.le hstep
    change extendedHeat (correctionTime D.T D.CR) (correctedHeat D) t f = _
    rw [hh]
    simp [opIterate]
  rw [he, correctedHeat, if_neg ht.1.ne', ContinuousLinearMap.add_apply]
  calc
    _ = ‖(D.Z t f - f) + opConvolution D.Z (volterraQ D.R) t f‖ := by
      congr 1
      abel
    _ ≤ ‖D.Z t f - f‖ + ‖opConvolution D.Z (volterraQ D.R) t f‖ :=
      norm_add_le _ _
    _ ≤ K₀ * t ^ (θ / 2) * W + D.CZ * A * 2 * t ^ (θ / 2) * W :=
      add_le_add (hinit t (hsub ht) f hf) hcorr
    _ = K * t ^ (θ / 2) * W := by
      dsimp only [K]
      ring

/-- H03: first and second derivatives, and the actual time derivative. -/
theorem heat_basic_estimates
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 1, ∀ f,
      c1Norm Ω (ambient Ω (H.op t f)) ≤
        C * t ^ (-(1 / 2 : ℝ)) * ‖f‖ ∧
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ ≤
        C * t ^ (-1 : ℝ) * ‖f‖ := by
  sorry

/-- H03: interpolation gives the integrable C to C¹,θ smoothing rate. -/
theorem heat_first_holder_estimate
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 1, ∀ f,
      HolderFinite Ω θ (dWithin Ω (ambient Ω (H.op t f))) ∧
      c1HolderNorm Ω θ (ambient Ω (H.op t f)) ≤
        C * t ^ (-(1 + θ) / 2) * ‖f‖ := by
  obtain ⟨B, hB, hbasic⟩ := heat_basic_estimates hn hΩ H
  obtain ⟨I, hI, hinterp⟩ := c1Holder_interpolation hΩ hθ0 hθ1
  have hIp : 0 < I := lt_of_lt_of_le zero_lt_one hI
  refine ⟨I * B, mul_pos hIp hB, ?_⟩
  intro t ht f
  have hreg := (H.spec.classical f).1 t ht.1
  obtain ⟨hholder, hnorm⟩ := hinterp (ambient Ω (H.op t f)) hreg
  refine ⟨hholder.2, ?_⟩
  let A := B * ‖f‖
  have hA : 0 ≤ A := mul_nonneg hB.le (norm_nonneg _)
  have h1 : c1Norm Ω (ambient Ω (H.op t f)) ≤ A * t ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ B * t ^ (-(1 / 2 : ℝ)) * ‖f‖ := (hbasic t ht f).1
      _ = _ := by dsimp only [A]; ring
  have h2 : c2Norm Ω (ambient Ω (H.op t f)) ≤ A * t ^ (-1 : ℝ) := by
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ B * t ^ (-1 : ℝ) * ‖f‖ := (hbasic t ht f).2
      _ = _ := by dsimp only [A]; ring
  have hp1 := Real.rpow_le_rpow (he_c1_nonneg hreg) h1 (sub_nonneg.mpr hθ1.le)
  have hp2 := Real.rpow_le_rpow (he_c2_nonneg hreg) h2 hθ0.le
  have hp := mul_le_mul hp1 hp2 (Real.rpow_nonneg (he_c2_nonneg hreg) _)
    (Real.rpow_nonneg (mul_nonneg hA (Real.rpow_nonneg ht.1.le _)) _)
  calc
    _ ≤ I * ((c1Norm Ω (ambient Ω (H.op t f))) ^ (1 - θ) *
        (c2Norm Ω (ambient Ω (H.op t f))) ^ θ) := by
      simpa only [mul_assoc] using hnorm
    _ ≤ I * ((A * t ^ (-(1 / 2 : ℝ))) ^ (1 - θ) *
        (A * t ^ (-1 : ℝ)) ^ θ) := mul_le_mul_of_nonneg_left hp hIp.le
    _ = I * B * t ^ (-(1 + θ) / 2) * ‖f‖ := by
      rw [he_interp_scale hA ht.1 hθ1]
      dsimp only [A]
      ring

/-- H03: Hölder cancellation makes the second-derivative singularity integrable. -/
theorem heat_holder_second_estimate
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 1, ∀ f,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ ≤
        C * t ^ (-1 + θ / 2) * holderNorm Ω θ (ambient Ω f) := by
  obtain ⟨B, hB, hbasic⟩ := heat_basic_estimates hn hΩ H
  obtain ⟨τ, K, hτ, hτ1, hK, htrace⟩ := he_holder_initial hn hΩ H hθ0 hθ1
  let a : ℝ := -1 + θ / 2
  let q : ℝ := (2 : ℝ) ^ a
  have ha : a < 0 := by dsimp only [a]; linarith only [hθ1]
  have hq : q < 1 := by
    calc
      q < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ha
      _ = 1 := Real.rpow_zero _
  have hqden : 0 < 1 - q := sub_pos.mpr hq
  let B₀ := B * (τ / 2) ^ (-(θ / 2))
  have hB₀ : 0 ≤ B₀ := mul_nonneg hB.le (Real.rpow_nonneg (by positivity) _)
  let C := B₀ + B * K / (1 - q) + 1
  have hfrac : 0 ≤ B * K / (1 - q) := div_nonneg (mul_nonneg hB.le hK) hqden.le
  have hC : 0 < C := by dsimp only [C]; linarith only [hB₀, hfrac]
  have hCB : B₀ ≤ C := by dsimp only [C]; linarith only [hfrac]
  have hCq : B * K + C * q ≤ C := by
    have hle : B * K / (1 - q) ≤ C := by
      dsimp only [C]
      linarith only [hB₀]
    have hh := (div_le_iff₀ hqden).mp hle
    nlinarith only [hh]
  refine ⟨C, hC, ?_⟩
  intro t ht f hf
  let W := holderNorm Ω θ (ambient Ω f)
  have hWf : ‖f‖ ≤ W := he_holder_value_le hf
  have hW : 0 ≤ W := (norm_nonneg f).trans hWf
  have hb : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ g : KFun Ω,
      he_secondSize H s g ≤ B * s ^ (-1 : ℝ) * ‖g‖ :=
    fun s hs g => (hbasic s hs g).2
  have hbase : ∀ s ∈ Ioc (0 : ℝ) 1, τ / 2 ≤ s →
      he_secondSize H s f ≤ C * s ^ a * W := by
    intro s hs hlow
    have hpow : s ^ (-(θ / 2)) ≤ (τ / 2) ^ (-(θ / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith only [hθ0])
    have hpoweq : s ^ (-1 : ℝ) = s ^ a * s ^ (-(θ / 2)) := by
      rw [← Real.rpow_add hs.1]
      have he : a + -(θ / 2) = (-1 : ℝ) := by dsimp only [a]; ring
      rw [he]
    calc
      _ ≤ B * s ^ (-1 : ℝ) * ‖f‖ := hb s hs f
      _ ≤ B * s ^ (-1 : ℝ) * W :=
        mul_le_mul_of_nonneg_left hWf (mul_nonneg hB.le (Real.rpow_nonneg hs.1.le _))
      _ = B * s ^ (-(θ / 2)) * s ^ a * W := by rw [hpoweq]; ring
      _ ≤ B₀ * s ^ a * W := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB.le)
            (Real.rpow_nonneg hs.1.le _)) hW
      _ ≤ C * s ^ a * W := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg hs.1.le _)) hW
  have hstep : ∀ s ∈ Ioc (0 : ℝ) 1, s < τ / 2 →
      he_secondSize H (s + s) f ≤ C * (s + s) ^ a * W →
      he_secondSize H s f ≤ C * s ^ a * W := by
    intro s hs hlt hnext
    have hsτ : s ∈ Ioc (0 : ℝ) τ := ⟨hs.1, by linarith only [hlt, hτ]⟩
    have hsplit : he_secondSize H s f ≤
        he_secondSize H s (f - H.op s f) + he_secondSize H (s + s) f := by
      have hh := he_second_add hΩ H s hs.1 (f - H.op s f) (H.op s f)
      rw [sub_add_cancel, ← he_second_shift H s s hs.1 hs.1.le f] at hh
      exact hh
    have hdiff : ‖f - H.op s f‖ ≤ K * s ^ (θ / 2) * W := by
      rw [norm_sub_rev]
      exact htrace s hsτ f hf
    have hfirst : he_secondSize H s (f - H.op s f) ≤ (B * K) * s ^ a * W := by
      calc
        _ ≤ B * s ^ (-1 : ℝ) * ‖f - H.op s f‖ := hb s hs _
        _ ≤ B * s ^ (-1 : ℝ) * (K * s ^ (θ / 2) * W) :=
          mul_le_mul_of_nonneg_left hdiff (mul_nonneg hB.le (Real.rpow_nonneg hs.1.le _))
        _ = (B * K) * (s ^ (-1 : ℝ) * s ^ (θ / 2)) * W := by ring
        _ = _ := by rw [← Real.rpow_add hs.1]
    have hdouble : he_secondSize H (s + s) f ≤ C * q * s ^ a * W := by
      calc
        _ ≤ C * (s + s) ^ a * W := hnext
        _ = C * (2 * s) ^ a * W := by
          have he : s + s = 2 * s := by ring
          rw [he]
        _ = _ := by
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hs.1.le]
          dsimp only [q]
          ring
    calc
      _ ≤ _ := hsplit
      _ ≤ (B * K) * s ^ a * W + C * q * s ^ a * W := add_le_add hfirst hdouble
      _ = (B * K + C * q) * s ^ a * W := by ring
      _ ≤ C * s ^ a * W := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCq (Real.rpow_nonneg hs.1.le _)) hW
  have hind : ∀ j : ℕ, ∀ s ∈ Ioc (0 : ℝ) 1, τ / 2 ≤ (j : ℝ) * s →
      he_secondSize H s f ≤ C * s ^ a * W := by
    intro j
    induction j with
    | zero =>
      intro s _ hzero
      norm_num at hzero
      exfalso
      linarith only [hτ, hzero]
    | succ j ih =>
      intro s hs hj
      by_cases hlow : τ / 2 ≤ s
      · exact hbase s hs hlow
      have hlt : s < τ / 2 := lt_of_not_ge hlow
      have hjs : 1 ≤ j := by
        by_contra! hh
        have hj0 : j = 0 := by omega
        norm_num [hj0] at hj
        exact hlow hj
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjs
      have hs2 : s + s ∈ Ioc (0 : ℝ) 1 :=
        ⟨add_pos hs.1 hs.1, by linarith only [hlt, hτ1]⟩
      have hindex : τ / 2 ≤ (j : ℝ) * (s + s) := by
        rw [Nat.cast_succ] at hj
        nlinarith only [hj, mul_nonneg (sub_nonneg.mpr hjR) hs.1.le]
      exact hstep s hs hlt (ih (s + s) hs2 hindex)
  obtain ⟨j, hj⟩ := exists_nat_gt ((τ / 2) / t)
  have hj' : τ / 2 ≤ (j : ℝ) * t := ((div_lt_iff₀ ht.1).mp hj).le
  exact hind j t ht hj'

/-- H03: after one unit of time, the required smoothing norms are uniformly bounded. -/
theorem heat_large_time_estimates
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 1 ≤ t → ∀ f,
      HolderFinite Ω θ (dWithin Ω (ambient Ω (H.op t f))) ∧
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ +
        c1HolderNorm Ω θ (ambient Ω (H.op t f)) ≤ C * ‖f‖ := by
  obtain ⟨B, hB, hbasic⟩ := heat_basic_estimates hn hΩ H
  obtain ⟨A, hA, hholder⟩ := heat_first_holder_estimate hn hΩ H hθ0 hθ1
  refine ⟨B + A, add_pos hB hA, ?_⟩
  intro t ht f
  let g := H.op (t - 1) f
  have hg : ‖g‖ ≤ ‖f‖ := H.spec.contractive (t - 1) (sub_nonneg.mpr ht) f
  have htone : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have he : H.op t f = H.op 1 g := by
    have hh : (1 : ℝ) + (t - 1) = t := by ring
    calc
      H.op t f = H.op (1 + (t - 1)) f := by rw [hh]
      _ = H.op 1 g := by
        rw [H.spec.add 1 (t - 1) zero_le_one (sub_nonneg.mpr ht),
          ContinuousLinearMap.comp_apply]
  have hdt := he_dt_of_op_eq H (zero_lt_one.trans_le ht) zero_lt_one he
  obtain ⟨hfinite, hhold⟩ := hholder 1 htone g
  have hsec := (hbasic 1 htone g).2
  rw [Real.one_rpow, mul_one] at hhold hsec
  rw [he, hdt]
  refine ⟨hfinite, ?_⟩
  calc
    _ ≤ B * ‖g‖ + A * ‖g‖ := add_le_add hsec hhold
    _ = (B + A) * ‖g‖ := by ring
    _ ≤ (B + A) * ‖f‖ := mul_le_mul_of_nonneg_left hg (add_nonneg hB.le hA.le)

end ShenWork.HigherDim.Existence
