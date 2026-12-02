/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import ShenWork.Paper2.SlowChemotaxis.HigherDim.DomainGeometry

/-!
# Interior gradient estimate by reflection of doubled variables

An explicit interior estimate for the Fréchet derivative on a Euclidean ball.
The proof uses the one-dimensional second derivative test, a quadratic
localization, reflection of an orthonormal basis, and compactness.
The source term is never differentiated.
-/

namespace ShenWork.HigherDim

open Set Filter InnerProductSpace Laplacian
open scoped ContDiff Topology BigOperators

/-- Short notation for the Euclidean space used in the private lemmas. -/
private abbrev IGE (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The localized doubled expression, with independent linear, quadratic-distance,
and localization coefficients. -/
private noncomputable def igDouble {n : ℕ} (f : IGE n → ℝ) (c : IGE n)
    (L B K : ℝ) (x y : IGE n) : ℝ :=
  f x - f y -
    (L * ‖x - y‖ - B * ‖x - y‖ ^ 2 + K * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2))

/-- The squared norm along a straight line is a scalar quadratic polynomial. -/
private lemma ig_norm_sq_line {n : ℕ} (x v : IGE n) (t : ℝ) :
    ‖x + t • v‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * inner ℝ x v * t + ‖v‖ ^ 2 * t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- Derivative of a scalar quadratic polynomial. -/
private lemma ig_quad_deriv (a b d t : ℝ) :
    HasDerivAt (fun u : ℝ => a + b * u + d * (u * u)) (b + 2 * d * t) t := by
  have hlin : HasDerivAt (fun u : ℝ => a + b * u) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hsq : HasDerivAt (fun u : ℝ => u * u) (t + t) t := by
    simpa using (hasDerivAt_id t).fun_mul (hasDerivAt_id t)
  exact (hlin.fun_add (hsq.const_mul d)).congr_deriv (by ring)

/-- The derivative polynomial of a quadratic has constant derivative. -/
private lemma ig_quad_second (b d : ℝ) :
    HasDerivAt (fun t : ℝ => b + 2 * d * t) (2 * d) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * d)).const_add b

/-- The separation of reflected lines is locally a positive affine function of
the line parameter. This avoids taking a derivative of the Euclidean norm. -/
private lemma ig_reflected_distance {n : ℕ} {x y e v u : IGE n} {q a : ℝ}
    (hq : 0 < q) (he : ‖e‖ = 1)
    (hxy : x - y = q • e) (hvu : v - u = (2 * a) • e) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖x + t • v - (y + t • u)‖ = q + 2 * a * t := by
  have hcont : Continuous (fun t : ℝ => q + 2 * a * t) := by fun_prop
  have h0 : 0 < q + 2 * a * (0 : ℝ) := by simpa using hq
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < q + 2 * a * t :=
    hcont.continuousAt.eventually (lt_mem_nhds h0)
  filter_upwards [hpos] with t ht
  have hline : x + t • v - (y + t • u) = (q + 2 * a * t) • e := by
    calc
      x + t • v - (y + t • u) = (x - y) + t • (v - u) := by module
      _ = (q + 2 * a * t) • e := by rw [hxy, hvu]; module
  rw [hline, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht]

/-- The exact quadratic representation of the doubled penalty on a pair of unit
directions, when their separation is locally affine. -/
private lemma ig_polynomial_on_lines {n : ℕ} (f : IGE n → ℝ)
    (c x y v u : IGE n) (L B K q a : ℝ)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (hsep : ∀ᶠ t : ℝ in 𝓝 0, ‖x + t • v - (y + t • u)‖ = q + 2 * a * t) :
    ∀ᶠ t : ℝ in 𝓝 0,
      igDouble f c L B K (x + t • v) (y + t • u) =
        f (x + t • v) - f (y + t • u) -
          ((L * q - B * q ^ 2 + K * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2)) +
            (2 * L * a - 4 * B * q * a +
              2 * K * (inner ℝ (x - c) v + inner ℝ (y - c) u)) * t +
            (-4 * B * a ^ 2 + 2 * K) * (t * t)) := by
  filter_upwards [hsep] with t ht
  have hxc : x + t • v - c = (x - c) + t • v := by abel
  have hyc : y + t • u - c = (y - c) + t • u := by abel
  rw [igDouble, ht, hxc, hyc, ig_norm_sq_line (x - c) v t,
    ig_norm_sq_line (y - c) u t, hv, hu]
  ring

/-- The second derivative test on a pair of lines with a polynomial penalty. -/
private lemma ig_line_second_bound {n : ℕ} {f : IGE n → ℝ}
    {x y v u : IGE n} {a b d : ℝ}
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hmax : IsLocalMax (fun t : ℝ =>
      f (x + t • v) - f (y + t • u) - (a + b * t + d * (t * t))) 0) :
    fderiv ℝ (fderiv ℝ f) x v v - fderiv ℝ (fderiv ℝ f) y u u ≤ 2 * d := by
  obtain ⟨hx1, hx2⟩ := line_derivs hfx v
  obtain ⟨hy1, hy2⟩ := line_derivs hfy u
  have hsecond := second_deriv_nonpos_of_isLocalMax hmax
    (by
      filter_upwards [hx1, hy1] with t h1 h2
      exact (h1.fun_sub h2).fun_sub (ig_quad_deriv a b d t))
    ((hx2.fun_sub hy2).fun_sub (ig_quad_second b d))
  linarith only [hsecond]

/-- At a local maximum of the localized doubled expression, reflection of an
orthonormal basis gives the exact Laplacian upper bound. -/
private lemma ig_reflected_trace {n : ℕ} {f : IGE n → ℝ}
    {c x y : IGE n} {L B K : ℝ}
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y) (hxy : x ≠ y)
    (hmax : ∀ᶠ p : IGE n × IGE n in 𝓝 (x, y),
      igDouble f c L B K p.1 p.2 ≤ igDouble f c L B K x y) :
    Δ f x - Δ f y ≤ -8 * B + 4 * (n : ℝ) * K := by
  classical
  set q := ‖x - y‖ with hq
  have hq0 : 0 < q := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set e : IGE n := q⁻¹ • (x - y) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, ← hq, inv_mul_cancel₀ hq0.ne']
  have hxye : x - y = q • e := by
    rw [he, smul_smul, mul_inv_cancel₀ hq0.ne', one_smul]
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) with hb
  set T := (ℝ ∙ e).reflection with hT
  have hTapp : ∀ v : IGE n, -(T v) = v - (2 * inner ℝ e v) • e := by
    intro v
    rw [hT, Submodule.reflection_singleton_apply]
    simp only [hen, RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
    module
  have hnb : ∀ i, ‖b i‖ = 1 := fun i => b.norm_eq_one i
  have hnT : ∀ i, ‖-(T (b i))‖ = 1 := fun i => by
    rw [norm_neg, LinearIsometryEquiv.norm_map, hnb]
  have hi : ∀ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) -
      fderiv ℝ (fderiv ℝ f) y (T (b i)) (T (b i)) ≤
        (-8 * B) * (inner ℝ e (b i)) ^ 2 + 4 * K := by
    intro i
    set v := b i with hv
    set u := -(T v) with hu
    set a : ℝ := inner ℝ e v with ha
    have hvu : v - u = (2 * a) • e := by
      rw [hu, hTapp v, ← ha]
      module
    have hsep := ig_reflected_distance hq0 hen hxye hvu
    let C0 := L * q - B * q ^ 2 + K * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2)
    let C1 := 2 * L * a - 4 * B * q * a +
      2 * K * (inner ℝ (x - c) v + inner ℝ (y - c) u)
    let C2 := -4 * B * a ^ 2 + 2 * K
    have hp : ∀ᶠ t : ℝ in 𝓝 0,
        igDouble f c L B K (x + t • v) (y + t • u) =
          f (x + t • v) - f (y + t • u) - (C0 + C1 * t + C2 * (t * t)) :=
      ig_polynomial_on_lines f c x y v u L B K q a (hnb i) (hnT i) hsep
    have hlocal : IsLocalMax (fun t : ℝ =>
        f (x + t • v) - f (y + t • u) - (C0 + C1 * t + C2 * (t * t))) 0 := by
      have hcont : Continuous (fun t : ℝ => (x + t • v, y + t • u)) := by fun_prop
      have ht : Tendsto (fun t : ℝ => (x + t • v, y + t • u)) (𝓝 0) (𝓝 (x, y)) := by
        simpa using hcont.tendsto 0
      have hzero := hp.self_of_nhds
      filter_upwards [ht.eventually hmax, hp] with t ht1 ht2
      simp only [zero_smul, add_zero] at hzero ⊢
      rw [← hzero, ← ht2]
      exact ht1
    have hs := ig_line_second_bound hfx hfy hlocal
    have huu : fderiv ℝ (fderiv ℝ f) y u u =
        fderiv ℝ (fderiv ℝ f) y (T v) (T v) := by
      simp [hu]
    rw [huu] at hs
    calc
      fderiv ℝ (fderiv ℝ f) x v v -
          fderiv ℝ (fderiv ℝ f) y (T v) (T v) ≤ 2 * C2 := hs
      _ = (-8 * B) * a ^ 2 + 4 * K := by dsimp [C2]; ring
  have hΔx : Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp [iteratedFDeriv_two_apply]
  have hΔy : Δ f y = ∑ i, fderiv ℝ (fderiv ℝ f) y (T (b i)) (T (b i)) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map T)]
    simp [iteratedFDeriv_two_apply]
  have hpars : ∑ i, (inner ℝ e (b i)) ^ 2 = 1 := by
    have h1 := b.sum_sq_norm_inner_left e
    simp only [Real.norm_eq_abs, sq_abs, hen, one_pow] at h1
    exact h1
  rw [hΔx, hΔy, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpars, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin, nsmul_eq_mul]
  ring

/-- Strictly less than the boundary localization cost forces the first point
into the open comparison ball. -/
private lemma ig_inside_of_localization {n : ℕ} {x y c : IGE n} {r K s : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hKr : K * r ^ 2 = 2 * s)
    (hloc : K * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2) < 2 * s) :
    x ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra! hge
  have hsq : r ^ 2 ≤ ‖x - c‖ ^ 2 := pow_le_pow_left₀ hr.le hge 2
  have hcost := mul_le_mul_of_nonneg_left hsq hK
  rw [hKr] at hcost
  have hycost : 0 ≤ K * ‖y - c‖ ^ 2 := mul_nonneg hK (sq_nonneg _)
  rw [mul_add] at hloc
  linarith only [hcost, hycost, hloc]

/-- If the quadratic coefficients dominate the boundary values and their reflected
trace is strictly below the lower Laplacian bound, no positive doubled maximum
exists on the product of closed balls. -/
private lemma ig_double_nonpos {n : ℕ} {f : IGE n → ℝ} {c : IGE n}
    {r s Q L B K : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hLB : 2 * r * B ≤ L) (hKr : K * r ^ 2 = 2 * s)
    (htrace : -8 * B + 4 * (n : ℝ) * K < -2 * Q)
    (hf : ∀ x ∈ Metric.closedBall c r, ContDiffAt ℝ 2 f x)
    (hfs : ∀ x ∈ Metric.closedBall c r, |f x| ≤ s)
    (hfΔ : ∀ x ∈ Metric.closedBall c r, |Δ f x| ≤ Q) :
    ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      igDouble f c L B K x y ≤ 0 := by
  classical
  intro x hx y hy
  by_contra! hbad
  let S : Set (IGE n) := Metric.closedBall c r
  let Ψ : IGE n × IGE n → ℝ := fun p => igDouble f c L B K p.1 p.2
  have hfc : ContinuousOn f S :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn (fun p : IGE n × IGE n => f p.1) (S ×ˢ S) :=
    hfc.comp' continuousOn_fst (fun p hp => hp.1)
  have hc2 : ContinuousOn (fun p : IGE n × IGE n => f p.2) (S ×ˢ S) :=
    hfc.comp' continuousOn_snd (fun p hp => hp.2)
  have hpc : Continuous (fun p : IGE n × IGE n =>
      L * ‖p.1 - p.2‖ - B * ‖p.1 - p.2‖ ^ 2 +
        K * (‖p.1 - c‖ ^ 2 + ‖p.2 - c‖ ^ 2)) := by fun_prop
  have hΨc : ContinuousOn Ψ (S ×ˢ S) := by
    exact (hc1.sub hc2).sub hpc.continuousOn
  have hS : IsCompact S := isCompact_closedBall c r
  have hcS : c ∈ S := Metric.mem_closedBall_self hr.le
  obtain ⟨p, hp, hmax⟩ :=
    (hS.prod hS).exists_isMaxOn ⟨(c, c), ⟨hcS, hcS⟩⟩ hΨc
  have hmax' : ∀ z ∈ S ×ˢ S, Ψ z ≤ Ψ p := isMaxOn_iff.mp hmax
  rcases p with ⟨u, v⟩
  have hu : u ∈ Metric.closedBall c r := hp.1
  have hv : v ∈ Metric.closedBall c r := hp.2
  have hpos : 0 < igDouble f c L B K u v :=
    hbad.trans_le (hmax' (x, y) ⟨hx, hy⟩)
  have huv : u ≠ v := by
    intro heq
    subst v
    have hk : 0 ≤ K * (‖u - c‖ ^ 2 + ‖u - c‖ ^ 2) := by positivity
    have hdiag : igDouble f c L B K u u ≤ 0 := by
      simpa [igDouble] using neg_nonpos.mpr hk
    exact (not_lt_of_ge hdiag) hpos
  have hdist : ‖u - v‖ ≤ 2 * r := by
    have ht := dist_triangle u c v
    rw [dist_comm c v] at ht
    have hd : dist u v ≤ 2 * r := by
      linarith only [ht, Metric.mem_closedBall.mp hu, Metric.mem_closedBall.mp hv]
    simpa only [dist_eq_norm] using hd
  have hpen : 0 ≤ L * ‖u - v‖ - B * ‖u - v‖ ^ 2 := by
    have hBd := mul_le_mul_of_nonneg_right hdist hB
    have hb : 0 ≤ L - B * ‖u - v‖ := by linarith only [hBd, hLB]
    calc
      0 ≤ (L - B * ‖u - v‖) * ‖u - v‖ := mul_nonneg hb (norm_nonneg _)
      _ = L * ‖u - v‖ - B * ‖u - v‖ ^ 2 := by ring
  have hdiff : f u - f v ≤ 2 * s := by
    linarith only [(abs_le.mp (hfs u hu)).2, (abs_le.mp (hfs v hv)).1]
  have hloc : K * (‖u - c‖ ^ 2 + ‖v - c‖ ^ 2) < 2 * s := by
    unfold igDouble at hpos
    linarith only [hpos, hpen, hdiff]
  have hui : u ∈ Metric.ball c r := ig_inside_of_localization hr hK hKr hloc
  have hvi : v ∈ Metric.ball c r := by
    apply ig_inside_of_localization (y := u) hr hK hKr
    linarith only [hloc]
  have hnear1 : ∀ᶠ z : IGE n × IGE n in 𝓝 (u, v), z.1 ∈ Metric.ball c r := by
    have hc : Continuous (fun z : IGE n × IGE n => z.1) := by fun_prop
    exact hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hui)
  have hnear2 : ∀ᶠ z : IGE n × IGE n in 𝓝 (u, v), z.2 ∈ Metric.ball c r := by
    have hc : Continuous (fun z : IGE n × IGE n => z.2) := by fun_prop
    exact hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hvi)
  have hlocal : ∀ᶠ z : IGE n × IGE n in 𝓝 (u, v),
      igDouble f c L B K z.1 z.2 ≤ igDouble f c L B K u v := by
    filter_upwards [hnear1, hnear2] with z hz1 hz2
    exact hmax' z ⟨Metric.ball_subset_closedBall hz1, Metric.ball_subset_closedBall hz2⟩
  have hupper := ig_reflected_trace (hf u hu) (hf v hv) huv hlocal
  have hdu := (abs_le.mp (hfΔ u hu)).1
  have hdv := (abs_le.mp (hfΔ v hv)).2
  linarith only [hupper, htrace, hdu, hdv]

/-- The interior estimate at the centre of a closed comparison ball with
separate bounds on the function and its Laplacian. -/
private lemma ig_bound_at_center {n : ℕ} {f : IGE n → ℝ} {c : IGE n}
    {r s Q : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hQ : 0 ≤ Q)
    (hf : ∀ x ∈ Metric.closedBall c r, ContDiffAt ℝ 2 f x)
    (hfs : ∀ x ∈ Metric.closedBall c r, |f x| ≤ s)
    (hfΔ : ∀ x ∈ Metric.closedBall c r, |Δ f x| ≤ Q) :
    ‖fderiv ℝ f c‖ ≤ 4 * (n : ℝ) * s / r + Q * r := by
  let L0 : ℝ := 4 * (n : ℝ) * s / r + Q * r
  change ‖fderiv ℝ f c‖ ≤ L0
  have hL0 : 0 ≤ L0 := by dsimp [L0]; positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let L := L0 + ε / 2
  let B := L / (4 * r)
  let K := 2 * s / r ^ 2
  have hL : 0 < L := by dsimp [L]; linarith only [hL0, hε]
  have hB : 0 ≤ B := div_nonneg hL.le (by positivity)
  have hK : 0 ≤ K := div_nonneg (by positivity) (sq_nonneg r)
  have hLB : 2 * r * B ≤ L := by
    have heq : 2 * r * B = L / 2 := by
      dsimp [B]
      field_simp [hr.ne']
      ring
    linarith only [heq, hL]
  have hKr : K * r ^ 2 = 2 * s := by
    dsimp [K]
    field_simp [hr.ne']
  have htrace : -8 * B + 4 * (n : ℝ) * K < -2 * Q := by
    have heq : (-8 * B + 4 * (n : ℝ) * K + 2 * Q) * r ^ 2 = -ε * r := by
      dsimp [B, K, L, L0]
      field_simp [hr.ne']
      ring
    by_contra! hn
    have hnon : 0 ≤ (-8 * B + 4 * (n : ℝ) * K + 2 * Q) * r ^ 2 :=
      mul_nonneg (by linarith only [hn]) (sq_nonneg r)
    rw [heq] at hnon
    have hpos := mul_pos hε hr
    linarith only [hnon, hpos]
  have hcmp := ig_double_nonpos hr hB hK hLB hKr htrace hf hfs hfΔ
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr.le
  have hnear : ∀ᶠ x : IGE n in 𝓝 c, K * ‖x - c‖ < ε / 2 := by
    have hcont : Continuous (fun x : IGE n => K * ‖x - c‖) := by fun_prop
    have hzero : K * ‖c - c‖ < ε / 2 := by
      simpa using (by linarith only [hε] : (0 : ℝ) < ε / 2)
    exact hcont.continuousAt.eventually_lt continuousAt_const hzero
  refine norm_fderiv_le_of_lip' ℝ (by linarith only [hL0, hε]) ?_
  filter_upwards [Metric.closedBall_mem_nhds c hr, hnear] with x hx hsmall
  have hxc : f x - f c ≤ L * ‖x - c‖ - B * ‖x - c‖ ^ 2 + K * ‖x - c‖ ^ 2 := by
    simpa [igDouble] using hcmp x hx c hc
  have hcx : f c - f x ≤ L * ‖x - c‖ - B * ‖x - c‖ ^ 2 + K * ‖x - c‖ ^ 2 := by
    simpa [igDouble, norm_sub_rev c x] using hcmp c hc x hx
  have hBs : 0 ≤ B * ‖x - c‖ ^ 2 := mul_nonneg hB (sq_nonneg _)
  have hKs : K * ‖x - c‖ ^ 2 ≤ (ε / 2) * ‖x - c‖ := by
    calc
      K * ‖x - c‖ ^ 2 = (K * ‖x - c‖) * ‖x - c‖ := by ring
      _ ≤ (ε / 2) * ‖x - c‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)
  have hrel : L * ‖x - c‖ + (ε / 2) * ‖x - c‖ = (L0 + ε) * ‖x - c‖ := by
    dsimp [L]
    ring
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hxc, hcx, hBs, hKs, hrel]

/-- Bounding the zeroth-order forcing and the function bounds the Laplacian
without differentiating the forcing. -/
private lemma ig_abs_laplacian {n : ℕ} {w : IGE n → ℝ} {x : IGE n}
    {μ s h : ℝ} (hμ : 0 < μ) (hws : |w x| ≤ s)
    (hwh : |μ * w x - Δ w x| ≤ h) :
    |Δ w x| ≤ μ * s + h := by
  have h1 : |μ * w x| ≤ μ * s := by
    rw [abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hws hμ.le
  have ha := abs_le.mp h1
  have hb := abs_le.mp hwh
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith only [ha.1, ha.2, hb.1, hb.2]

/-- Explicit interior gradient bound in an open Euclidean ball, requiring only
pointwise C² regularity and bounds on the function and its zeroth-order forcing. -/
theorem interior_gradient_bound {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {R μ s h : ℝ}
    (hR : 0 < R) (hμ : 0 < μ) (hs : 0 ≤ s) (hh : 0 ≤ h)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ∀ x ∈ Metric.ball x₀ R, ContDiffAt ℝ 2 w x)
    (hws : ∀ x ∈ Metric.ball x₀ R, |w x| ≤ s)
    (hwh : ∀ x ∈ Metric.ball x₀ R, |μ * w x - Δ w x| ≤ h) :
    ∀ c ∈ Metric.ball x₀ (R / 2), ‖fderiv ℝ w c‖ ≤
      8 * n / R * s + R / 2 * (μ * s + h) := by
  intro c hc
  let r := R / 2
  let Q := μ * s + h
  have hr : 0 < r := by dsimp [r]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hsub : Metric.closedBall c r ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball' (by
      have hdist := Metric.mem_ball.mp hc
      dsimp [r]
      linarith only [hdist])
  have hΔ : ∀ x ∈ Metric.closedBall c r, |Δ w x| ≤ Q :=
    fun x hx => ig_abs_laplacian hμ (hws x (hsub hx)) (hwh x (hsub hx))
  have hb := ig_bound_at_center hr hs hQ
    (fun x hx => hw x (hsub hx)) (fun x hx => hws x (hsub hx)) hΔ
  have heq : 4 * (n : ℝ) * s / r + Q * r =
      8 * (n : ℝ) / R * s + R / 2 * (μ * s + h) := by
    dsimp [r, Q]
    field_simp [hR.ne']
    ring
  rw [heq] at hb
  exact hb

end ShenWork.HigherDim
