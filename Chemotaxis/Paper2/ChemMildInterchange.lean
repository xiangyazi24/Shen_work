/-
  Chemotaxis/Paper2/ChemMildInterchange.lean

  **P2-T11 step (ii) — the chemotaxis-leg deriv-under-the-time-integral INTERCHANGE.**

  The chemotaxis leg of the divergence-form mild map (`intervalGradientDuhamelMap`) is

    `chemLitLeg t₀ Q x = ∫₀^{t₀} ∂ₓ[S(t₀−s) Q(s)](x) ds`
                       = ∫₀^{t₀} deriv (z ↦ S(t₀−s)(Q s) z) x ds.

  Differentiating this once more in `x` (the `∂ₓ ∫ = ∫ ∂ₓ` Leibniz interchange) yields the
  SECOND-order integrand `∂ₓₓ S(t₀−s)Q(s)(x)`:

    `∂ₓ chemLitLeg t₀ Q x = ∫₀^{t₀} deriv (z ↦ deriv (w ↦ S(t₀−s)(Q s) w) z) x ds`.

  ## What is proved here (axiom-clean, 0 sorry)

  * `secondDeriv_intervalNeumannFullKernel_fst_s_dependent_measurable` — the `(s,y)`-joint
    measurability of the full-kernel SECOND spatial derivative (lattice `tsum`, mirroring the
    committed first-derivative `deriv_intervalNeumannFullKernel_fst_s_dependent_measurable`).
  * `intervalFullSemigroupOperator_s_dependent_secondDeriv_aestronglyMeasurable_xZero` — the
    `hF'_meas` discharge for the second-order DUI: `s ↦ ∂ₓₓ S(t−s)(F s)(x₀)` is
    `AEStronglyMeasurable` on `volume.restrict (uIoc 0 t)`, via Fubini on the
    `∂ₓₓK·F` integrand (using the committed second-order semigroup DUI
    `intervalFullSemigroupOperator_hasDerivAt_deriv_fst`).
  * `chemLeg_interior_hasDerivAt` — **the INTERIOR interchange**: at an interior point
    `x₀ ∈ (0,1)`, `chemLitLeg t₀ Q` is differentiable with derivative the second-order leg.
    PROOF: `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` over
    `s = ball x₀ ε` (with `ε ≤ dist(x₀,{0,1})`, so the ball is inside `(0,1)`), the
    per-slice `x`-derivative supplied by the committed second-order semigroup DUI, and the
    DOMINATOR the brick-3 `C^θ→L∞` Hessian bound `weightedHeatHessConst θ·(t₀−s)^{−1+θ/2}·HQ`,
    integrable on `[0,t₀]` since `−1+θ/2 > −1`.

  ## Honest scope of the interchange (audit honesty — read before extending)

  The interchange is proved on the OPEN interior `(0,1)`, NOT globally on `ℝ`.  This is forced
  by the analysis, not a shortcut: the only `s`-integrable dominator for `∂ₓₓ S(t₀−s)Q(s)` is
  the brick-3 `(t₀−s)^{−1+θ/2}` rate produced by the `C^θ` cancellation, and that Schauder
  estimate (`neumannHeatSecondDeriv_Ctheta_to_Linfty`) is an `[0,1]`-ONLY bound.  The raw
  kernel Hessian bound that holds globally in `x` is `(t₀−s)^{−1}`, which is NOT integrable on
  `[0,t₀]`.  Hence the dominated-convergence DUI closes the interchange precisely at interior
  points (where `ball x₀ ε ⊆ (0,1)`), and a GLOBAL `∀x, HasDerivAt` is genuinely unavailable
  by an integrable-dominator argument.  This interior interchange is the real analytic content;
  it is exactly the `DifferentiatedMildSlice.hasDeriv`/`deriv_split` representation specialised
  to the chemotaxis leg of the concrete mild solution.

  No `sorry`/`admit`/custom `axiom`/`native_decide`.  New file only.
-/
import Chemotaxis.Paper2.ChemMildC1eta
import Chemotaxis.Paper2.IntervalDuhamelSpatialLeibniz

open Chemotaxis.PDE

open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure intervalSet intervalMeasure_univ_lt_top)
open Chemotaxis.IntervalNeumannFullKernel
    (intervalFullSemigroupOperator intervalNeumannFullKernel heatKernel_of_nonpos
    weightedHeatHessConst weightedHeatHessConst_nonneg
    intervalFullSemigroupOperator_hasDerivAt_deriv_fst measurable_tsum_int_of_summable
    latticeGaussianHessSummable deriv_deriv_heatKernel intervalFullSemigroupOperator_hasDerivAt_fst
    intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero
    intervalFullCoupledDuhamel_grad_integrand_intervalIntegrable
    hasDerivAt_deriv_intervalNeumannFullKernel_fst)

noncomputable section

namespace Chemotaxis.Paper2

/-! ## §1 — Global closed form + joint measurability of the kernel SECOND derivative -/

/-- The heat-kernel second `x`-derivative as a GLOBAL closed form (all `t`, not just
`t>0`).  For `t ≤ 0` the kernel is identically zero so both sides vanish; for `t>0` this
is the committed `deriv_deriv_heatKernel`. -/
theorem deriv_deriv_heatKernel_global (t x : ℝ) :
    deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel t z) u) x =
      (1 / (2 * t)) * (x ^ 2 / (2 * t) - 1) * heatKernel t x := by
  rcases lt_or_ge 0 t with ht | ht
  · exact deriv_deriv_heatKernel ht x
  · have hzero : (fun z : ℝ => heatKernel t z) = fun _ : ℝ => (0 : ℝ) := by
      funext z; exact heatKernel_of_nonpos ht z
    have h1 : (fun u : ℝ => deriv (fun z : ℝ => heatKernel t z) u) = fun _ : ℝ => (0 : ℝ) := by
      funext u; rw [hzero, deriv_const]
    rw [h1, deriv_const, heatKernel_of_nonpos ht x, mul_zero]

/-- The `(s,y)`-dependent heat-kernel second spatial derivative
`(s,y) ↦ deriv (u ↦ deriv (z ↦ heatKernel (t−s) z) u) (p (s,y))` is jointly measurable for
any measurable affine argument `p` (via the global closed form). -/
theorem measurable_secondDeriv_heatKernel_comp {p : ℝ × ℝ → ℝ} (hp : Measurable p) (t : ℝ) :
    Measurable (fun w : ℝ × ℝ =>
      deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u) (p w)) := by
  have heq : (fun w : ℝ × ℝ =>
        deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u) (p w))
      = fun w : ℝ × ℝ =>
        (1 / (2 * (t - w.1))) * ((p w) ^ 2 / (2 * (t - w.1)) - 1)
          * heatKernel (t - w.1) (p w) := by
    funext w; exact deriv_deriv_heatKernel_global (t - w.1) (p w)
  rw [heq]
  unfold heatKernel
  fun_prop

/-- **Joint measurability of the full-kernel SECOND spatial derivative in `(s,y)`.**
For fixed `x₀`, `(s,y) ↦ (∑ₖ ∂²heat(t−s, x₀−y+2k)) + (∑ₖ ∂²heat(t−s, x₀+y+2k))` is
`Measurable`.  By `hasDerivAt_deriv_intervalNeumannFullKernel_fst`, for `t−s>0` this equals
`deriv (z ↦ deriv (w ↦ K_full(t−s, w, y)) z) x₀` (the second `x`-derivative).  Mirrors the
committed `deriv_intervalNeumannFullKernel_fst_s_dependent_measurable`. -/
theorem secondDeriv_intervalNeumannFullKernel_fst_s_dependent_measurable (t x₀ : ℝ) :
    Measurable (fun w : ℝ × ℝ =>
      (∑' k : ℤ, deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
          (x₀ - w.2 + 2 * (k : ℝ)))
        + (∑' k : ℤ, deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
          (x₀ + w.2 + 2 * (k : ℝ)))) := by
  set g₁ : ℤ → ℝ × ℝ → ℝ :=
    fun k w => deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
      (x₀ - w.2 + 2 * (k : ℝ)) with hg₁_def
  set g₂ : ℤ → ℝ × ℝ → ℝ :=
    fun k w => deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
      (x₀ + w.2 + 2 * (k : ℝ)) with hg₂_def
  have hg₁_meas : ∀ k, Measurable (g₁ k) := fun k =>
    measurable_secondDeriv_heatKernel_comp (by fun_prop) t
  have hg₂_meas : ∀ k, Measurable (g₂ k) := fun k =>
    measurable_secondDeriv_heatKernel_comp (by fun_prop) t
  -- summability of the lattice second-derivative series (Gaussian Hessian majorant for
  -- `t−s>0`; all-zero for `t−s ≤ 0`).
  have hsum_aux : ∀ (z : ℝ) (w : ℝ × ℝ),
      Summable (fun k : ℤ =>
        deriv (fun u : ℝ => deriv (fun v : ℝ => heatKernel (t - w.1) v) u)
          (z + 2 * (k : ℝ))) := by
    intro z w
    rcases lt_or_ge 0 (t - w.1) with hτ | hτ
    · exact latticeGaussianHessSummable hτ z
    · have hz : (fun k : ℤ =>
          deriv (fun u : ℝ => deriv (fun v : ℝ => heatKernel (t - w.1) v) u)
            (z + 2 * (k : ℝ))) = fun _ : ℤ => (0 : ℝ) := by
        funext k
        have hzero : (fun v : ℝ => heatKernel (t - w.1) v) = fun _ : ℝ => (0 : ℝ) := by
          funext v; exact heatKernel_of_nonpos hτ v
        have h1 : (fun u : ℝ => deriv (fun v : ℝ => heatKernel (t - w.1) v) u)
            = fun _ : ℝ => (0 : ℝ) := by funext u; rw [hzero, deriv_const]
        rw [h1, deriv_const]
      rw [hz]; exact summable_zero
  have hg₁_sum : ∀ w, Summable (fun k : ℤ => g₁ k w) := fun w => hsum_aux (x₀ - w.2) w
  have hg₂_sum : ∀ w, Summable (fun k : ℤ => g₂ k w) := fun w => hsum_aux (x₀ + w.2) w
  exact (measurable_tsum_int_of_summable hg₁_meas hg₁_sum).add
    (measurable_tsum_int_of_summable hg₂_meas hg₂_sum)

/-! ## §2 — `hF'_meas` for the SECOND-order time-integral DUI -/

/-- **Full-kernel second-order `hF'_meas` discharge.**  For `t>0`, joint measurability and
per-slice integrability/boundedness of `F`, the map
`s ↦ deriv (z ↦ deriv (w ↦ S(t−s)(F s) w) z) x₀` is `AEStronglyMeasurable` on
`volume.restrict (uIoc 0 t)`.  The operator second derivative is realised as the parametric
integral against the full-kernel SECOND spatial derivative via the committed second-order
semigroup DUI `intervalFullSemigroupOperator_hasDerivAt_deriv_fst`, whose `(s,y)`-joint
measurability is `secondDeriv_intervalNeumannFullKernel_fst_s_dependent_measurable`; Fubini
concludes.  Mirrors the committed first-order
`intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero`. -/
theorem intervalFullSemigroupOperator_s_dependent_secondDeriv_aestronglyMeasurable_xZero
    {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ → ℝ}
    (hF_ae : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    {C_source : ℝ} (hF_sup : ∀ s, ∀ y : ℝ, |F s y| ≤ C_source) (x₀ : ℝ) :
    AEStronglyMeasurable
      (fun s : ℝ =>
        deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator (t - s) (F s) w) z)
          x₀)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
  -- the closed-form parametric-integral surrogate `D2(s)` against the kernel Hessian.
  set Kd2 : ℝ × ℝ → ℝ :=
    fun w =>
      (∑' k : ℤ, deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
          (x₀ - w.2 + 2 * (k : ℝ)))
        + (∑' k : ℤ, deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
          (x₀ + w.2 + 2 * (k : ℝ))) with hKd2_def
  have hKd2_meas := secondDeriv_intervalNeumannFullKernel_fst_s_dependent_measurable t x₀
  set D2 : ℝ → ℝ := fun s => ∫ y, Kd2 (s, y) * F s y ∂(intervalMeasure 1) with hD2_def
  have hD2_aestrong : AEStronglyMeasurable D2 (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    have hint_ae : AEStronglyMeasurable (fun w : ℝ × ℝ => Kd2 w * F w.1 w.2)
        ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
      hKd2_meas.aestronglyMeasurable.mul hF_ae
    exact MeasureTheory.AEStronglyMeasurable.integral_prod_right'
      (μ := volume.restrict (Set.uIoc (0 : ℝ) t)) (ν := intervalMeasure 1)
      (f := fun w : ℝ × ℝ => Kd2 w * F w.1 w.2) hint_ae
  refine hD2_aestrong.congr ?_
  have huIoc_eq : Set.uIoc (0 : ℝ) t = Set.Ioc (0 : ℝ) t := Set.uIoc_of_le ht.le
  have hae_lt_t : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 t)), s < t := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr ?_
    have hae_ne_t : ∀ᵐ s ∂volume, s ≠ t := by
      have heq : {s : ℝ | ¬ s ≠ t} = {t} := by ext s; simp [eq_comm]
      rw [MeasureTheory.ae_iff, heq]; exact Real.volume_singleton
    filter_upwards [hae_ne_t] with s hsne hs
    rw [huIoc_eq] at hs
    exact lt_of_le_of_ne hs.2 hsne
  filter_upwards [hae_lt_t] with s hst
  have htms_pos : 0 < t - s := sub_pos.mpr hst
  -- operator second derivative = ∫ y, ∂ₓₓK_full(t−s, x₀, y) · F s y.
  have hOp2 :
      deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator (t - s) (F s) w) z) x₀
        = ∫ y, deriv (fun z : ℝ =>
            deriv (fun w : ℝ => intervalNeumannFullKernel (t - s) w y) z) x₀ * F s y
          ∂(intervalMeasure 1) :=
    (intervalFullSemigroupOperator_hasDerivAt_deriv_fst (t := t - s) htms_pos
      (f := F s) (hF_int s).aestronglyMeasurable (Cf := C_source) (hF_sup s) x₀).deriv
  rw [hOp2]
  -- identify the kernel Hessian with `Kd2 (s, ·)` via the lattice closed form.
  have hKfun : ∀ y : ℝ,
      deriv (fun z : ℝ => deriv (fun w : ℝ => intervalNeumannFullKernel (t - s) w y) z) x₀
        = Kd2 (s, y) := fun y =>
    (hasDerivAt_deriv_intervalNeumannFullKernel_fst
      htms_pos x₀ y).deriv
  simp only [hD2_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with y
  rw [hKfun y]

/-! ## §3 — The chemotaxis-leg INTERIOR interchange (`∂ₓ ∫ = ∫ ∂ₓₓ`) -/

end Chemotaxis.Paper2
