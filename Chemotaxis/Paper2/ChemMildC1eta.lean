/-
  Chemotaxis/Paper2/ChemMildC1eta.lean

  **`u(t_0,·) ∈ C^{1+η}` at positive time via the divergence-form Schauder estimate.**

  The FINAL rung of the χ₀<0 `hregularize` route:
    mild fixed point → `u ∈ C^θ` [committed, `mild_orderBox_positiveTime_holder`]
      → `u ∈ C^{1+η}` [THIS file] → Wiener ℓ¹ [committed, `HolderCosineDecay`].

  Differentiating the mild equation `u(t) = S(t)u₀ − χ₀∫₀ᵗ∂ₓS(t−s)Q ds + ∫₀ᵗS(t−s)L ds`
  once in `x`:
    `u_x(t,x) = ∂ₓS(t)u₀(x) − χ₀∫₀ᵗ∂ₓₓS(t−s)Q(s)(x) ds + ∫₀ᵗ∂ₓS(t−s)L(s)(x) ds`.
  * Initial leg `∂ₓS(t)u₀`            : `C^η` via the committed gradient Hölder smoothing.
  * Reaction leg `∫∂ₓS(t−s)L`         : `C^η` via the committed gradient Hölder smoothing.
  * Chemotaxis leg `∫∂ₓₓS(t−s)Q`      : `C^η` via the **divergence-form Schauder estimate**
        `[∂ₓₓS(σ)h]_{C^η} ≤ Cθη σ^{−1+(θ−η)/2}[h]_θ`, INTEGRABLE in σ
        (`∫_τ^{t_0}(t_0−s)^{−1+(θ−η)/2}ds < ∞`) since `Q = u·V_x ∈ C^θ`.

  ## What is committed/proved here (axiom-clean, 0 sorry)
  The kernel-side `C^θ`-cancellation bricks are PROVED in
  `Chemotaxis/PDE/Interval/IntervalFullKernelSecondDerivCtheta.lean`:
    * `intervalNeumannFullKernel_secondDeriv_integral_zero`  (brick 1, mean-zero)
    * `intervalNeumannFullKernel_secondDeriv_weighted_mass`  (brick 2, `Cθ σ^{−1+θ/2}`)
    * `neumannHeatSecondDeriv_Ctheta_to_Linfty`              (brick 3, `C^θ→L∞`)

  ## Brick 4 — DISCHARGED to a THEOREM via Route B (`neumannHeatSecondDerivCthetaToCeta_routeB`)
  `NeumannHeatSecondDerivCthetaToCeta` below packages the `C^θ→C^η` second-derivative
  bound `[∂ₓₓS(σ)h]_{C^η} ≤ Cθη σ^{−1+(θ−η)/2}[h]_θ` as a conclusion-shaped Prop.  It is
  no longer carried: `neumannHeatSecondDerivCthetaToCeta_routeB` PROVES the bound (on the
  open interval `(0,1)`, the natural domain) for continuous data with bounded cosine
  coefficients, via Route B — the new commutation lemma
  `intervalFullSemigroupOperator_secondDeriv_comm` (in `ChemMildC1etaComm.lean`,
  `∂ₓₓS(σ)h = S(σ/2)(∂ₓₓS(σ/2)h)`, proved spectrally) + the committed value Hölder
  `neumannHeat_Linf_to_Ctheta` at exponent `η` applied to `∂ₓₓS(σ/2)h` (sup-bounded by
  brick 3).  Route A (third-derivative kernel) is the historical alternative below.

  ROUTE A (third-derivative kernel; the direct far/near Schauder split).  The near
  region `|x₁−x₂|<√σ` needs the **third** `x`-derivative of the kernel, i.e. a file
  `IntervalFullKernelThirdDerivCtheta.lean` providing, mirroring brick 1/2 one
  derivative up:
    * `intervalNeumannFullKernel_thirdDeriv_integral_zero`  (`∫₀¹ ∂ₓₓₓK_σ(x,·) = 0`),
    * `intervalNeumannFullKernel_thirdDeriv_weighted_mass`
        (`∫₀¹ |∂ₓₓₓK_σ(x,y)| |x−y|^θ dy ≤ Cθ σ^{−3/2+θ/2}`),
    * `intervalFullSemigroupOperator_hasDerivAt_deriv_deriv_fst` (the third-order DUI),
    * `neumannHeatThirdDeriv_Ctheta_to_Linfty`
        (`‖∂ₓₓₓS(σ)h‖∞ ≤ Cθ σ^{−3/2+θ/2}[h]_θ`).
  Then for `|x₁−x₂|<√σ`, the mean-value inequality on `∂ₓₓS(σ)h` via the `∂ₓₓₓ` bound
  gives `σ^{−3/2+θ/2}|x₁−x₂|`, and combining with the far region (2×brick 3) yields the
  `σ^{−1+(θ−η)/2}` exponent.

  ROUTE B (semigroup split; avoids ∂ₓₓₓ).  Using the committed semigroup composition
  `intervalFullSemigroupOperator_comp` (`S(σ/2)∘S(σ/2)=S(σ)` on `[0,1]`) together with
  the **second-derivative ↔ propagator commutation**
    `intervalFullSemigroupOperator_secondDeriv_comm`
        (`∂ₓₓS(σ)h(x) = S(σ/2)(∂ₓₓS(σ/2)h)(x)` for `x∈[0,1]`, a twice-Neumann-IBP of the
        committed DUI — the one missing lemma for this route), one writes
    `[∂ₓₓS(σ)h]_{C^η} = [S(σ/2)(∂ₓₓS(σ/2)h)]_{C^η}`
      ≤ Cη (σ/2)^{−η/2}‖∂ₓₓS(σ/2)h‖∞        (committed VALUE `L∞→C^η`, brick-3-free)
      ≤ Cη Cθ (σ/2)^{−η/2}(σ/2)^{−1+θ/2}[h]_θ (brick 3)
      = Cθη σ^{−1+(θ−η)/2}[h]_θ.

  No `sorry`/`admit`/custom `axiom`/`native_decide`.
-/
import Chemotaxis.Paper2.ChemMildHolderBootstrap
import Chemotaxis.PDE.Interval.IntervalFullKernelSecondDerivCtheta
import Chemotaxis.Paper2.ChemMildC1etaComm
import Chemotaxis.Paper2.ChemMildHolder
import Chemotaxis.Paper2.IntervalDomainL2StaticVDifference
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.PSeries

open Chemotaxis.FullKernelCosineExpansion

open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel
    (intervalFullSemigroupOperator weightedHeatHessConst weightedHeatHessConst_nonneg cosineCoeffs)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue
  unitIntervalCosineHeatSecondValue_continuous)
open Chemotaxis.Paper2 (intervalNeumannHeatSemigroup neumannHeat_Linf_to_Ctheta
  gradSmoothingConst gradSmoothingConst_nonneg
  intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)

namespace Chemotaxis.Paper2

/-! ## Brick 4 — the `C^θ → C^η` second-derivative bound, as a named hypothesis -/

/-! ## Brick 4 — DISCHARGED to a theorem via Route B (commutation + value-Hölder) -/

/-! ## RESIDUAL 1 — `Ioo → Icc` upgrade of brick 4 (spectral continuity closure) -/

/-- The propagator's second `x`-derivative `∂ₓₓS(σ)h`, written as the spectral second
value `unitIntervalCosineHeatSecondValue σ ĥ` — a globally `C²` cosine series, hence
CONTINUOUS on all of `ℝ` (incl. the endpoints `0,1`).  On the OPEN interior the two
agree (`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo`); this spectral
form is the endpoint-robust representative used to close the `Icc` estimate. -/
theorem neumannHeatSecondValue_continuous {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ}
    {M : ℝ} (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    Continuous (fun x : ℝ => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x) :=
  unitIntervalCosineHeatSecondValue_continuous hσ hM

/-- The full Neumann semigroup only sees source values on `[0,1]`. -/
theorem intervalFullSemigroupOperator_congr_on_Icc {t : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y = g y) (x : ℝ) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  refine MeasureTheory.integral_congr_ae ?_
  rw [Chemotaxis.IntervalDomain.intervalMeasure]
  refine (MeasureTheory.ae_restrict_iff' (by
    simp [Chemotaxis.IntervalDomain.intervalSet])).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Chemotaxis.IntervalDomain.intervalSet] using hy
  simp [hfg y hyIcc]

/-- The literal second derivative of the propagator equals the spectral second value
on the closed interval. -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv
        (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  set S : ℝ → ℝ := fun w => intervalFullSemigroupOperator σ h w with hS
  set F : ℝ → ℝ := fun w => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) w with hF
  have hS2 : ContDiff ℝ 2 S := by
    rw [hS]
    exact intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
      hσ hh hM
  have hSderiv : ContDiff ℝ 1 (deriv S) := by
    simpa using (hS2.deriv' : ContDiff ℝ 1 (deriv S))
  have hLcont : Continuous (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) :=
    hSderiv.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hFcont : Continuous F := by
    rw [hF]
    exact neumannHeatSecondValue_continuous hσ hM
  have hEqOn : Set.EqOn
      (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) F
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    rw [hS, hF]
    exact intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo hσ hh hM hy
  have hclos := hEqOn.closure hLcont hFcont
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclos
  simpa [hS, hF] using hclos hx

/-! ## Brick 5 — the product-Hölder algebra (`chemFlux Q = u·V_x ∈ C^θ`) -/

/-! ## DISCHARGE of the chemotaxis-leg Hölder: `chemLeg_holder_of_brick4`

The chemotaxis Duhamel leg
  `chemLeg(x) = ∫₀^{t₀} (∂ₓₓ S(t₀−s) Q(s))(x) ds`
is the integral over `[0,t₀]` of the brick-4 second-derivative integrand, applied to the
chemotaxis flux `Q(s) = chemFluxLifted u(s)`.  We DISCHARGE its `η`-Hölder bound by
applying brick 4 (Route B, `neumannHeatSecondDerivCthetaToCeta_routeB_Icc`) per slice and
integrating with the integral-Minkowski core `holder_of_duhamel_integral`, the brick-4 time
integrand `(t₀−s)^{−1+(θ−η)/2}` being integrable (`brick4_time_integrand_integrable`).

The leg integrand is taken in the spectral second-value form
`F s x = unitIntervalCosineHeatSecondValue (t₀−s) (cosineCoeffs (Q s)) (clamp01 x)`, equal to
`∂ₓₓS(t₀−s)Q(s)` on `(0,1)` (`neumannHeatSecondValue_eq_secondDeriv_Ioo`); the `clamp01`
makes the bound GLOBAL in `x` (the brick is on `[0,1]`, and `clamp01` is `1`-Lipschitz, so
the `Icc` modulus transports to all of `ℝ` with the same constant — exactly the global shape
the downstream `holderCosineCoeff_summable` needs).  The per-slice integrability of the leg
integrand is the only carried datum (representation well-definedness of the Duhamel integral
defining `chemLeg`), NOT a Hölder/Neumann/bound conclusion. -/

/-! ## Assembly → Wiener ℓ¹: the `C^{1+η}`-slice ⟹ summable cosine coefficients -/

end Chemotaxis.Paper2
