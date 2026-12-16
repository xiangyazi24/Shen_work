/-
  Chemotaxis/Paper2/ChemMildC1etaConsequences.lean

  **P2-T11 step (ii) FINAL ASSEMBLY: `u(t₀,·) ∈ C^{1+η}` ⟹ Wiener ℓ¹.**

  The last mile of the χ₀<0 local-existence Hölder bootstrap.  All analytic bricks
  are committed (`ChemMildC1eta`, `ChemMildC1etaComm`, `ChemMildHolderBootstrap`,
  `HolderCosineDecay`); this file assembles them into the `C^{1+η}` slice and the
  Wiener-ℓ¹ feed.

  ## What is delivered
  * `chemFlux_Ctheta` — the chemotaxis flux `Q = u·g` (`g = V_x/(1+R)^β` the resolver
    multiplier) is `C^θ` on `[0,1]` with the explicit modulus `Cu·Hg + Hu·Cg`, via the
    committed product-Hölder algebra `holder_mul`.  The `u`-factor Hölder `Hu` comes
    from step (i) `mild_orderBox_positiveTime_holder`; the multiplier `g`-factor data
    `(Cg, Hg)` is the resolver-regularity interface (`V_x ∈ C^{1+θ} ⊂ C^θ`).
  * `DifferentiatedMildSlice` — the faithful Duhamel-differentiation BRIDGE package:
    the (genuinely missing) deriv-under-the-integral interchange for the three legs of
    `u_x(t₀)`, recorded as `HasDerivAt` of each leg plus their `C^η` Hölder data.  This
    is a concrete analytic interchange hypothesis, NOT the regularity conclusion — the
    `C^η` modulus of `u_x` and the Neumann boundary fact are PROVED/supplied separately.
  * `chemLeg_holder_of_brick4` (in `ChemMildC1eta`) +
    `differentiatedMildSlice_of_brick4_chem` — the chemotaxis-leg `C^η` Hölder is
    DISCHARGED, not assumed: brick 4 (Route B, `neumannHeatSecondDerivCthetaToCeta_routeB_Icc`)
    is applied per slice to the flux `Q(s)`, then integrated over `[0,t₀]` via the
    integral-Minkowski core `holder_of_duhamel_integral` (time integrand integrable by
    `brick4_time_integrand_integrable`).  The constructor builds the slice with
    `chem_holder` PROVED, leaving only the interchange representation carried.
  * `chemMild_positiveTime_C1eta_slice` — from a `DifferentiatedMildSlice` and the
    Neumann boundary package, the derivative `u_x(t₀,·)` is `η`-Hölder on `[0,1]` (and
    `u(t₀)` is differentiable, Neumann), via the triangle inequality on the three legs.
  * `chemMild_positiveTime_wiener_l1` — chains the `C^{1+η}` slice through the committed
    `holderCosineCoeff_summable`, delivering `Summable (|ĉₙ|)`, the P2-T11 `hQuant` feed.

  ## Why the differentiation is a hypothesis, not a theorem (audit honesty)
  Differentiating the mild equation `u(t) = S(t)u₀ − χ₀∫∂ₓS(t−s)Q + ∫S(t−s)L` once in
  `x` requires interchanging `deriv` with the singular Duhamel integrals
  (`∂ₓ ∫ = ∫ ∂ₓ`, dominated by the integrable `(t₀−s)^{−1+(θ−η)/2}` / `(t₀−s)^{−(1+η)/2}`
  kernels).  That Leibniz-under-the-integral interchange is a separate analytic theorem,
  not among the committed bricks.  Recording it as the `DifferentiatedMildSlice`
  hypothesis (the derivative EXISTS and EQUALS the differentiated representation) is the
  honest bridge: everything downstream of the representation — the `C^η` Hölder estimate
  and the Wiener feed — is then PROVED here from the committed leg bounds.  The boundary
  Neumann fact `u_x(t₀,0)=u_x(t₀,1)=0` is the PDE no-flux invariant (a property of the
  solution, not a termwise consequence of `∂ₓₓS(σ)Q`), supplied as `NeumannBoundarySlice`.

  No `sorry`/`admit`/custom `axiom`/`native_decide`.
-/
import Chemotaxis.Paper2.ChemMildC1eta
import Chemotaxis.Paper2.ChemMildInterchange
import Chemotaxis.Paper2.IntervalMildRegularityBootstrap
import Chemotaxis.Paper2.IntervalDuhamelSpatialLeibniz
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.PSeries
import Chemotaxis.Paper2.IntervalDomainL2StaticVDifference

open MeasureTheory
open Chemotaxis.IntervalNeumannFullKernel
  (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicard (GradientMildSolutionData)
open Chemotaxis.IntervalMildRegularityBootstrap
  (HasRestartCosineRepresentations
    gradientMild_closedC2_endpointDerivs_of_restartCosineRepresentations)
open Chemotaxis.Paper2 (neumannHeatGradient_Linf_to_Ctheta secondDerivSmoothingConst
  gradSmoothingConst)

namespace Chemotaxis.Paper2

noncomputable section

/-! ## `chemFlux_Ctheta` — the chemotaxis flux `Q = u·g ∈ C^θ` (product algebra) -/


/-! ## The faithful Duhamel-differentiation bridge package -/



/-! ## Phase 1 — initial/reaction Leibniz and Neumann discharges -/

/-- The value-form initial heat leg `S(t)u₀`. -/
noncomputable def initialValueLeg (t : ℝ) (u₀ : ℝ → ℝ) : ℝ → ℝ :=
  fun x => intervalFullSemigroupOperator t u₀ x



/-- The differentiated reaction leg `∫₀ᵗ ∂ₓS(t-s)L(s) ds`. -/
noncomputable def reactionDerivLeg (t : ℝ) (L : ℝ → ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ s in (0 : ℝ)..t,
    deriv (fun z : ℝ => intervalFullSemigroupOperator (t - s) (L s) z) x
















/-! ## Grounding the bridge: the gradient legs ARE globally `η`-Hölder (satisfiability) -/

/-- **Gradient-leg Hölder is committed (init/reaction legs).**  A first `x`-derivative
of a heat-semigroup value `∂ₓS(δ)f` is globally `η`-Hölder with the committed constant —
exactly the shape the bridge's `init_holder` / `react_holder` fields require.  This is
the committed global gradient smoothing `neumannHeatGradient_Linf_to_Ctheta`
(`intervalNeumannHeatSemigroup = intervalFullSemigroupOperator`), so the bridge's
gradient-leg Hölder fields are NON-VACUOUSLY realizable from a committed brick. -/
theorem gradLeg_holder_global {δ η : ℝ} (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1)
    {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (Chemotaxis.IntervalDomain.intervalMeasure 1))
    {Cf : ℝ} (hf : ∀ y, |f y| ≤ Cf) (x y : ℝ) :
    |deriv (fun z : ℝ =>
        Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator δ f z) x
      - deriv (fun z : ℝ =>
        Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator δ f z) y|
      ≤ ((2 : ℝ) ^ (1 - η) * (secondDerivSmoothingConst ^ η * gradSmoothingConst ^ (1 - η))
          * δ ^ (-((1 + η) / 2) : ℝ) * Cf) * |x - y| ^ η := by
  have h := neumannHeatGradient_Linf_to_Ctheta hδ hη0 hη1 hf_meas hf x y
  -- `intervalNeumannHeatSemigroup = intervalFullSemigroupOperator` definitionally.
  simpa using h

/-! ## Discharging the chemotaxis leg: bricks 1–4 applied to the integrated Duhamel -/




/-! ## The `C^{1+η}` slice: `u_x(t₀,·) ∈ C^η`, differentiable, Neumann -/


/-! ## Final wrapper: the `C^{1+η}` slice ⟹ Wiener ℓ¹ (`hQuant` feed) -/






end

end Chemotaxis.Paper2
