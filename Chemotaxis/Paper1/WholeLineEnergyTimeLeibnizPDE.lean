/-
  Chemotaxis/Paper1/WholeLineEnergyTimeLeibnizPDE.lean

  Whole-line barrier-energy atoms for Paper 1:

  * `wholeLine_timeLeibniz_of_dominated`:
      d/dt (1/2 * ∫ phi^2) = ∫ phi * phi_t,
    from Mathlib dominated differentiation under the whole-line integral.

  * `wholeLine_pdeSubstitution_of_integrable`:
      ∫ phi * phi_t =
        ∫ phi * U_xx - chi * ∫ phi * ∂x(U^m V_x)
          + ∫ phi * U(1-U^alpha),
    from the weighted pointwise PDE identity and integral linearity.

  These mirror Paper-2
  `intervalDomain_l2_half_energy_hL2Time` and
  `intervalDomain_l2_half_energy_hPDEIntegral`, but keep the whole-line
  domination/integrability hypotheses explicit.
-/
import Chemotaxis.Paper1.TravelingWaveDefinitions
import Mathlib.Analysis.Calculus.ParametricIntegral

open Filter MeasureTheory Topology
open scoped Topology

noncomputable section

namespace Chemotaxis.Paper1

/-! ## Barrier profiles and energy terms -/



/-- Whole-line half-energy `1/2 ∫ phi(t,x)^2 dx`. -/
def wholeLineHalfEnergy (phi : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, (1 / 2 : ℝ) * (phi t x) ^ 2



/-- The half-energy integrand. -/
def wholeLineHalfEnergyIntegrand (phi : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (phi t x) ^ 2

/-- The formal time derivative of the half-energy integrand. -/
def wholeLineHalfEnergyIntegrandDeriv
    (phi phi_t : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  phi t x * phi_t t x

/-- Weighted time-derivative term `∫ phi phi_t`. -/
def wholeLineWeightedTimeTerm
    (phi phi_t : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, wholeLineHalfEnergyIntegrandDeriv phi phi_t t x

/-! ## PDE densities and weighted integrals -/








/-! ## timeLeibniz: dominated differentiation under the whole-line integral -/

/-- Whole-line half-energy time derivative from an explicit local dominated
differentiation package.

This is the whole-line mirror of Paper-2
`intervalDomain_l2_half_energy_hL2Time_of_slabContinuous`, with the compact-slab
boundedness already expressed as the explicit integrable envelope `bound`. -/
theorem wholeLine_halfEnergy_hasDerivAt_of_dominated
    {phi phi_t : ℝ → ℝ → ℝ} {t δ : ℝ} {bound : ℝ → ℝ}
    (hδ : 0 < δ)
    (hF_meas :
      ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (wholeLineHalfEnergyIntegrand phi s) volume)
    (hF_int :
      Integrable (wholeLineHalfEnergyIntegrand phi t) volume)
    (hF'_meas :
      AEStronglyMeasurable
        (wholeLineHalfEnergyIntegrandDeriv phi phi_t t) volume)
    (h_bound :
      ∀ᵐ x ∂volume,
        ∀ s ∈ Metric.ball t δ,
          ‖wholeLineHalfEnergyIntegrandDeriv phi phi_t s x‖ ≤ bound x)
    (hbound_int : Integrable bound volume)
    (hphi_hasDeriv :
      ∀ᵐ x ∂volume,
        ∀ s ∈ Metric.ball t δ,
          HasDerivAt (fun r : ℝ => phi r x) (phi_t s x) s) :
    HasDerivAt
      (fun s : ℝ => wholeLineHalfEnergy phi s)
      (wholeLineWeightedTimeTerm phi phi_t t) t := by
  have h_diff :
      ∀ᵐ x ∂volume,
        ∀ s ∈ Metric.ball t δ,
          HasDerivAt
            (fun r : ℝ => wholeLineHalfEnergyIntegrand phi r x)
            (wholeLineHalfEnergyIntegrandDeriv phi phi_t s x) s := by
    filter_upwards [hphi_hasDeriv] with x hx s hs
    have hsq := ((hx s hs).pow 2).const_mul (1 / 2 : ℝ)
    simpa [wholeLineHalfEnergyIntegrand, wholeLineHalfEnergyIntegrandDeriv, pow_one,
      mul_assoc, mul_left_comm, mul_comm] using hsq
  have hmain :
      HasDerivAt
        (fun s : ℝ => ∫ x : ℝ, wholeLineHalfEnergyIntegrand phi s x)
        (∫ x : ℝ, wholeLineHalfEnergyIntegrandDeriv phi phi_t t x) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume)
      (bound := bound)
      (F := wholeLineHalfEnergyIntegrand phi)
      (F' := wholeLineHalfEnergyIntegrandDeriv phi phi_t)
      (x₀ := t)
      (s := Metric.ball t δ)
      (Metric.ball_mem_nhds t hδ)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  simpa [wholeLineHalfEnergy, wholeLineHalfEnergyIntegrand,
    wholeLineWeightedTimeTerm] using hmain




/-! ## pdeSubstitution: pointwise PDE identity plus integral linearity -/







end Chemotaxis.Paper1
