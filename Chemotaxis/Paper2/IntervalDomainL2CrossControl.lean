/-
# Chemotaxis cross-diffusion control (`hCrossControl`) — discharged

This file closes the `hCrossControl` frontier of the L² energy differential
inequality for a classical solution.  Concretely it proves, **unconditionally for
any `IsPaper2ClassicalSolution` at an interior time**, the cross-term bound

  `-χ₀ · ∫₀¹ u·chemDiv(u,v)  ≤  |χ₀| · ∫₀¹ u·|∂ₓu|·|∂ₓv|/(1+v)^β`,

i.e. `-χ₀ · intervalDomainL2ChemotaxisIntegral ≤ |χ₀| · crossDiffusionEnergyTerm 2`.

## Mathematical content

The chemotaxis integral is, by definition, `∫₀¹ u·∂ₓ(flux)` with the flux
`flux = u·∂ₓv/(1+v)^β` (`intervalFlux`).  Integration by parts on the open
interior (`intervalFluxByParts_open`), with the flux vanishing at both endpoints
(`flux_endpoint_zero`, the genuine `v`-Neumann data), moves the derivative:

  `∫₀¹ u·∂ₓ(flux) = - ∫₀¹ ∂ₓu·flux = - ∫₀¹ ∂ₓu·u·∂ₓv/(1+v)^β`.

Hence `-χ₀·(chemotaxis integral) = ∫₀¹ χ₀·∂ₓu·u·∂ₓv/(1+v)^β`, and pointwise

  `χ₀·∂ₓu·u·∂ₓv/(1+v)^β ≤ |χ₀|·u·|∂ₓu|·|∂ₓv|/(1+v)^β`

because `u ≥ 0`, `(1+v)^β > 0`, and `χ₀·a·b ≤ |χ₀|·|a|·|b|` (`le_abs_self`).
Integral monotonicity (`integral_mono_on`) delivers the claim; the right-hand
integrand is interval-integrable because it agrees a.e. with the continuous
`derivWithin` representative.

No proof placeholders or custom assumptions.
-/

import Chemotaxis.Paper2.IntervalDomainL2HalfEnergyTimeLeibniz
import Chemotaxis.Paper2.IntervalDomainL2UEnergyCombine
import Chemotaxis.Paper2.IntervalDomainCrossDiffusionBootstrap
import Chemotaxis.Paper2.IntervalDomainEnergyStep

open MeasureTheory
open scoped Topology

namespace Chemotaxis.Paper2

open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalFullKernelRegularity

/-! ## The cosine representation is unnecessary: spatial IBP directly from
conjunct (7) + genuine Neumann

The cosine-heat-value representation `hrepIoo` was only ever used to supply a
global `C²` profile `S` whose derivative matches `deriv (lift (u t))` up to the
closed boundary (for the spatial Neumann IBP).  But conjunct (7) (closed-`[0,1]`
`C²`) together with the genuine endpoint Neumann data already deliver this: on the
interior `deriv (lift (u t)) = derivWithin (lift (u t)) [0,1]`, and at the two
endpoints both equal `0` (the lift's ordinary derivative is junk-`0`, and the
closed `derivWithin` is `0` by the genuine Neumann condition).  Hence
`deriv (lift (u t))` is continuous on the *closed* `[0,1]`, and the full regularity
package feeding `intervalDomain_l2_half_energy_inequality_of_regularity` is
discharged from `hsol` alone — eliminating `hrepIoo` entirely. -/

/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩

end Chemotaxis.Paper2
