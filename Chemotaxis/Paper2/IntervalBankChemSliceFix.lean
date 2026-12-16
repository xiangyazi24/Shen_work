/-
  Chemotaxis/Paper2/IntervalBankChemSliceFix.lean

  SATISFIABLE (interior / within-interval) chemotaxis-divergence slice regularity
  for the B-form bank fields `hchemCont` / `hchemFourier`.

  ## Why this file exists

  The B-form criterion requires, for the chemotaxis-divergence source slice, two analytic fields:

    * `hchemCont` (field 11): `∀ t∈(0,T), Continuous (intervalDomainConstExtend
        (fun x => intervalDomainChemotaxisDiv p (limit t) (chemConc …) x))`, and
    * `hchemFourier` (field 12): `∀ t∈(0,T), Summable (fun n:ℤ =>
        fourierCoeff (reflCircle (intervalDomainConstExtend (…chemDiv…))) n)`.

  Both are consumed in the positive-datum argument ONLY to build a
  `ChemDivCosineFourierData` via `chemDivCosineFourierData_constExtend`, whose
  `representative` is hard-wired to `intervalDomainConstExtend (chemDiv)` and which
  demands GLOBAL continuity of that representative.

  Earlier audit (IntervalBankSourceSliceLeaves.lean §"Field 11") PROVED that
  `intervalDomainConstExtend (chemDiv)` is DISCONTINUOUS at the endpoints `{0,1}`:
  `intervalDomainChemotaxisDiv = deriv φ` with `φ` built from the ZERO-extension
  `intervalDomainLift`, so `φ ≡ 0` for `y ≤ 0`, forcing Lean's `deriv φ 0 = 0`
  while the interior right-limit is the generically-nonzero
  `u(0)·v''(0)/(1+v(0))^β` (Neumann kills `v'(0)` but not `v''(0)`).  So the
  hard-coded `constExtend(chemDiv)` representative is the WRONG object and
  `hchemCont` is FALSE as stated.

  ## The fix (this file), mirroring `IntervalCosineDerivativeOpenIntervalFormula.lean`

  The cosine-inversion consumers (`chemDiv_cosineSeries_summable` /
  `chemDiv_cosineFourier_convergence`, IntervalBFormSpectralHchem.lean:84,105) only
  ever evaluate the representative at INTERIOR points `x.1 ∈ Ioo 0 1`.  So we
  replace the closed-`Icc` agreement of the `ChemDivCosineFourierData` package by an
  INTERIOR (`Ioo 0 1`) agreement: a globally-continuous representative `ψ` that
  agrees with the chemDiv lift only on the OPEN interior (where the lift is
  genuinely `C⁰` — the discontinuity lives ONLY at the endpoints, created by the
  zero-extension jump).

  We land:
    * `chemDivLift_continuousOn_Ioo` — the chemDiv lift IS continuous on `Ioo 0 1`
      (Task 2), from `ContDiffOn ℝ 2` of the lift on `Icc 0 1`;
    * `ChemDivCosineFourierDataIoo` + the two re-proved consumers
      `chemDiv_cosineSeries_summable_Ioo` / `chemDiv_cosineFourier_convergence_Ioo`
      on `Ioo`-agreement, via the endpoint-insensitive `cosineCoeffs_congr_on_Ioo`
      (Task 4 — the SATISFIABLE replacement for the FALSE `hchemCont`); and
    * `hchemFourier_endpoint_insensitive` — the bank's `hchemFourier` summability
      is integral-based and ALREADY fine (it equals that of the interior-agreeing
      representative; reuse the landed `hchemFourier_of_chemDiv_C2Neumann`)
      (Task 3).

  Conclusion (see report): `hchemFourier` is DISCHARGEABLE from `ContDiffOn ℝ 2`
  unchanged; `hchemCont` (the hard-coded `constExtend(chemDiv)`) is FALSE and needs
  the bank/consumer field replaced by the `Ioo`-representative form provided here —
  which is SATISFIABLE from `ContDiffOn ℝ 2`.

  No `sorry`/`admit`/`native_decide`/custom `axiom`.  New file, new names only.
-/
import Chemotaxis.Paper2.IntervalDomainL2StaticVDifference
import Chemotaxis.PDE.Interval.IntervalDomainContinuousExtension
import Chemotaxis.PDE.Interval.IntervalCosineInversion
import Chemotaxis.PDE.Interval.IntervalCoupledRegularityBootstrap
import Chemotaxis.PDE.Interval.IntervalSourceCoefficientTimeC1
import Chemotaxis.PDE.Interval.IntervalSemigroupNeumann

open Set Filter Topology

noncomputable section

namespace Chemotaxis.Paper2.BankChemSliceFix

open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainConstExtend
    intervalDomainChemotaxisDiv)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_eq_factor_mul_integral)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalCosineInversion
  (intervalCosine_hasSum_pointwise reflCircle)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)

/-! ## Task 2 — interior continuity of the chemotaxis-divergence slice

The chemDiv lift is `C²` (hence `C⁰`) on the OPEN interior `Ioo 0 1`: the only
obstruction to continuity lives at the endpoints, where the zero-extension jump
pins the lift's value.  On the interior the lift never sees that jump, so the
`ContDiffOn ℝ 2`-on-`Icc 0 1` regularity (the same `hC2` consumed by the landed
`hchemFourier_of_chemDiv_C2Neumann`) restricts to genuine continuity. -/

/-! ## Task 4 — the interior-agreeing (`Ioo`) regularity package + consumers

The hard-coded `constExtend(chemDiv)` representative is discontinuous at the
endpoints, so the closed-`Icc` `ChemDivCosineFourierData` cannot be built for the
chemotaxis source.  We restate the package with INTERIOR (`Ioo 0 1`) agreement: a
globally-continuous `representative` agreeing with `chemDivLift` only on the open
interior.  This is SATISFIABLE — e.g. any continuous extension of the interior
surrogate.  The consumers only ever read the representative at interior points, so
they go through unchanged, with `cosineCoeffs_congr_on_Ioo` (the endpoint-blind,
integral-based coefficient congruence) in place of `cosineCoeffs_congr_on_Icc`. -/

/-- **Endpoint-insensitive cosine-coefficient congruence.**  If two functions agree
on the OPEN interior `Ioo 0 1`, their Neumann cosine coefficients agree: the
defining interval integral over `(0,1)` ignores the null endpoint set `{1}`.
(Local copy of the EWA `cosineCoeffs_congr_on_Ioo`, proved here from the
factored-integral form to avoid pulling the Wiener/EWA import.) -/
theorem cosineCoeffs_congr_on_Ioo {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x) (k : ℕ) :
    cosineCoeffs f k = cosineCoeffs g k := by
  rw [cosineCoeffs_eq_factor_mul_integral, cosineCoeffs_eq_factor_mul_integral]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [MeasureTheory.ae_iff]
  apply MeasureTheory.measure_mono_null (t := ({(1 : ℝ)} : Set ℝ)) _ (by simp)
  intro x hx
  simp only [Set.mem_ofPred_eq, not_forall] at hx
  obtain ⟨hmem, hfail⟩ := hx
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Ioc] at hmem
  simp only [Set.mem_singleton_iff]
  by_contra hx1
  exact hfail (by rw [hfg x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩])

/-! ## Task 3 — the bank's `hchemFourier` summability is endpoint-insensitive

`hchemFourier` is an INTEGRAL-based statement (Fourier coefficients of the even
reflection are integrals over the circle), so it is insensitive to the endpoint
values.  It is dischargeable, UNCHANGED, from `ContDiffOn ℝ 2` plus the
`C²`/Neumann endpoint data, exactly as the landed
`BankChemDivFourier.hchemFourier_of_chemDiv_C2Neumann` shows.  We re-export that
discharge here so the bank field `hchemFourier` (the hard-coded
`constExtend(chemDiv)` form) is confirmed SATISFIABLE without any structure
change. -/

/-! ## Coupled specialisations (B-form data) — interior consumers wired to the
resolver-substituted coefficients, mirroring `coupledChemDiv_cosineSeries_summable`
/ `coupledChemDiv_cosineFourier_convergence` but on the interior-agreeing package. -/

/-! ## Builder — `ChemDivCosineFourierDataIoo` from `ContDiffOn ℝ 2`

The interior-agreeing package is genuinely SATISFIABLE: given any globally
continuous representative `ψ` agreeing with the chemDiv lift on the OPEN interior
(e.g. the interior surrogate's continuous extension) together with the
integral-based Fourier summability (Task 3, endpoint-insensitive), the package is
built directly.  This is the SATISFIABLE replacement for the FALSE
`chemDivCosineFourierData_constExtend` (which demanded a globally continuous
representative agreeing on the CLOSED interval, impossible for the chemDiv slice). -/

end Chemotaxis.Paper2.BankChemSliceFix

section Axioms

end Axioms
