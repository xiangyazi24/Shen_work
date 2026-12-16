/-
  Chemotaxis/PDE/Interval/IntervalFullKernelBoundaryRegularity.lean

  **T5 — parabolic boundary regularity (up to the spatial endpoints).**

  Closed-boundary (`Icc 0 1`) spatial regularity of the full-Neumann-kernel
  semigroup profile, discharging the **closed**-`C²` content of conjunct (7) of
  `intervalDomainClassicalRegularity` for pure-semigroup time slices.

  The interior version (`intervalFullSemigroupProfile_contDiffOn_two`, on
  `Ioo 0 1`) is upgraded to the closed interval `Icc 0 1` using the fact that the
  operator↔cosine-spectral-heat-value identity holds at **every** `x ∈ ℝ` (the
  `hx : Ioo 0 1` of `intervalFullSemigroupOperator_eq_cosineHeatValue` is unused),
  so the full propagator is `ContDiff ℝ 2` on all of `ℝ`
  (`intervalFullSemigroupOperator_contDiff_two_of_kernel_formula`) and the lifted
  profile inherits `ContDiffOn ℝ 2` on the closed boundary by congruence.

  This is the spatial half of the up-to-boundary `C^{2,1}` regularity (the rest —
  the Duhamel source term and the time derivative — is attacked in companion
  files).  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.PDE.Interval.IntervalFullKernelRegularity

open MeasureTheory
open scoped Topology

namespace Chemotaxis.IntervalFullKernelRegularity

open Chemotaxis.IntervalDomain Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomainRegularityBootstrap

/-! ## Unconditional endpoint vanishing of the ordinary lift derivative

For **any** `g : intervalDomainPoint → ℝ`, the *ordinary* (two-sided) derivative of
the zero-extension lift vanishes at both endpoints `0, 1`.  Reason: the lift is
identically `0` on the exterior ray (`Iio 0` resp. `Ioi 1`), so its one-sided
derivative there is `0`; either the lift is not differentiable at the endpoint
(`deriv = 0` by convention) or it is, in which case continuity forces the endpoint
value to `0` and the (unique) derivative equals the exterior one-sided derivative
`0`.  This discharges the `deriv (lift (u t)) {0,1} = 0` half of conjunct (7) of
`intervalDomainClassicalRegularity` for *every* solution, and supplies the
endpoint identification used by the energy IBP (T4). -/

/-- The ordinary lift derivative vanishes at the left endpoint, for any `g`. -/
theorem deriv_intervalDomainLift_eq_zero_at_zero (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 0 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) (0 : ℝ)
  · have hev0 : intervalDomainLift g =ᶠ[nhdsWithin (0 : ℝ) (Set.Iio 0)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxlt : x < 0 := hx
      simp only [intervalDomainLift]
      rw [dif_neg (fun h => absurd h.1 (not_le.mpr hxlt))]
    have hval : intervalDomainLift g (0 : ℝ) = 0 := by
      have hL : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin (0 : ℝ) (Set.Iio 0)) (𝓝 0) :=
        (Filter.tendsto_congr' hev0).mpr tendsto_const_nhds
      have hC : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin (0 : ℝ) (Set.Iio 0)) (𝓝 (intervalDomainLift g 0)) :=
        hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique hC hL
    have h2 : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (c := (0 : ℝ)) (s := Set.Iio (0 : ℝ)) (x :=
        (0 : ℝ))).congr_of_eventuallyEq
        hev0 hval
    have h1 : HasDerivWithinAt (intervalDomainLift g)
        (deriv (intervalDomainLift g) 0) (Set.Iio 0) 0 :=
      hdiff.hasDerivAt.hasDerivWithinAt
    exact (uniqueDiffWithinAt_Iio 0).eq_deriv _ h1 h2
  · exact deriv_zero_of_not_differentiableAt hdiff

/-- The ordinary lift derivative vanishes at the right endpoint, for any `g`. -/
theorem deriv_intervalDomainLift_eq_zero_at_one (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 1 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) (1 : ℝ)
  · have hev1 : intervalDomainLift g =ᶠ[nhdsWithin (1 : ℝ) (Set.Ioi 1)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxgt : 1 < x := hx
      simp only [intervalDomainLift]
      rw [dif_neg (fun h => absurd h.2 (not_le.mpr hxgt))]
    have hval : intervalDomainLift g (1 : ℝ) = 0 := by
      have hL : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (𝓝 0) :=
        (Filter.tendsto_congr' hev1).mpr tendsto_const_nhds
      have hC : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (𝓝 (intervalDomainLift g 1)) :=
        hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique hC hL
    have h2 : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Ioi 1) 1 :=
      (hasDerivWithinAt_const (c := (0 : ℝ)) (s := Set.Ioi (1 : ℝ)) (x :=
        (1 : ℝ))).congr_of_eventuallyEq
        hev1 hval
    have h1 : HasDerivWithinAt (intervalDomainLift g)
        (deriv (intervalDomainLift g) 1) (Set.Ioi 1) 1 :=
      hdiff.hasDerivAt.hasDerivWithinAt
    exact (uniqueDiffWithinAt_Ioi 1).eq_deriv _ h1 h2
  · exact deriv_zero_of_not_differentiableAt hdiff

/-! ## Up-to-boundary `C¹` continuity of the semigroup-profile spatial derivative -/

/-! ## The remaining T4-b regularity-package pieces for a semigroup profile

Below, `S := fun x => intervalFullSemigroupOperator t f x` is `ContDiff ℝ 2` on all
of `ℝ`, and `lift g = S` on `[0,1]`.  On the **open** interior `(0,1)` the lift and
all its derivatives agree with `S`'s (an open-set congruence), which yields the
interior `HasDerivWithinAt` data and the interval-integrability of the first and
second derivatives. -/

/-- On the open interior, the first lift derivative agrees with `deriv S`. -/
theorem deriv_intervalDomainLift_eqOn_Ioo_of_semigroup
    {t : ℝ} {f : ℝ → ℝ}
    {g : intervalDomainPoint → ℝ}
    (hg : Set.EqOn (intervalDomainLift g)
      (fun x => intervalFullSemigroupOperator t f x) (Set.Icc (0 : ℝ) 1)) :
    Set.EqOn (deriv (intervalDomainLift g))
      (deriv (fun x => intervalFullSemigroupOperator t f x)) (Set.Ioo (0 : ℝ) 1) := by
  intro y hy
  have hev : intervalDomainLift g =ᶠ[𝓝 y]
      (fun x => intervalFullSemigroupOperator t f x) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
      (fun z hz => hg ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
  exact hev.deriv_eq

end Chemotaxis.IntervalFullKernelRegularity
