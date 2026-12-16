/-
  Assembly of regularity frontier fields from G4 + F2 infrastructure.

  Maps the time-regularity fields of `GradientMildClassicalRegularityCriterionData`
  to proved theorems:
  - u-side: from `HasTimeNeighborhoodSpectralAgreement` (G4)
  - v-side: from `HasResolverDirectSpectralData` (F2)

  Also contains the packaging theorem:
  `hasResolverDirectSpectralData_of_sourceCoeffTimeC1` — given
  `DuhamelSourceTimeC1` of the resolver source coefficients
  `s ↦ (intervalNeumannResolverSourceCoeff p (u s) k).re`, construct
  `HasResolverDirectSpectralData T (mildChemicalConcentration p u) p`.

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalMildToClassical
import Chemotaxis.PDE.Interval.IntervalMildTimeDerivContinuity
import Chemotaxis.PDE.Interval.IntervalMildCriterionFromSpectral
import Chemotaxis.Paper2.IntervalResolverDirectTimeRegularity

open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalMildTimeDerivContinuity
  (HasTimeNeighborhoodSpectralAgreement
   mildSolution_hasDerivAt_time
   mildSolution_timeDeriv_continuousOn_fixed_x
   mildSolution_timeDeriv_jointContinuousOn)
open Chemotaxis.IntervalMildCriterionFromSpectral
  (mildSolution_timeDeriv_jointContinuousOn_closed
   mildSolution_jointContinuousOn_closed)
open Chemotaxis.Paper2
open Chemotaxis.IntervalMildPicard
open Chemotaxis.IntervalResolverDirectTimeRegularity
  (HasResolverDirectSpectralData
   resolver_direct_differentiableAt_time
   resolver_direct_timeDeriv_continuousOn
   resolver_direct_jointTimeDerivInterior
   resolver_direct_jointTimeDerivClosed
   resolver_direct_jointSolutionClosed)
open Chemotaxis.IntervalMildToClassical (mildChemicalConcentration)
open Chemotaxis.IntervalDuhamelClosedC2 (DuhamelSourceTimeC1)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff intervalNeumannResolverWeight
  intervalNeumannResolverCoeff)
open Chemotaxis.IntervalResolverGradientTransfer (resolverCoeff_re_eq resolverR_apply_eq)
open Set Filter Topology

noncomputable section

namespace Chemotaxis.Paper2.RegularityFromSpectrum

/-- **timeSlices (u-side)**: DifferentiableAt + continuous time derivative
for each fixed x, from `HasTimeNeighborhoodSpectralAgreement`. -/
theorem timeSlices_u_of_spectralAgreement
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (H : HasTimeNeighborhoodSpectralAgreement T u)
    (x : intervalDomainPoint) :
    (∀ t ∈ Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun s => u s x) t) ∧
    ContinuousOn (fun s => deriv (fun r => u r x) s) (Ioo (0 : ℝ) T) := by
  constructor
  · intro t ht
    obtain ⟨a₀, M, hM, ha₀, a, src, offset, hτ₀, hagree⟩ :=
      H.exists_data t ht.1 ht.2
    exact (mildSolution_hasDerivAt_time hM ha₀ src hτ₀ hagree x).differentiableAt
  · exact mildSolution_timeDeriv_continuousOn_fixed_x H x




/-! ## V-side time regularity fields (from F2: resolver spectral data) -/

/-- **timeSlices (v-side)**: DifferentiableAt + continuous time derivative
for the resolver v at each fixed x, from `HasResolverDirectSpectralData`. -/
theorem timeSlices_v_of_resolverSpectral
    {T : ℝ} {v : ℝ → intervalDomainPoint → ℝ} {p : CM2Params}
    (H : HasResolverDirectSpectralData T v p)
    (x : intervalDomainPoint) :
    (∀ t ∈ Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun s => v s x) t) ∧
    ContinuousOn (fun s => deriv (fun r => v r x) s) (Ioo (0 : ℝ) T) := by
  constructor
  · intro t ht
    exact resolver_direct_differentiableAt_time H ht.1 ht.2 x
  · exact resolver_direct_timeDeriv_continuousOn H x




/-! ## V-side spectral packaging from resolver algebra -/

/-- **Algebraic identity**: the resolver value equals the weighted
source-coefficient cosine series.

For every time `s` and every `x : intervalDomainPoint`:
```
mildChemicalConcentration p u s x
  = ∑' k, (intervalNeumannResolverSourceCoeff p (u s) k).re
           · intervalNeumannResolverWeight p k · cos(kπ x)
```

Proof is purely algebraic:
1. `mildChemicalConcentration p u s = intervalNeumannResolverR p (u s)`
2. `resolverR_apply_eq` gives the cosine series `∑ resolverCoeff.re · cos`
3. `resolverCoeff_re_eq` rewrites each mode:
   `resolverCoeff.re = sourceCoeff.re / (μ + λ_k) = sourceCoeff.re · w_k`

No `sorry`. -/
theorem mildChemicalConcentration_eq_sourceWeight_series
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (s : ℝ)
    (x : intervalDomainPoint) :
    mildChemicalConcentration p u s x =
      ∑' k, (intervalNeumannResolverSourceCoeff p (u s) k).re *
        intervalNeumannResolverWeight p k * cosineMode k x.1 := by
  -- Unfold to `intervalNeumannResolverR p (u s) x` and apply the series identity.
  simp only [mildChemicalConcentration, resolverR_apply_eq, cosineMode]
  refine tsum_congr (fun k => ?_)
  -- Per-mode: resolverCoeff.re = sourceCoeff.re / (μ + λ_k), w_k = 1 / (μ + λ_k).
  rw [resolverCoeff_re_eq, intervalNeumannResolverWeight]
  ring


/-- **Per-`t₀` packaging theorem (clamped-witness form).**

Given, for each interior time `t₀ ∈ (0,T)`, a spectral family `aC` together with a
`DuhamelSourceTimeC1 aC` package and a time NEIGHBORHOOD `W ∈ 𝓝 t₀` on which `aC`
agrees with the canonical resolver source coefficients
`(s,k) ↦ (intervalNeumannResolverSourceCoeff p (u s) k).re`, construct
`HasResolverDirectSpectralData T (mildChemicalConcentration p u) p`.

This is the consumer-facing entry point for the soft-clamped witness: the canonical
`DuhamelSourceTimeC1` is unsatisfiable globally (the source jumps at `s = T`), but a
clamped family agreeing with it on a window around each interior `t₀` IS satisfiable,
and the per-`t₀` retyped `HasResolverDirectSpectralData` consumes exactly that.

The agreement on `𝓝 t₀` follows because the resolver value equals the canonical
weighted source series for ALL `s` (`mildChemicalConcentration_eq_sourceWeight_series`,
purely algebraic), and on `W` the clamped `aC` equals the canonical coefficient.

No `sorry`. -/
theorem hasResolverDirectSpectralData_of_clamped_perT0
    {T : ℝ} {p : CM2Params} (u : ℝ → intervalDomainPoint → ℝ)
    (H : ∀ t₀, 0 < t₀ → t₀ < T →
      ∃ (aC : ℝ → ℕ → ℝ) (_ : DuhamelSourceTimeC1 aC) (W : Set ℝ),
        W ∈ 𝓝 t₀ ∧
        (∀ s ∈ W, ∀ k, aC s k = (intervalNeumannResolverSourceCoeff p (u s) k).re)) :
    HasResolverDirectSpectralData T (mildChemicalConcentration p u) p := by
  unfold HasResolverDirectSpectralData
  intro t₀ ht₀ ht₀T
  obtain ⟨aC, src, W, hW_nhds, hW_agree⟩ := H t₀ ht₀ ht₀T
  refine ⟨aC, src, ?_⟩
  filter_upwards [hW_nhds] with s hs x
  rw [mildChemicalConcentration_eq_sourceWeight_series p u s x]
  refine tsum_congr (fun k => ?_)
  rw [hW_agree s hs k]

end Chemotaxis.Paper2.RegularityFromSpectrum
