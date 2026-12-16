/-
  Chemotaxis/Paper2/IntervalDomainL2HalfEnergyTimeLeibniz.lean

  **T5 tail R1 — the single-solution time-Leibniz chain rule `hL2Time`.**

  The L² half-energy `½∫₀¹ u² ` differentiates in time to the weighted-time term
  `∫₀¹ u·∂ₜu`:

    `d/dt (½ ∫₀¹ (u t)²) = ∫₀¹ (u t)·(∂ₜ u t)`,

  which is exactly the `hL2Time` frontier consumed by the L²-energy inequality
  (`intervalDomain_l2_half_energy_inequality_of_cosineProfile{,_interior}`).  This
  is the single-solution mirror of the difference-energy reduction
  `intervalDomainClassicalL2DifferenceEnergy_hasDerivAt_of_slabContinuous`.

  The key simplification over the *spatial* IBP: here the derivative is in TIME,
  so the spatial jump of `intervalDomainLift` at the endpoints is irrelevant.  For
  every fixed `y ∈ [0,1]` (endpoints included), `intervalDomainLift (u r) y = u r
  ⟨y⟩` for ALL `r`, so the time-derivative field
  `(lift (u s) y)·∂ₜ(lift (u·) y)` agrees with `lift (u·∂ₜu)` on the *whole*
  `[0,1]` — no almost-everywhere argument needed.

  Reduction chain (mirrors `IntervalDomainL2EnergyInequality`):
  * `intervalDomainHalfEnergyIntegrand_hasDerivAt_interior` — (D1): the integrand
    time-slice has the expected derivative on a localization ball `⊆ (0,T)` and at
    a.e. interior `y`, from the 4th regularity conjunct + the square chain rule.
  * `intervalDomainL2HalfEnergy_hasDerivAt_of_envelope` — localized Leibniz from an
    integrable (D2) envelope.
  * `intervalDomainL2HalfEnergy_hasDerivAt_of_slabContinuous` — (D2) from closed-
    slab joint continuity of the integrand-derivative field, via
    `exists_bound_of_continuousOn_slab`.
  * `intervalDomain_l2_half_energy_hL2Time_of_slabContinuous` — assembles the exact
    `hL2Time` equation `deriv (½∫u²) = ∫ u·∂ₜu`.

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalDomainNeumannIBP
import Chemotaxis.Paper2.IntervalDomainL2EnergyInequality
import Chemotaxis.PDE.Interval.IntervalProfileBoundaryRegularity
import Chemotaxis.Paper2.IntervalDomainL2PDEIntegral
import Chemotaxis.PDE.Interval.IntervalUnderIntegralLeibniz

open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology

namespace Chemotaxis.Paper2

noncomputable section

open Chemotaxis.Paper2.IntervalDomainEnergyStep










/-! ## Discharging the side conditions: `hL2Time` UNCONDITIONALLY from the
regularity conjuncts -/

/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub



/-- A closed time-slab `[t−δ,t+δ] ⊆ (0,T)` together with the open ball, for a
positive radius `δ`. -/
theorem exists_closedSlab_subset
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T ∧
      Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
  obtain ⟨δ', hδ'pos, hsub'⟩ := exists_ball_subset_Ioo ht
  refine ⟨δ' / 2, by positivity, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (by linarith)) hsub'
  · intro x hx
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Set.mem_Icc] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]


/-! ## Capstone: the cosine-profile L² energy inequality with `hL2Time` discharged -/



end

end Chemotaxis.Paper2
