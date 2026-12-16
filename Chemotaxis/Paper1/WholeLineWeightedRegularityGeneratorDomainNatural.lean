import Chemotaxis.Paper1.WholeLineWeightedRegularityL2PointwiseIdentification
import Chemotaxis.Paper1.WholeLineWeightedRegularityL2Semigroup
import Mathlib.Analysis.Calculus.FDeriv.Extend

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace Chemotaxis.Paper1

/-!
# Natural zero-time generator domain closure

The weighted Gaussian generator is already the ordinary derivative of the
weighted heat orbit at every positive lag.  This file records the endpoint
closure needed by the nonlinear restart argument: strong convergence of the
positive-lag generator regularizations implies a genuine right derivative of
the heat orbit at lag zero.  No spatial pointwise convergence of those
regularizations is required.
-/

/-- If the positive-lag weighted generator regularizations of one `L²` datum
converge strongly, then the datum belongs to the right generator domain of
the totalized weighted heat semigroup. -/
theorem weightedMovingHeatL2Semigroup_hasDerivWithinAt_zero_of_generator_tendsto
    {eta c : ℝ} {Z G : WholeLineRealL2}
    (hgen : Tendsto
      (fun r : ℝ => weightedMovingHeatL2Generator eta c r Z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds G)) :
    HasDerivWithinAt
      (fun r : ℝ => weightedMovingHeatL2Semigroup eta c r Z) G
      (Set.Ici 0) 0 := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (s := Set.Ioi (0 : ℝ))
  · intro r hr
    exact (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
      (eta := eta) (c := c) hr Z).differentiableAt.differentiableWithinAt
  · have hzero := weightedMovingHeatL2Semigroup_tendsto_zero eta c Z
    change Tendsto
      (fun r : ℝ => weightedMovingHeatL2Semigroup eta c r Z)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (weightedMovingHeatL2Semigroup eta c 0 Z))
    simpa only [weightedMovingHeatL2Semigroup_zero,
      _root_.one_apply_eq_self] using hzero
  · exact self_mem_nhdsWithin
  · refine hgen.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
      (eta := eta) (c := c) hr Z).deriv.symm

/-- A concrete positive sequence converts a right Hilbert derivative into a
strong sequence of forward slopes.  This is the sequence form consumed by
the representative-identification lemma. -/
theorem hasDerivWithinAt_Ici_forwardSlope_sequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ℝ → E} {V : E} {t : ℝ}
    (hZ : HasDerivWithinAt Z V (Set.Ici t) t)
    {eps : ℕ → ℝ}
    (heps_pos : ∀ n, 0 < eps n)
    (heps : Tendsto eps atTop (nhds 0)) :
    Tendsto
      (fun n => (eps n)⁻¹ • (Z (t + eps n) - Z t))
      atTop (nhds V) := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope).1 hZ
  have hset : Set.Ici t \ {t} = Set.Ioi t := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨hxt, hxne⟩
      exact lt_of_le_of_ne hxt (Ne.symm hxne)
    · intro hxt
      exact ⟨hxt.le, ne_of_gt hxt⟩
  rw [hset] at hslope
  have hadd : Tendsto (fun n => t + eps n) atTop (nhds t) := by
    simpa only [add_zero] using tendsto_const_nhds.add heps
  have haddWithin : Tendsto (fun n => t + eps n) atTop
      (nhdsWithin t (Set.Ioi t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hadd, ?_⟩
    exact Eventually.of_forall fun n => by
      simpa only [mem_Ioi, lt_add_iff_pos_right] using heps_pos n
  have hcomp := hslope.comp haddWithin
  have heq :
      (slope Z t ∘ fun n => t + eps n) =
        fun n => (eps n)⁻¹ • (Z (t + eps n) - Z t) := by
    funext n
    rw [Function.comp_apply, slope_def_module]
    simp only [add_sub_cancel_left]
  rw [← heq]
  exact hcomp


/-! ## Right derivative of the quadratic energy -/

/-- Right-sided Hilbert differentiation of half the squared norm. -/
theorem halfNormSq_hasDerivWithinAt_Ici
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : ℝ → E} {V : E} {t : ℝ}
    (hZ : HasDerivWithinAt Z V (Set.Ici t) t) :
    HasDerivWithinAt (fun s => (1 / 2 : ℝ) * ‖Z s‖ ^ 2)
      (⟪Z t, V⟫) (Set.Ici t) t := by
  convert hZ.norm_sq.const_mul (1 / 2 : ℝ) using 1 <;> (try rfl)
  ring

/-- Right Hilbert differentiability gives the right derivative of the
concrete whole-line quadratic energy.  Representative equality is needed
only on the same one-sided germ. -/
theorem wholeLineHalfEnergy_hasDerivWithinAt_Ici_of_L2
    {phi phi_t : ℝ → ℝ → ℝ}
    {Z : ℝ → WholeLineRealL2} {V : WholeLineRealL2} {t : ℝ}
    (hZ : HasDerivWithinAt Z V (Set.Ici t) t)
    (hrep : ∀ᶠ s in nhdsWithin t (Set.Ici t),
      ((Z s : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi s)
    (hVrep : ((V : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi_t t) :
    HasDerivWithinAt (Chemotaxis.Paper1.wholeLineHalfEnergy phi)
      (∫ x : ℝ, phi t x * phi_t t x) (Set.Ici t) t := by
  have hnorm := halfNormSq_hasDerivWithinAt_Ici hZ
  have heq :
      Chemotaxis.Paper1.wholeLineHalfEnergy phi =ᶠ[
        nhdsWithin t (Set.Ici t)]
        fun s => (1 / 2 : ℝ) * ‖Z s‖ ^ 2 := by
    filter_upwards [hrep] with s hs
    exact wholeLineHalfEnergy_eq_halfNormSq_of_aeEq (Z s) hs
  have hrep_t : ((Z t : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi t :=
    hrep.self_of_nhdsWithin (Set.mem_Ici.mpr le_rfl)
  have heq_t : Chemotaxis.Paper1.wholeLineHalfEnergy phi t =
      (1 / 2 : ℝ) * ‖Z t‖ ^ 2 :=
    wholeLineHalfEnergy_eq_halfNormSq_of_aeEq (Z t) hrep_t
  have henergy : HasDerivWithinAt
      (Chemotaxis.Paper1.wholeLineHalfEnergy phi) (⟪Z t, V⟫)
      (Set.Ici t) t := (heq.hasDerivWithinAt_iff heq_t).mpr hnorm
  rw [wholeLineIntegral_mul_eq_inner_of_aeEq (Z t) V
    hrep_t hVrep]
  exact henergy


section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
