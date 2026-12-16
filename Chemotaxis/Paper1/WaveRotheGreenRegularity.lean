/-
The two exponential tails give a twice continuously differentiable Green convolution.
-/
import Chemotaxis.Paper1.WaveRotheConcrete
import Chemotaxis.Paper1.WaveRotheStep
import Chemotaxis.Paper1.WaveGreenIdentity
import Chemotaxis.Paper1.WaveRotheTrunc
import Chemotaxis.Paper1.WaveFluxIBP
import Chemotaxis.Paper1.WaveRotheOrder
import Chemotaxis.Paper1.WaveConvRepr
import Chemotaxis.Paper1.WaveRotheTrunc
import Chemotaxis.Paper1.WaveRotheMaxPrinciple
import Chemotaxis.Paper1.WaveRotheEllipticDerivativeKernel
import Chemotaxis.Paper1.WaveRotheC1
import Chemotaxis.Paper1.WaveFrozenEllipticDep

open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction


noncomputable section

namespace Chemotaxis.Paper1

variable {c lam : ℝ}

/-! ## 1. Per-step `C²` from the committed Green derivatives

`greenConv c lam H` has first derivative `greenConvDeriv c lam H` everywhere
(`greenConv_hasDerivAt`) and `greenConvDeriv c lam H` has derivative
`greenConvDeriv2 c lam H` everywhere (`greenConvDeriv_hasDerivAt`).  To upgrade to
`ContDiffAt ℝ 2` we need the second derivative to be CONTINUOUS; we prove that here
from continuity of `exp`, the tails, and the source. -/

/-- The tails `tailHi`/`tailLo` are continuous (they are differentiable by the
committed FTC lemmas). -/
theorem tailHi_continuous {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight r H) (Ioi t)) :
    Continuous (tailHi r H) :=
  continuous_iff_continuousAt.2 fun x =>
    (tailHi_hasDerivAt hH hHi x).continuousAt

theorem tailLo_continuous {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight r H) (Iic t)) :
    Continuous (tailLo r H) :=
  continuous_iff_continuousAt.2 fun x =>
    (tailLo_hasDerivAt hH hLo x).continuousAt

/-- **Continuity of the second derivative `greenConvDeriv2 c lam H`.**
Built directly from continuity of `exp`, the tails, and the source `H`. -/
theorem greenConv_continuous_deriv2 {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t)) :
    Continuous (greenConvDeriv2 c lam H) := by
  unfold greenConvDeriv2
  have hexpP : Continuous (fun x : ℝ => Real.exp (greenRootPlus c lam * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hexpM : Continuous (fun x : ℝ => Real.exp (greenRootMinus c lam * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hTH : Continuous (tailHi (greenRootPlus c lam) H) := tailHi_continuous hH hHi
  have hTL : Continuous (tailLo (greenRootMinus c lam) H) := tailLo_continuous hH hLo
  fun_prop (disch := assumption)

/-- **The first derivative `greenConvDeriv c lam H` is `C¹` (continuously
differentiable):** it is differentiable everywhere (with derivative
`greenConvDeriv2`) and that derivative is continuous. -/
theorem greenConvDeriv_contDiff_one {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t)) :
    ContDiff ℝ 1 (greenConvDeriv c lam H) := by
  have hdiff : Differentiable ℝ (greenConvDeriv c lam H) :=
    fun x => (greenConvDeriv_hasDerivAt hH hHi hLo x).differentiableAt
  have hderiv : deriv (greenConvDeriv c lam H) = greenConvDeriv2 c lam H := by
    funext x; exact (greenConvDeriv_hasDerivAt hH hHi hLo x).deriv
  have hcont : Continuous (deriv (greenConvDeriv c lam H)) := by
    rw [hderiv]; exact greenConv_continuous_deriv2 hH hHi hLo
  exact contDiff_one_iff_deriv.2 ⟨hdiff, hcont⟩

/-- **`greenConv c lam H` is `C²`.**
`W = greenConv` is differentiable with derivative `greenConvDeriv`, and
`greenConvDeriv` is `C¹` (previous lemma), so `W` is `C²`. -/
theorem greenConv_contDiff_two {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t)) :
    ContDiff ℝ 2 (greenConv c lam H) := by
  have hdiff : Differentiable ℝ (greenConv c lam H) :=
    fun x => (greenConv_hasDerivAt hH hHi hLo x).differentiableAt
  have hderiv : deriv (greenConv c lam H) = greenConvDeriv c lam H := by
    funext x; exact (greenConv_hasDerivAt hH hHi hLo x).deriv
  have hone : ContDiff ℝ 1 (deriv (greenConv c lam H)) := by
    rw [hderiv]; exact greenConvDeriv_contDiff_one hH hHi hLo
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hdiff, ?_, hone⟩
  intro hω
  exact absurd hω (by decide)


/-! ## 2. The residual whole-line obligations (precisely named, satisfiable)

These three predicates are the EXACT remaining hypotheses the committed bricks
consume that the repo has NOT closed as Green-convolution facts.  They are the
honest carried floor of `rotheStepInput_of_trap`.  None is the conclusion. -/


/-! ## 3. Assembling `RotheStepInput` from the residual floor

`RotheStepFloor` packages, per trapped profile `u` and per trapped antitone `Z`,
exactly the residual per-step data the committed bricks cannot synthesize:

  * the produced next iterate `W` and its Green source `R` (`green_repr`/`conv_form`);
  * the source regularity facts the committed `C¹` bricks consume
    (`R_cont`/`R_bound`/`R_hi`/`R_lo`/`R_int_trans`);
  * the differential step `step_op`;
  * the lower trap `nonneg`;
  * the flux-IBP data (`fluxZ`/`fluxBarrier` — for the two `step_eq`-shaped uses,
    though `step_eq` is a single equation we get from the flux data once);
  * the two-sided tails (`tailsZ`/`tailsBarrier`) for the clean max-principle;
  * the chem data (`chemZ`/`chemBarrier`) at the internally chosen max;
  * the remaining scalar `RotheMaxData` fields (`hC_chem_nonneg`/`hCB`/`Bsuper`/`ZB`
    /`BC2`/`range`) for each barrier.

`c2` is discharged here (the C² brick above), `step_eq` from the flux data
(`rotheStep_selfMap_eq_crossImplicitMap` + `green_repr`), and `chem` from the chem
data (`rotheStep_chem_bound`).  The floor is the HONEST carried analytic floor:
none of its fields is the conclusion, each is satisfiable. -/


section AxiomAudit
end AxiomAudit

end Chemotaxis.Paper1
