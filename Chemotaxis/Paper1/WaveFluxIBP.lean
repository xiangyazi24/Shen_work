/-
  Chemotaxis/Paper1/WaveFluxIBP.lean

  The flux integration-by-parts brick discharging the `hIBP` hypothesis of
  `auxMap_eq_negGreenConv`.

  GOAL (`flux_ibp`):
      `−χ · ∫ y, Kλ'(x−y)·flux(y) dy = greenConv c λ (−χ·flux') x`.

  ROUTE.  Write `g(y) = Kλ(x−y)`.  The chain rule gives, for `y ≠ x`,
      `g'(y) = −Kλ'(x−y) = −greenKernelDeriv c λ (x−y)`.
  Integrate by parts on `Iic x` and `Ioi x` SEPARATELY (avoiding the kernel
  kink at `y = x`), using the improper half-line parts lemmas
  `MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul` and its `Iic`
  counterpart.  The interior boundary terms are both `Kλ(0)·flux(x)` and
  cancel (the kernel is `C⁰` at the kink); the `±∞` boundary terms vanish by
  decay (`hdecay`).  Combining the two half-lines gives the core identity
      `∫ y, Kλ'(x−y)·flux(y) = ∫ y, Kλ(x−y)·flux'(y)`,
  and `kernelConv_eq_greenConv` then turns `∫ Kλ(x−y)·(−χ·flux')` into
  `greenConv c λ (−χ·flux')`.
-/
import Chemotaxis.Paper1.WaveConvRepr
import Chemotaxis.Paper1.WaveAuxMap

open Filter Topology MeasureTheory Real Set

noncomputable section

namespace Chemotaxis.Paper1

variable {c lam : ℝ}

/-! ## Continuity of the Green kernel (the `C⁰` kink) -/

/-- The Green kernel is continuous on all of `ℝ` (the two exponential branches
agree at the kink `z = 0`, common value `1/δ`). -/
theorem greenKernel_continuous : Continuous (greenKernel c lam) := by
  unfold greenKernel
  refine Continuous.if_le (g := fun _ : ℝ => (0 : ℝ)) ?_ ?_ continuous_id continuous_const ?_
  · exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))
  · exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))
  · intro a ha
    simp only [ha, mul_zero, Real.exp_zero, mul_one]


/-! ## The chain-rule derivative of `y ↦ Kλ(x−y)` -/


/-! ## The flux integration by parts -/


end Chemotaxis.Paper1
