import Chemotaxis.PDE.HeatSemigroup
import Chemotaxis.PDE.Interval.LeibnizRule
import Chemotaxis.Paper2.IntervalDomainL2UniquenessCertificate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace Chemotaxis.Paper1

theorem wholeLine_chemotaxis_postIBP_with_derivatives
    (φ φx g gx : ℝ → ℝ)
    (hφ_deriv : ∀ x ∈ tsupport g, HasDerivAt φ (φx x) x)
    (hg_deriv : ∀ x ∈ tsupport φ, HasDerivAt g (gx x) x)
    (hlhs_int : Integrable (fun x : ℝ => φ x * gx x))
    (hrhs_int : Integrable (fun x : ℝ => φx x * g x))
    (hdecay_bot : Tendsto (fun x : ℝ => φ x * g x) atBot (𝓝 0))
    (hdecay_top : Tendsto (fun x : ℝ => φ x * g x) atTop (𝓝 0)) :
    (∫ x : ℝ, φ x * gx x) = -∫ x : ℝ, φx x * g x := by
  have hIBP := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (A := ℝ) (u := φ) (v := g) (u' := φx) (v' := gx)
    (a' := (0 : ℝ)) (b' := (0 : ℝ))
    hφ_deriv hg_deriv
    (by simpa [Pi.mul_def] using hlhs_int)
    (by simpa [Pi.mul_def] using hrhs_int)
    (by simpa [Pi.mul_def] using hdecay_bot)
    (by simpa [Pi.mul_def] using hdecay_top)
  simpa [Pi.mul_def] using hIBP




end Chemotaxis.Paper1
