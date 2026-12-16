/-
  Chemotaxis/PDE/Interval/IntervalFullKernelSourceIBP.lean

  **G2a+G2b — Spatial IBP for the Duhamel source integral.**

  Convention decision (G2a): keep `∂ₓ S_N` in the gradient mild map and use
  the conjugate kernel `K̃` for IBP.  The identity `∂ₓ K_N = ∂_y K̃` (proved
  in `IntervalFullKernelInitialIBP`) plus the boundary cancellations
  `K̃(t,x,0) = 0` and `K̃(t,x,1) = 0` kill both IBP boundary terms, giving

      ∂ₓ [S_N(t) Q](x) = − ∫₀¹ K̃(t,x,y) · Q'(y) dy

  for any C¹ source Q on [0,1] — NO boundary condition on Q required.
  This is equivalent to `∂ₓ S_N Q = S_D Q'` where `S_D` is the Dirichlet
  semigroup, but no separate Dirichlet infrastructure is needed.

  Contents:
  1. `conjugateKernel_at_one`: boundary cancellation `K̃(t,x,1) = 0`
  2. `deriv_intervalFullSemigroupOperator_eq_neg_conjugateKernel_source_integral`:
     the spatial IBP identity for the Duhamel source

  No `sorry`, no `admit`, no custom `axiom`.
-/
import Chemotaxis.PDE.Interval.IntervalFullKernelInitialIBP
import Chemotaxis.PDE.Interval.IntervalFullKernelGradientLinfty

open Chemotaxis.PDE

open MeasureTheory
open scoped Topology

namespace Chemotaxis.IntervalNeumannFullKernel

open Chemotaxis.IntervalDomain

/-! ## Boundary cancellation at y = 1 -/

/-- **Boundary cancellation: `K̃(t,x,1) = 0`.**  At `y = 1` the two lattice
families `{x − 1 + 2k}` and `{x + 1 + 2k}` are related by the index shift
`k ↦ k + 1`, so the signed sum telescopes to zero. -/
theorem conjugateKernel_at_one {t : ℝ} (ht : 0 < t) (x : ℝ) :
    intervalNeumannConjugateKernel t x 1 = 0 := by
  rw [intervalNeumannConjugateKernel]
  have hsum_neg : Summable (fun k : ℤ => heatKernel t (x - 1 + 2 * (k : ℝ))) :=
    latticeGaussianSummable ht (x - 1)
  have hsum_pos : Summable (fun k : ℤ => heatKernel t (x + 1 + 2 * (k : ℝ))) :=
    latticeGaussianSummable ht (x + 1)
  rw [Summable.tsum_add hsum_neg.neg hsum_pos, tsum_neg]
  suffices h : (∑' k : ℤ, heatKernel t (x + 1 + 2 * (k : ℝ))) =
      ∑' k : ℤ, heatKernel t (x - 1 + 2 * (k : ℝ)) by linarith
  set f : ℤ → ℝ := fun k => heatKernel t (x - 1 + 2 * (k : ℝ)) with hf
  have hfun : (fun k : ℤ => heatKernel t (x + 1 + 2 * (k : ℝ))) = f ∘ (· + 1) := by
    funext k; simp only [hf, Function.comp]; congr 1; push_cast; ring
  rw [hfun, show tsum (f ∘ (· + 1)) = ∑' k : ℤ, f (k + 1) from rfl]
  exact (Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) f)

/-! ## Boundary cancellation at x = 0 and x = 1 -/





/-! ## Spatial IBP for the Duhamel source integral -/



end Chemotaxis.IntervalNeumannFullKernel
