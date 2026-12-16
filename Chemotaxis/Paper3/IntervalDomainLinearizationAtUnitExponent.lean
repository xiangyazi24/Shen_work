/-
  Audit of the interval model used by the Paper3 spectral linearization.

  `intervalDomain` is the legacy `m = 1` flux, while `intervalDomainM` carries
  the paper-faithful `u^m` flux.  The spectral growth `sigma` is the latter
  linearization.  These coincide on the legacy domain exactly along the
  explicitly assumed `m = 1` slice.
-/
import Chemotaxis.Paper3.IntervalDomainEllipticQuadraticRemainder
import Chemotaxis.PDE.Interval.IntervalDomain

open Chemotaxis.Paper2

namespace Chemotaxis.Paper3

open Chemotaxis.IntervalDomain

noncomputable section

/-- The paper-faithful chemotaxis divergence reduces to the legacy divergence
when `m = 1`. -/
theorem intervalDomainChemotaxisDivM_eq_of_m_eq_one
    (p : CM2Params) (hm : p.m = 1)
    (u v : intervalDomainPoint → ℝ) (x : intervalDomainPoint) :
    intervalDomainChemotaxisDivM p u v x =
      intervalDomainChemotaxisDiv p u v x := by
  unfold intervalDomainChemotaxisDivM intervalDomainChemotaxisDiv
  congr 1
  funext y
  rw [hm, Real.rpow_one]



/-- A legacy interval classical solution is a faithful `intervalDomainM`
classical solution on the explicit `m=1` slice.  All domain fields coincide
definitionally except the chemotaxis divergence, handled by
`intervalDomainChemotaxisDivM_eq_of_m_eq_one`. -/
theorem isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    (p : CM2Params) (hm : p.m = 1) {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomain p T u v) :
    Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomainM p T u v := by
  open Chemotaxis.Paper2 in
  refine IsPaper2ClassicalSolution.of_components
    hsol.T_pos ?_ ?_ ?_ ?_ ?_ ?_
  · exact hsol.regularity
  · intro t x ht0 htT
    exact hsol.u_pos_prime ht0 htT
  · intro t x ht0 htT
    exact hsol.v_nonneg ht0 htT
  · intro t x ht0 htT hx
    have h := hsol.pde_u ht0 htT hx
    change
      intervalDomain.timeDeriv u t x =
        intervalDomain.laplacian (u t) x -
          p.χ₀ * intervalDomain.chemotaxisDiv p (u t) (v t) x +
            u t x * (p.a - p.b * u t x ^ p.α) at h
    change
      intervalDomainM.timeDeriv u t x =
        intervalDomainM.laplacian (u t) x -
          p.χ₀ * intervalDomainM.chemotaxisDiv p (u t) (v t) x +
            u t x * (p.a - p.b * u t x ^ p.α)
    change
      deriv (fun s : ℝ => u s x) t =
        intervalDomainLaplacian (u t) x -
          p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) x +
            u t x * (p.a - p.b * u t x ^ p.α)
    rw [intervalDomainChemotaxisDivM_eq_of_m_eq_one p hm (u t) (v t) x]
    exact h
  · intro t x ht0 htT hx
    exact hsol.pde_v ht0 htT hx
  · intro t x ht0 htT hx
    exact hsol.neumann ht0 htT hx

/-- Global legacy solutions transfer to the faithful domain on `m=1`. -/
theorem isPaper2GlobalClassicalSolution_intervalDomainM_of_m_eq_one
    (p : CM2Params) (hm : p.m = 1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : Chemotaxis.Paper2.IsPaper2GlobalClassicalSolution
      intervalDomain p u v) :
    Chemotaxis.Paper2.IsPaper2GlobalClassicalSolution
      intervalDomainM p u v := by
  intro T hT
  exact isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm (hglobal T hT)



end

end Chemotaxis.Paper3
