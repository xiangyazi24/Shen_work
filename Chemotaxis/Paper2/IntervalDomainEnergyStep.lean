/-
  Chemotaxis/Paper2/IntervalDomainEnergyStep.lean

  Honest bridge from the Paper 2 bootstrap energy inequality to the Moser
  single-step interface used by `IntervalDomainChain`.

  This file does not claim `Lemma_2_6 intervalDomain`.  It isolates the exact
  remaining analytic hypotheses needed to use the already-proved Moser chain:
  a nonnegative time-dissipation term and the interpolation estimate at each
  exponent.

  B3-item1 frontier note: the current interval-domain API can prove the
  endpoint Neumann boundary contribution is zero, because `intervalDomain`
  hard-codes `normalDeriv = 0` on `{0,1}`.  The actual analytic integration by
  parts identity
      `integral test * laplacian f = boundary - integral test' * f'`
  and the time chain rule
      `d/dt integral |u|^p = p * integral |u|^(p-2) u u_t`
  still require a differentiability/integrability layer for `intervalDomainLift`
  and differentiation under the parameter integral.  They are therefore kept
  below as explicitly named theorem hypotheses (`hIBP`, `hLpTime`), not as
  axioms or hidden `Prop` aliases.  The same applies to moving the pointwise
  PDE, stated on `inside`, into an interval integral: that is recorded below as
  `hPDEIntegral`.

  B3 cross-diffusion frontier note: the algebra after a
  Gagliardo-Nirenberg/Young estimate is formalized below, including absorption
  of the `eps * weighted-gradient` term into the dissipative left-hand side and
  the resulting closed derivative inequality.  What is still not proved here is
  the analytic bridge from `gagliardoNirenberg_interval` to
  `CrossDiffusionBootstrapEstimate`: it requires transporting the real
  interval `lpNorm` estimate to `intervalDomain` integrals, a spatial
  chain-rule/coercivity comparison for the weighted `u` powers, and an
  independent bound on the `v`-gradient factor in the cross-diffusion term.
  There is also a statement-level mismatch still visible in the API: the
  current `intervalDomain.chemotaxisDiv` contains the Paper 2 `u * grad v`
  structure, while the requested `∇·(u^m ∇v)` term is not yet a separate
  interval-domain operator.

  B3 Moser frontier note: the abstract all-finite-Lp envelope is not a valid
  endpoint route to `L∞` on `intervalDomain`; endpoint spikes are invisible to
  the interval integral.  The usable Moser interface below therefore keeps the
  solution energy step per exponent: the relative GN/Young absorption
      `∫ u^(p+ρ) ≤ eps * ∫ |∇(u^(p/2))|^2 + Ceps * ∫ u^p`
  is combined with the already-known `p`-level bound at that induction stage,
  not with a standalone abstract Lp envelope.
-/
import Chemotaxis.Paper2.IntervalDomainLpMonotonicity

open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalDomain

noncomputable section

namespace Chemotaxis.Paper2.IntervalDomainEnergyStep

/-- Left endpoint of the concrete unit interval domain. -/
def intervalDomainLeftEndpoint : intervalDomain.Point :=
  ⟨0, by exact ⟨le_rfl, zero_le_one⟩⟩

/-- Right endpoint of the concrete unit interval domain. -/
def intervalDomainRightEndpoint : intervalDomain.Point :=
  ⟨1, by exact ⟨zero_le_one, le_rfl⟩⟩

theorem intervalDomain_leftEndpoint_mem_boundary :
    intervalDomainLeftEndpoint ∈ intervalDomain.boundary := by
  change intervalDomainLeftEndpoint.1 = 0 ∨ intervalDomainLeftEndpoint.1 = 1
  left
  rfl

theorem intervalDomain_rightEndpoint_mem_boundary :
    intervalDomainRightEndpoint ∈ intervalDomain.boundary := by
  change intervalDomainRightEndpoint.1 = 0 ∨ intervalDomainRightEndpoint.1 = 1
  right
  rfl



/-- Boundary flux term in the one-dimensional integration-by-parts formula. -/
def intervalDomainNeumannBoundaryTerm
    (test f : intervalDomain.Point → ℝ) : ℝ :=
  test intervalDomainRightEndpoint *
      intervalDomain.normalDeriv f intervalDomainRightEndpoint -
    test intervalDomainLeftEndpoint *
      intervalDomain.normalDeriv f intervalDomainLeftEndpoint

/-- The product of lifted spatial derivatives on `[0,1]`. -/
def intervalDomainDerivativePairIntegral
    (test f : intervalDomain.Point → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    deriv (intervalDomainLift test) x * deriv (intervalDomainLift f) x

/-- The Neumann endpoint contribution vanishes when `f` genuinely satisfies the
Neumann boundary condition (one-sided derivative `0` at both endpoints). -/
theorem intervalDomain_neumannBoundaryTerm_eq_zero
    (test f : intervalDomain.Point → ℝ)
    (hNeuR : intervalDomain.normalDeriv f intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv f intervalDomainLeftEndpoint = 0) :
    intervalDomainNeumannBoundaryTerm test f = 0 := by
  unfold intervalDomainNeumannBoundaryTerm
  rw [hNeuR, hNeuL]
  ring

/-- Conditional integration by parts on the interval after removing the
Neumann boundary term.

The hypothesis `hIBP` is the honest analytic frontier: it is the missing
spatial integration-by-parts theorem for the lifted interval functions.  This
theorem only discharges the boundary contribution, which is currently
formalized. -/
theorem intervalDomain_integrationByParts_neumann_of_boundary_identity
    (test f : intervalDomain.Point → ℝ)
    (hIBP :
      intervalDomain.integral
          (fun x => test x * intervalDomain.laplacian f x) =
        intervalDomainNeumannBoundaryTerm test f -
          intervalDomainDerivativePairIntegral test f)
    (hNeuR : intervalDomain.normalDeriv f intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv f intervalDomainLeftEndpoint = 0) :
    intervalDomain.integral
        (fun x => test x * intervalDomain.laplacian f x) =
      -(intervalDomainDerivativePairIntegral test f) := by
  rw [hIBP, intervalDomain_neumannBoundaryTerm_eq_zero test f hNeuR hNeuL]
  ring

/-- The Lp energy functional on the concrete interval domain. -/
def intervalDomainLpEnergy
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral (fun x => |u t x| ^ pExp)

/-- The weighted time-derivative term appearing in the Lp chain rule. -/
def intervalDomainLpEnergyWeightedTimeTerm
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ)
    (t : ℝ) (x : intervalDomain.Point) : ℝ :=
  |u t x| ^ (pExp - 2) * u t x * intervalDomain.timeDeriv u t x

/-- Conditional Lp energy identity in the form used by Paper 2 estimates.

The hypothesis `hLpTime` is the honest analytic frontier: it packages the
chain rule for `|u|^p` together with differentiation under the interval
integral. -/
theorem intervalDomain_lp_energy_identity_scaled_of_time_criterion
    {pExp T : ℝ} {u : ℝ → intervalDomain.Point → ℝ}
    (hpExp : pExp ≠ 0)
    (hLpTime : ∀ t, 0 < t → t < T →
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) t =
        pExp * intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t)) :
    ∀ t, 0 < t → t < T →
      (1 / pExp) *
          deriv (fun τ => intervalDomainLpEnergy pExp u τ) t =
        intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t) := by
  intro t ht0 htT
  rw [hLpTime t ht0 htT]
  field_simp [hpExp]

/-- Multiplying the classical `u` PDE by the Lp weight is pointwise available
on the interior.  Moving this equality under the interval integral is a
separate analytic frontier because the PDE is stated on `inside`. -/
theorem intervalDomain_solution_lp_weighted_timeDeriv_eq_pde
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) {x : intervalDomain.Point}
    (hx : x ∈ intervalDomain.inside) :
    intervalDomainLpEnergyWeightedTimeTerm pExp u t x =
      |u t x| ^ (pExp - 2) * u t x *
        (intervalDomain.laplacian (u t) x
          - params.χ₀ * intervalDomain.chemotaxisDiv params (u t) (v t) x
          + u t x * (params.a - params.b * (u t x) ^ params.α)) := by
  unfold intervalDomainLpEnergyWeightedTimeTerm
  rw [hsol.pde_u ht0 htT hx]

/-- Test function used after multiplying the `u` equation by
`|u|^(p-2) u`. -/
def intervalDomainLpDiffusionTest
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ)
    (t : ℝ) (x : intervalDomain.Point) : ℝ :=
  |u t x| ^ (pExp - 2) * u t x

/-- The diffusion integral before integration by parts. -/
def intervalDomainLpDiffusionIntegral
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral
    (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomain.laplacian (u t) x)

/-- The derivative-pair dissipation after interval integration by parts. -/
def intervalDomainLpDiffusionDissipation
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomainDerivativePairIntegral
    (intervalDomainLpDiffusionTest pExp u t) (u t)

/-- The weighted gradient term controlled by the cross-diffusion bootstrap
estimate.  Turning the derivative-pair dissipation into this expression is a
separate spatial chain-rule/coercivity input. -/
def intervalDomainLpWeightedGradientDissipation
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral
    (fun x => (u t x) ^ (pExp - 2) * (intervalDomain.gradNorm (u t) x) ^ 2)

/-- Chemotaxis contribution in the weighted Lp energy identity. -/
def intervalDomainLpChemotaxisIntegral
    (params : CM2Params) (pExp : ℝ)
    (u v : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral
    (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomain.chemotaxisDiv params (u t) (v t) x)

/-- Logistic contribution in the weighted Lp energy identity. -/
def intervalDomainLpLogisticIntegral
    (params : CM2Params) (pExp : ℝ)
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral
    (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        (u t x * (params.a - params.b * (u t x) ^ params.α)))

/-- Exact conditional Lp energy balance after the Neumann boundary term has
been removed.

The three analytic frontiers are explicit:
* `hLpTime`: time chain rule and differentiation under the interval integral;
* `hPDEIntegral`: inserting the PDE into the weighted interval integral;
* `hIBP`: spatial integration by parts for the lifted interval functions. -/
theorem intervalDomain_lp_energy_balance_of_criteria
    {params : CM2Params} {T pExp t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hpExp : pExp ≠ 0) (ht0 : 0 < t) (htT : t < T)
    (hLpTime : ∀ s, 0 < s → s < T →
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) s =
        pExp * intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u s))
    (hPDEIntegral :
      intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t) =
        intervalDomainLpDiffusionIntegral pExp u t -
          params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
          intervalDomainLpLogisticIntegral params pExp u t)
    (hIBP :
      intervalDomainLpDiffusionIntegral pExp u t =
        intervalDomainNeumannBoundaryTerm
            (intervalDomainLpDiffusionTest pExp u t) (u t) -
          intervalDomainLpDiffusionDissipation pExp u t)
    (hNeuR : intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint = 0) :
    (1 / pExp) *
        deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
      intervalDomainLpDiffusionDissipation pExp u t =
        -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
          intervalDomainLpLogisticIntegral params pExp u t := by
  have htime :=
    intervalDomain_lp_energy_identity_scaled_of_time_criterion
      (pExp := pExp) (T := T) (u := u) hpExp hLpTime t ht0 htT
  have hIBP' :
      intervalDomain.integral
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              intervalDomain.laplacian (u t) x) =
        intervalDomainNeumannBoundaryTerm
            (intervalDomainLpDiffusionTest pExp u t) (u t) -
          intervalDomainDerivativePairIntegral
            (intervalDomainLpDiffusionTest pExp u t) (u t) := by
    simpa [intervalDomainLpDiffusionIntegral,
      intervalDomainLpDiffusionDissipation] using hIBP
  have hdiff :=
    intervalDomain_integrationByParts_neumann_of_boundary_identity
      (intervalDomainLpDiffusionTest pExp u t) (u t) hIBP' hNeuR hNeuL
  have hdiff_named :
      intervalDomainLpDiffusionIntegral pExp u t =
        -intervalDomainLpDiffusionDissipation pExp u t := by
    simpa [intervalDomainLpDiffusionIntegral,
      intervalDomainLpDiffusionDissipation] using hdiff
  calc
    (1 / pExp) *
          deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        intervalDomainLpDiffusionDissipation pExp u t
        = intervalDomain.integral
            (intervalDomainLpEnergyWeightedTimeTerm pExp u t) +
          intervalDomainLpDiffusionDissipation pExp u t := by
            rw [htime]
    _ =
        (intervalDomainLpDiffusionIntegral pExp u t -
            params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
            intervalDomainLpLogisticIntegral params pExp u t) +
          intervalDomainLpDiffusionDissipation pExp u t := by
            rw [hPDEIntegral]
    _ =
        -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
          intervalDomainLpLogisticIntegral params pExp u t := by
            rw [hdiff_named]
            ring

/-- Conditional Lp energy inequality with chemotaxis controlled by the
cross-diffusion energy term.  `hDiffusionCoercive` is the remaining spatial
chain-rule/coercivity bridge from the derivative-pair dissipation to the
weighted gradient dissipation. -/
theorem intervalDomain_lp_energy_gradient_inequality_of_criteria
    {params : CM2Params} {T pExp A chiBound t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hpExp : pExp ≠ 0) (ht0 : 0 < t) (htT : t < T)
    (hLpTime : ∀ s, 0 < s → s < T →
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) s =
        pExp * intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u s))
    (hPDEIntegral :
      intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t) =
        intervalDomainLpDiffusionIntegral pExp u t -
          params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
          intervalDomainLpLogisticIntegral params pExp u t)
    (hIBP :
      intervalDomainLpDiffusionIntegral pExp u t =
        intervalDomainNeumannBoundaryTerm
            (intervalDomainLpDiffusionTest pExp u t) (u t) -
          intervalDomainLpDiffusionDissipation pExp u t)
    (hNeuR : intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint = 0)
    (hDiffusionCoercive :
      A * intervalDomainLpWeightedGradientDissipation pExp u t ≤
        intervalDomainLpDiffusionDissipation pExp u t)
    (hCrossControl :
      -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t ≤
        chiBound *
          intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t)) :
    (1 / pExp) *
        deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
      A * intervalDomainLpWeightedGradientDissipation pExp u t ≤
        chiBound *
          intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) +
          intervalDomainLpLogisticIntegral params pExp u t := by
  have hbalance :=
    intervalDomain_lp_energy_balance_of_criteria
      (params := params) (T := T) (pExp := pExp) (t := t)
      (u := u) (v := v) hpExp ht0 htT hLpTime hPDEIntegral hIBP hNeuR hNeuL
  calc
    (1 / pExp) *
          deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        A * intervalDomainLpWeightedGradientDissipation pExp u t
        ≤
          (1 / pExp) *
              deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
            intervalDomainLpDiffusionDissipation pExp u t := by
            linarith
    _ =
        -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
          intervalDomainLpLogisticIntegral params pExp u t := hbalance
    _ ≤
        chiBound *
          intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) +
          intervalDomainLpLogisticIntegral params pExp u t := by
          linarith


/-- A concrete Young-absorption coefficient: choosing
`eps = A / (2 * (chiBound + 1))` makes the scaled cross term at most half of
the available diffusion coefficient. -/
theorem intervalDomain_young_absorption_coefficient_half
    {A chiBound : ℝ} (hA : 0 < A) (hchiBound : 0 ≤ chiBound) :
    chiBound * (A / (2 * (chiBound + 1))) ≤ A / 2 := by
  have hchi1_pos : 0 < chiBound + 1 := by linarith
  have hden_pos : 0 < 2 * (chiBound + 1) := by positivity
  have hratio : chiBound / (chiBound + 1) ≤ 1 := by
    rw [div_le_one hchi1_pos]
    linarith
  have hA2_nonneg : 0 ≤ A / 2 := by positivity
  have heq :
      chiBound * (A / (2 * (chiBound + 1))) =
        (A / 2) * (chiBound / (chiBound + 1)) := by
    field_simp [ne_of_gt hchi1_pos, ne_of_gt hden_pos]
  calc
    chiBound * (A / (2 * (chiBound + 1)))
        = (A / 2) * (chiBound / (chiBound + 1)) := heq
    _ ≤ (A / 2) * 1 :=
        mul_le_mul_of_nonneg_left hratio hA2_nonneg
    _ = A / 2 := by ring



















































/-! ### Bridges to the structured relative-Moser endpoint API -/














end Chemotaxis.Paper2.IntervalDomainEnergyStep

end
