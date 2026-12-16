/-
  Statement layer for Chen-Ruau-Shen,
  "Chemotaxis models with signal-dependent sensitivity and a logistic-type
  source, I: Boundedness and global existence".

  This file introduces a bounded-domain PDE interface and states the paper's
  main results against that interface.  It deliberately does not reuse the toy
  predicates in `Paper2/ChemotaxisParameters.lean`.
-/
import Chemotaxis.Paper2.ChemotaxisParameters
import Chemotaxis.Paper2.BoundedDomainDefinitions
import Chemotaxis.PDE.Interval.IntervalDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Chemotaxis.Paper2

open Filter Topology

namespace Chemotaxis.Paper2

noncomputable section

def positivePart (r : ℝ) : ℝ := max r 0

lemma positivePart_nonneg (r : ℝ) : 0 ≤ positivePart r := by
  exact le_max_right r 0

lemma le_positivePart (r : ℝ) : r ≤ positivePart r := by
  exact le_max_left r 0

lemma positivePart_eq_self_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    positivePart r = r := by
  simp [positivePart, hr]

lemma positivePart_eq_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    positivePart r = 0 := by
  simp [positivePart, hr]

lemma positivePart_eq_zero_iff {r : ℝ} :
    positivePart r = 0 ↔ r ≤ 0 := by
  constructor
  · intro h
    have hr : r ≤ positivePart r := le_positivePart r
    linarith
  · exact positivePart_eq_zero_of_nonpos

lemma positivePart_pos_iff {r : ℝ} :
    0 < positivePart r ↔ 0 < r := by
  constructor
  · intro h
    by_contra hn
    have hzero : positivePart r = 0 :=
      positivePart_eq_zero_of_nonpos (le_of_not_gt hn)
    linarith
  · intro hr
    have hle : r ≤ positivePart r := le_positivePart r
    linarith



def IsPaper2ClassicalSolution
    (D : BoundedDomainData) (p : CM2Params) (T : ℝ)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  0 < T ∧
    D.classicalRegularity T u v ∧
    -- **Positivity (closed domain).**  A paper solution is a POSITIVE classical
    -- solution (Chen–Ruau–Shen study positive classical solutions of (CM)
    -- throughout); under homogeneous Neumann BC the strong maximum principle
    -- forces `u > 0` up to the CLOSED boundary, not merely on the open interior.
    -- This closed-domain positivity is exactly what gives the elliptic source
    -- `ν·u^γ` a positive lower bound on the compact `[0,1]`, hence `C²`-Neumann
    -- regularity (cf. `SourceCoeffQuadraticDecay`).  Constant build-path
    -- constructors discharge it with a positive constant `c > 0`.
    (∀ t x, 0 < t → t < T → 0 < u t x) ∧
    -- **Nonnegativity of the chemical concentration (closed domain).**  A paper
    -- solution is a POSITIVE classical solution: alongside `u > 0`, the chemical
    -- concentration `v` is nonnegative (Chen–Ruau–Shen).  Unlike `u`, the
    -- concentration may vanish, so the faithful statement is `0 ≤ v` (not strict).
    -- This is exactly what the chemotactic flux quotient `(1+v)^{-β}` needs: it
    -- keeps `1 + v ≥ 1 > 0` on the compact `[0,1]`.  Build-path constructors set
    -- `v` to `0` or a positive constant, discharging `0 ≤ v` trivially.
    (∀ t x, 0 < t → t < T → 0 ≤ v t x) ∧
    (∀ t x, 0 < t → t < T → x ∈ D.inside →
      D.timeDeriv u t x =
        D.laplacian (u t) x
          - p.χ₀ * D.chemotaxisDiv p (u t) (v t) x
          + u t x * (p.a - p.b * (u t x) ^ p.α)) ∧
    (∀ t x, 0 < t → t < T → x ∈ D.inside →
      0 = D.laplacian (v t) x - p.μ * v t x + p.ν * (u t x) ^ p.γ) ∧
    (∀ t x, 0 < t → t < T → x ∈ D.boundary →
      D.normalDeriv (u t) x = 0 ∧ D.normalDeriv (v t) x = 0)

def IsPaper2GlobalClassicalSolution
    (D : BoundedDomainData) (p : CM2Params)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ T > 0, IsPaper2ClassicalSolution D p T u v

lemma IsPaper2ClassicalSolution.of_components
    {D : BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (hT : 0 < T)
    (hreg : D.classicalRegularity T u v)
    (hpos :
      ∀ t x, 0 < t → t < T → 0 < u t x)
    (hv_nonneg :
      ∀ t x, 0 < t → t < T → 0 ≤ v t x)
    (hpde_u :
      ∀ t x, 0 < t → t < T → x ∈ D.inside →
        D.timeDeriv u t x =
          D.laplacian (u t) x
            - p.χ₀ * D.chemotaxisDiv p (u t) (v t) x
            + u t x * (p.a - p.b * (u t x) ^ p.α))
    (hpde_v :
      ∀ t x, 0 < t → t < T → x ∈ D.inside →
        0 = D.laplacian (v t) x - p.μ * v t x + p.ν * (u t x) ^ p.γ)
    (hneumann :
      ∀ t x, 0 < t → t < T → x ∈ D.boundary →
        D.normalDeriv (u t) x = 0 ∧ D.normalDeriv (v t) x = 0) :
    IsPaper2ClassicalSolution D p T u v :=
  ⟨hT, hreg, hpos, hv_nonneg, hpde_u, hpde_v, hneumann⟩


lemma IsPaper2ClassicalSolution.T_pos
    {D : BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2ClassicalSolution D p T u v) :
    0 < T :=
  h.1

lemma IsPaper2ClassicalSolution.regularity
    {D : BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2ClassicalSolution D p T u v) :
    D.classicalRegularity T u v :=
  h.2.1

/-- Closed-domain positivity: `0 < u t x` at EVERY point `x` (including the
boundary), for any interior time.  This is the genuine paper content (positive
classical solution; strong maximum principle up to the Neumann boundary). -/
lemma IsPaper2ClassicalSolution.u_pos_prime
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 < u t x :=
  h.2.2.1 t x ht0 htT

/-- Interior positivity (backward-compatible accessor; the membership `hx` is
no longer needed since positivity now holds on the closed domain, but the
argument is kept so existing call sites are unchanged). -/
lemma IsPaper2ClassicalSolution.u_pos
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) (_hx : x ∈ D.inside) :
    0 < u t x :=
  h.2.2.1 t x ht0 htT

/-- Closed-domain nonnegativity of the chemical concentration: `0 ≤ v t x` at
EVERY point `x` (including the boundary), for any interior time.  Genuine paper
content (positive classical solution: `u > 0`, `v ≥ 0`). -/
lemma IsPaper2ClassicalSolution.v_nonneg
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 ≤ v t x :=
  h.2.2.2.1 t x ht0 htT

lemma IsPaper2ClassicalSolution.pde_u
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ D.inside) :
    D.timeDeriv u t x =
      D.laplacian (u t) x
        - p.χ₀ * D.chemotaxisDiv p (u t) (v t) x
        + u t x * (p.a - p.b * (u t x) ^ p.α) :=
  h.2.2.2.2.1 t x ht0 htT hx

lemma IsPaper2ClassicalSolution.pde_v
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ D.inside) :
    0 = D.laplacian (v t) x - p.μ * v t x + p.ν * (u t x) ^ p.γ :=
  h.2.2.2.2.2.1 t x ht0 htT hx

lemma IsPaper2ClassicalSolution.neumann
    {D : BoundedDomainData} {p : CM2Params} {T t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2ClassicalSolution D p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ D.boundary) :
    D.normalDeriv (u t) x = 0 ∧ D.normalDeriv (v t) x = 0 :=
  h.2.2.2.2.2.2 t x ht0 htT hx

lemma IsPaper2GlobalClassicalSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT


lemma IsPaper2GlobalClassicalSolution.u_pos
    {D : BoundedDomainData} {p : CM2Params} {t : ℝ}
    {u v : ℝ → D.Point → ℝ} {x : D.Point}
    (h : IsPaper2GlobalClassicalSolution D p u v)
    (ht0 : 0 < t) (hx : x ∈ D.inside) :
    0 < u t x := by
  have hT : 0 < t + 1 := by linarith
  exact (h.classical hT).u_pos ht0 (by linarith) hx




def InitialTrace
    (D : BoundedDomainData) (u₀ : D.Point → ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ →
    D.supNorm (fun x => u t x - u₀ x) < ε

lemma InitialTrace.eventually_small
    {D : BoundedDomainData} {u₀ : D.Point → ℝ} {u : ℝ → D.Point → ℝ}
    (h : InitialTrace D u₀ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      D.supNorm (fun x => u t x - u₀ x) < ε :=
  h ε hε

def PositiveInitialDatum (D : BoundedDomainData) (u₀ : D.Point → ℝ) : Prop :=
  D.initialAdmissible u₀ ∧ ∀ x, x ∈ D.inside → 0 < u₀ x

lemma PositiveInitialDatum.admissible
    {D : BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PositiveInitialDatum D u₀) :
    D.initialAdmissible u₀ :=
  h.1

lemma PositiveInitialDatum.pos
    {D : BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PositiveInitialDatum D u₀) {x : D.Point} (hx : x ∈ D.inside) :
    0 < u₀ x :=
  h.2 x hx

/-- Paper-faithful positive initial datum (Shen Paper 2, Prop 1.1 / eq. (1.11)):
admissible data together with a *uniform* positive floor on the *closed* domain,
i.e. `inf_{x} u₀(x) > 0`.  This is strictly stronger than `PositiveInitialDatum`,
which only asks for positivity on the open interior `D.inside` and would wrongly
allow data like `x(1−x)` whose infimum is `0` (data the paper excludes). -/
def PaperPositiveInitialDatum (D : BoundedDomainData) (u₀ : D.Point → ℝ) : Prop :=
  D.initialAdmissible u₀ ∧ ∃ η : ℝ, 0 < η ∧ ∀ x : D.Point, η ≤ u₀ x

lemma PaperPositiveInitialDatum.admissible
    {D : BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    D.initialAdmissible u₀ :=
  h.1

/-- The uniform floor witness: `∃ η > 0, ∀ x, η ≤ u₀ x`. -/
lemma PaperPositiveInitialDatum.floor
    {D : BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : D.Point, η ≤ u₀ x :=
  h.2

/-- The paper-faithful datum projects onto the weaker interior-positivity datum:
the uniform floor `η ≤ u₀ x` with `0 < η` gives `0 < u₀ x` everywhere, in
particular on `D.inside`. -/
lemma PaperPositiveInitialDatum.toPositive
    {D : BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    PositiveInitialDatum D u₀ := by
  refine ⟨h.1, ?_⟩
  obtain ⟨η, hη, hfloor⟩ := h.2
  intro x _hx
  exact lt_of_lt_of_le hη (hfloor x)

def IsPaper2Bounded (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) : Prop :=
  ∃ M, ∀ᶠ t in atTop, D.supNorm (u t) ≤ M

lemma IsPaper2Bounded.eventually_bound
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ}
    (h : IsPaper2Bounded D u) :
    ∃ M, ∀ᶠ t in atTop, D.supNorm (u t) ≤ M :=
  h


lemma IsPaper2Bounded.of_forall_ge_supNorm_le
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {T M : ℝ}
    (h : ∀ t, T ≤ t → D.supNorm (u t) ≤ M) :
    IsPaper2Bounded D u := by
  exact ⟨M, eventually_atTop.mpr ⟨T, h⟩⟩


def IsPaper2BoundedBefore
    (D : BoundedDomainData) (Tmax : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∃ M, ∀ t, 0 < t → t < Tmax → D.supNorm (u t) ≤ M



def LpPowerBoundedBefore
    (D : BoundedDomainData) (pExp Tmax : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∃ C, ∀ t, 0 < t → t < Tmax →
    D.integral (fun x => (u t x) ^ pExp) ≤ C



def MassConservedBefore
    (D : BoundedDomainData) (Tmax : ℝ)
    (u₀ : D.Point → ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ t, 0 < t → t < Tmax → D.integral (u t) = D.integral u₀


def LogisticMassUpperBoundBefore
    (D : BoundedDomainData) (p : CM2Params) (Tmax : ℝ)
    (u₀ : D.Point → ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ t, 0 < t → t < Tmax →
    D.integral (u t) ≤
      max (D.integral u₀) (((p.a / p.b) ^ (1 / p.α)) * D.volume)


def SupNormNonincreasingOn
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) (I : Set ℝ) : Prop :=
  ∀ t₁, t₁ ∈ I → ∀ t₂, t₂ ∈ I → t₁ ≤ t₂ →
    D.supNorm (u t₂) ≤ D.supNorm (u t₁)



/-! ### Concrete interval semigroup bridges

These theorems expose the audit-passing interval operator from
`PDE/Interval/IntervalDomain.lean` at the Paper2 statement layer.  They are not
projections from `SemigroupEstimateData`; the proofs call the concrete kernel
estimates for the restricted reflected heat operator on `[0,L]`.
-/

































def WeightedGradientEstimate
    (D : BoundedDomainData) (pExp beta gamma Mstar T : ℝ)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ t, 0 < t → t < T →
    D.integral
        (fun x => (D.gradNorm (v t) x) ^ (2 * pExp) / (v t x) ^ pExp) ≤
      Mstar * D.integral (fun x => (u t x) ^ (gamma * pExp)) ∧
    D.integral
        (fun x =>
          (D.gradNorm (v t) x) ^ (2 * pExp) /
            (1 + v t x) ^ ((1 + beta) * pExp)) ≤
      (Theta_beta beta) ^ pExp * Mstar *
        D.integral (fun x => (u t x) ^ (gamma * pExp))

def WeightedSignalEstimate
    (D : BoundedDomainData) (pExp beta gamma eps Ceps T : ℝ)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ t, 0 < t → t < T →
    D.integral (fun x => (v t x) ^ (pExp + 1) / (1 + v t x) ^ beta) ≤
      eps *
          D.integral
            (fun x => (u t x) ^ (gamma * (pExp + 1)) / (1 + v t x) ^ beta) +
        Ceps *
          (D.integral
            (fun x => v t x / (1 + v t x) ^ (beta / (pExp + 1)))) ^ (pExp + 1)




def LpBootstrapEnergyInequality
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ)
    (T rho p0 : ℝ) : Prop :=
  ∀ pExp, p0 ≤ pExp →
    ∃ A > 0, ∃ B > 0, ∃ K > 0, ∃ L,
      ∀ t, 0 < t → t < T →
        (1 / pExp) *
            deriv (fun τ => D.integral (fun x => (u τ x) ^ pExp)) t +
          A *
            D.integral
              (fun x =>
                (D.gradNorm (fun y => (u t y) ^ (pExp / 2)) x) ^ 2) +
          B * D.integral (fun x => (u t x) ^ pExp) ≤
        K * D.integral (fun x => (u t x) ^ (pExp + rho)) + L


def CrossDiffusionBootstrapEstimate
    (D : BoundedDomainData) (p : CM2Params) (T rho : ℝ)
    (u v : ℝ → D.Point → ℝ) : Prop :=
  ∀ eps > 0, ∀ pExp > 1, ∃ Ceps,
    ∀ t, 0 < t → t < T →
      D.crossDiffusionEnergyTerm p pExp (u t) (v t) ≤
        eps *
            D.integral
              (fun x => (u t x) ^ (pExp - 2) * (D.gradNorm (u t) x) ^ 2) +
          Ceps * D.integral (fun x => (u t x) ^ (pExp + rho))

def LpMassGradientInterpolationEstimate
    (D : BoundedDomainData) (pExp eps Ceps T : ℝ)
    (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ t, 0 < t → t < T →
    D.integral (fun x => (u t x) ^ pExp) ≤
      eps *
          D.integral
            (fun x => (u t x) ^ (pExp - 2) * (D.gradNorm (u t) x) ^ 2) +
        Ceps * (D.integral (u t)) ^ pExp



def FiniteHorizonAlternative
    (D : BoundedDomainData) (Tmax : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  (∀ M, ∃ t x, 0 < t ∧ t < Tmax ∧ x ∈ D.inside ∧ M < u t x) ∨
    (∀ δ > 0, ∃ t x, 0 < t ∧ t < Tmax ∧ x ∈ D.inside ∧ u t x < δ)


def MGeOneFiniteHorizonAlternative
    (D : BoundedDomainData) (Tmax : ℝ) (u : ℝ → D.Point → ℝ) : Prop :=
  ∀ M, ∃ t x, 0 < t ∧ t < Tmax ∧ x ∈ D.inside ∧ M < u t x


/-! ### Paper-faithful maximal-continuation carrier

The main theorems in the source paper concern the distinguished maximal
classical solution.  A bare existential solution on one short time interval
does not encode that object.  The carrier below records the two branches of
the standard continuation theorem: either a finite maximal horizon carrying
the paper's blow-up/vanishing alternative, or one global classical solution.
-/

/-- A maximal-continuation branch for the Paper 2 system and one initial
datum.  In the finite branch, the extra `mge` field records Proposition 1.1's
sharper alternative when `m ≥ 1`: finite maximal time forces upper blow-up,
not merely loss of the positive lower floor. -/
inductive Paper2MaximalContinuation
    (D : BoundedDomainData) (p : CM2Params) (u₀ : D.Point → ℝ) : Type
  | finite
      (Tmax : ℝ) (u v : ℝ → D.Point → ℝ)
      (Tmax_pos : 0 < Tmax)
      (solution : IsPaper2ClassicalSolution D p Tmax u v)
      (initialTrace : InitialTrace D u₀ u)
      (alternative : FiniteHorizonAlternative D Tmax u)
      (mge : 1 ≤ p.m → MGeOneFiniteHorizonAlternative D Tmax u)
  | global
      (u v : ℝ → D.Point → ℝ)
      (solution : IsPaper2GlobalClassicalSolution D p u v)
      (initialTrace : InitialTrace D u₀ u)

namespace Paper2MaximalContinuation

/-- Whether a maximal-continuation carrier is on its global branch. -/
def IsGlobal
    {D : BoundedDomainData} {p : CM2Params} {u₀ : D.Point → ℝ} :
    Paper2MaximalContinuation D p u₀ → Prop
  | .finite .. => False
  | .global .. => True

/-- The paper's boundedness assertion on either maximal-continuation branch:
uniformly before the finite maximal horizon, or eventually uniformly on a
global trajectory. -/
def IsBounded
    {D : BoundedDomainData} {p : CM2Params} {u₀ : D.Point → ℝ} :
    Paper2MaximalContinuation D p u₀ → Prop
  | .finite Tmax u _v _hT _hsol _htrace _halt _hmge =>
      IsPaper2BoundedBefore D Tmax u
  | .global u _v _hsol _htrace => IsPaper2Bounded D u

end Paper2MaximalContinuation

def chiBeta (p : CM2Params) : ℝ :=
  2 * (2 * p.β - 1) / max 2 (p.γ * (p.N : ℝ))

/-- Paper-faithful amended Theorem 1.2.

The guard `a = 0 ∨ 0 < b` excludes exactly the false nonnegative-parameter
branch `0 < a ∧ b = 0`.  Unlike the legacy repository statement, the slow
branch is a statement about every branch of the maximal continuation, and it
also requires that such a branch exists.  In the critical `m = 1` case every
maximal branch is global and bounded. -/
def CorrectedTheorem_1_2 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  (p.a = 0 ∨ 0 < p.b) → 1 ≤ p.β →
    ((0 < p.m → p.m < 1 →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        Nonempty (Paper2MaximalContinuation D p u₀) ∧
          ∀ branch : Paper2MaximalContinuation D p u₀,
            branch.IsBounded) ∧
    (p.m = 1 → p.χ₀ < chiBeta p →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        Nonempty (Paper2MaximalContinuation D p u₀) ∧
          ∀ branch : Paper2MaximalContinuation D p u₀,
            branch.IsGlobal ∧ branch.IsBounded))

lemma chiBeta_denom_pos (p : CM2Params) :
    0 < max (2 : ℝ) (p.γ * (p.N : ℝ)) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)

lemma chiBeta_pos_of_one_le_beta (p : CM2Params) (hβ : 1 ≤ p.β) :
    0 < chiBeta p := by
  unfold chiBeta
  have hnum : 0 < 2 * (2 * p.β - 1) := by nlinarith
  exact div_pos hnum (chiBeta_denom_pos p)




lemma lt_chiBeta_of_lt_min_half_sqrt
    (p : CM2Params) {chi : ℝ} (hβ : 1 ≤ p.β)
    (hchi : chi < min (chiBeta p / 2) (Real.sqrt (chiBeta p))) :
    chi < chiBeta p := by
  have hhalf : chi < chiBeta p / 2 := lt_of_lt_of_le hchi (min_le_left _ _)
  have hpos : 0 < chiBeta p := chiBeta_pos_of_one_le_beta p hβ
  nlinarith









structure SemigroupEstimateData (D : BoundedDomainData) where
  lpNorm : ℝ → (D.Point → ℝ) → ℝ
  vectorLpNorm : ℝ → (D.Point → ℝ) → ℝ
  fractionalNorm : ℝ → ℝ → (D.Point → ℝ) → ℝ
  semigroup : ℝ → (D.Point → ℝ) → D.Point → ℝ
  divergenceSemigroup : ℝ → (D.Point → ℝ) → D.Point → ℝ
  embeddingNorm : ℝ → ℝ → ℝ → (D.Point → ℝ) → ℝ

def Lemma_2_1 (D : BoundedDomainData) (p : CM2Params)
    (S : SemigroupEstimateData D) : Prop :=
  (∀ sigma q delta, 0 ≤ sigma → 1 ≤ q → 0 < delta → delta < p.μ →
    ∃ C > 0, ∀ t > 0, ∀ u : D.Point → ℝ,
      S.fractionalNorm sigma q (S.semigroup t u) ≤
        C * t ^ (-sigma) * Real.exp (-delta * t) * S.lpNorm q u) ∧
  (∀ sigma, 0 < sigma → sigma ≤ 1 →
    ∃ C > 0, ∀ t > 0, ∀ u : D.Point → ℝ,
      S.lpNorm 2 (fun x => S.semigroup t u x - u x) ≤
        C * t ^ sigma * S.fractionalNorm sigma 2 u)














lemma Psi_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Psi_beta beta := by
  unfold Psi_beta
  positivity

lemma Psi_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Psi_beta beta := by
  unfold Psi_beta
  positivity

lemma Psi_beta_zero :
    Psi_beta 0 = 0 := by
  norm_num [Psi_beta]

lemma beta_div_one_add_beta_hasDerivAt {beta : ℝ} (hbeta : 0 < beta) :
    HasDerivAt (fun b : ℝ => b / (1 + b)) (1 / (1 + beta) ^ 2) beta := by
  have hden : 1 + beta ≠ 0 := by linarith
  have hden_deriv : HasDerivAt (fun b : ℝ => 1 + b) 1 beta := by
    have hsimpa := ((hasDerivAt_const beta (1 : ℝ)).add (hasDerivAt_id beta))
    simp only [zero_add] at hsimpa
    exact hsimpa
  have hraw :
      HasDerivAt (fun b : ℝ => b / (1 + b))
        ((1 * (1 + beta) - beta * 1) / (1 + beta) ^ 2) beta := by
    have hsimpa := (hasDerivAt_id beta).div hden_deriv hden
    exact hsimpa
  convert hraw using 1
  field_simp [hden]
  ring_nf

lemma Psi_beta_hasDerivAt_raw {beta : ℝ} (hbeta : 0 < beta) :
    HasDerivAt Psi_beta
      ((1 / (1 + beta) ^ 2) * (1 + beta) *
          (beta / (1 + beta)) ^ ((1 + beta) - 1) +
        1 * (beta / (1 + beta)) ^ (1 + beta) *
          Real.log (beta / (1 + beta)))
      beta := by
  have hbase : 0 < beta / (1 + beta) := by positivity
  have hexp_deriv : HasDerivAt (fun b : ℝ => 1 + b) 1 beta := by
    have hsimpa := ((hasDerivAt_const beta (1 : ℝ)).add (hasDerivAt_id beta))
    simp only [zero_add] at hsimpa
    exact hsimpa
  unfold Psi_beta
  exact (beta_div_one_add_beta_hasDerivAt hbeta).rpow
    hexp_deriv hbase

lemma Psi_beta_deriv_raw {beta : ℝ} (hbeta : 0 < beta) :
    deriv Psi_beta beta =
      (1 / (1 + beta) ^ 2) * (1 + beta) *
          (beta / (1 + beta)) ^ ((1 + beta) - 1) +
        1 * (beta / (1 + beta)) ^ (1 + beta) *
          Real.log (beta / (1 + beta)) :=
  (Psi_beta_hasDerivAt_raw hbeta).deriv

lemma Psi_beta_deriv_eq {beta : ℝ} (hbeta : 0 < beta) :
    deriv Psi_beta beta =
      Psi_beta beta * (1 / beta + Real.log (beta / (1 + beta))) := by
  have hden_pos : 0 < 1 + beta := by linarith
  have hq_pos : 0 < beta / (1 + beta) := div_pos hbeta hden_pos
  have hpow :
      (beta / (1 + beta)) ^ ((1 + beta) - 1) =
        (beta / (1 + beta)) ^ (1 + beta) / (beta / (1 + beta)) := by
    simpa using Real.rpow_sub hq_pos (1 + beta) 1
  rw [Psi_beta_deriv_raw hbeta]
  unfold Psi_beta
  rw [hpow]
  field_simp [ne_of_gt hbeta, ne_of_gt hden_pos, ne_of_gt hq_pos]

lemma Psi_beta_log_factor_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < 1 / beta + Real.log (beta / (1 + beta)) := by
  have hx_pos : 0 < 1 + 1 / beta := by positivity
  have hx_ne : 1 + 1 / beta ≠ 1 := by
    intro h
    have hinv_pos : 0 < 1 / beta := by positivity
    linarith
  have hlog_lt := Real.log_lt_sub_one_of_pos hx_pos hx_ne
  have hquot : beta / (1 + beta) = (1 + 1 / beta)⁻¹ := by
    field_simp [ne_of_gt hbeta, ne_of_gt (by linarith : 0 < 1 + beta)]
    ring
  rw [hquot, Real.log_inv]
  linarith

lemma Psi_beta_deriv_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < deriv Psi_beta beta := by
  rw [Psi_beta_deriv_eq hbeta]
  exact mul_pos (Psi_beta_pos hbeta) (Psi_beta_log_factor_pos hbeta)

lemma Psi_beta_strictMonoOn_Ioi :
    StrictMonoOn Psi_beta (Set.Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro beta hbeta
    exact (Psi_beta_hasDerivAt_raw hbeta).continuousAt.continuousWithinAt
  · intro beta hbeta
    exact Psi_beta_deriv_pos (by simpa using hbeta)





lemma Psi_beta_lt_self {beta : ℝ} (hbeta : 0 < beta) :
    Psi_beta beta < beta := by
  unfold Psi_beta
  have hden_pos : 0 < 1 + beta := by linarith
  have hbase_pos : 0 < beta / (1 + beta) := div_pos hbeta hden_pos
  have hbase_lt_one : beta / (1 + beta) < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  calc
    (beta / (1 + beta)) ^ (1 + beta) < beta / (1 + beta) :=
      Real.rpow_lt_self_of_lt_one hbase_pos hbase_lt_one (by linarith)
    _ < beta := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith

lemma Psi_beta_le_self {beta : ℝ} (hbeta : 0 ≤ beta) :
    Psi_beta beta ≤ beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Psi_beta_zero]
  · exact le_of_lt (Psi_beta_lt_self (lt_of_le_of_ne hbeta (Ne.symm hzero)))

lemma Psi_beta_eq_at_inv {beta : ℝ} (hbeta : 0 < beta) :
    beta * (1 / beta) / (1 + 1 / beta) ^ (1 + beta) = Psi_beta beta := by
  have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
  have hden_pos : 0 < 1 + beta := by linarith
  have hbase :
      1 + 1 / beta = (1 + beta) / beta := by
    field_simp [hbeta_ne]
    ring
  have hquot :
      (1 + beta) / beta = (beta / (1 + beta))⁻¹ := by
    field_simp [hbeta_ne, ne_of_gt hden_pos]
  have hfrac_nonneg : 0 ≤ beta / (1 + beta) :=
    div_nonneg hbeta.le hden_pos.le
  unfold Psi_beta
  rw [show beta * (1 / beta) = 1 by field_simp [hbeta_ne]]
  rw [hbase, hquot, Real.inv_rpow hfrac_nonneg]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos (div_pos hbeta hden_pos) (1 + beta))]



lemma one_add_inv_tendsto_one_atTop :
    Tendsto (fun beta : ℝ => 1 + 1 / beta) atTop (𝓝 1) := by
  have hinv : Tendsto (fun beta : ℝ => 1 / beta) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  simpa using tendsto_const_nhds.add hinv

lemma one_add_inv_rpow_one_add_tendsto_exp :
    Tendsto (fun beta : ℝ => (1 + 1 / beta) ^ (1 + beta)) atTop
      (𝓝 (Real.exp 1)) := by
  have hp : Tendsto (fun beta : ℝ => (1 + 1 / beta) ^ beta) atTop
      (𝓝 (Real.exp 1)) := by
    simpa [one_div] using Real.tendsto_one_add_div_rpow_exp 1
  have hbase : Tendsto (fun beta : ℝ => 1 + 1 / beta) atTop (𝓝 1) :=
    one_add_inv_tendsto_one_atTop
  have heq :
      (fun beta : ℝ => (1 + 1 / beta) ^ beta * (1 + 1 / beta)) =ᶠ[atTop]
        fun beta : ℝ => (1 + 1 / beta) ^ (1 + beta) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with beta hbeta
    have hbase_pos : 0 < 1 + 1 / beta := by positivity
    rw [show 1 + beta = beta + 1 by ring]
    rw [Real.rpow_add hbase_pos]
    rw [Real.rpow_one]
  simpa using (hp.mul hbase).congr' heq

lemma Psi_beta_tendsto_atTop :
    Tendsto Psi_beta atTop (𝓝 (Real.exp (-1))) := by
  have hlim :
      Tendsto (fun beta : ℝ => ((1 + 1 / beta) ^ (1 + beta))⁻¹)
        atTop (𝓝 ((Real.exp 1)⁻¹)) :=
    one_add_inv_rpow_one_add_tendsto_exp.inv₀ (by positivity)
  have heq :
      (fun beta : ℝ => Psi_beta beta) =ᶠ[atTop]
        fun beta : ℝ => ((1 + 1 / beta) ^ (1 + beta))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with beta hbeta
    have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
    have hbase_nonneg : 0 ≤ 1 + 1 / beta := by positivity
    have hquot : beta / (1 + beta) = (1 + 1 / beta)⁻¹ := by
      field_simp [hbeta_ne, ne_of_gt (by linarith : 0 < 1 + beta)]
      ring
    unfold Psi_beta
    rw [hquot, Real.inv_rpow hbase_nonneg]
  have hinv_exp : (Real.exp 1)⁻¹ = Real.exp (-1) := by
    rw [← Real.exp_neg]
  simpa [hinv_exp] using hlim.congr' heq.symm

lemma Psi_beta_tendsto_atRight_zero :
    Tendsto Psi_beta (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine squeeze_zero' (f := Psi_beta) (g := fun beta : ℝ => beta) ?_ ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun beta hbeta =>
      Psi_beta_nonneg (le_of_lt hbeta)
  · exact eventually_nhdsWithin_of_forall fun beta hbeta =>
      Psi_beta_le_self (le_of_lt hbeta)
  · exact
      (tendsto_id :
        Tendsto (fun beta : ℝ => beta) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
        nhdsWithin_le_nhds





lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity

lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]

lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))

lemma Theta_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Theta_beta beta := by
  exact (Theta_beta_pos_of_nonneg hbeta).le

lemma Psi_beta_eq_beta_mul_Theta_beta {beta : ℝ} (hbeta : 0 < beta) :
    Psi_beta beta = beta * Theta_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  unfold Psi_beta Theta_beta
  rw [Real.div_rpow hbeta.le hden_pos.le]
  rw [show 1 + beta = beta + 1 by ring]
  rw [Real.rpow_add_one hbeta.ne' beta]
  have hden_nonneg : 0 ≤ beta + 1 := by linarith
  rw [Real.rpow_neg hden_nonneg]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0 < beta + 1) (beta + 1))]

lemma Theta_beta_lt_one {beta : ℝ} (hbeta : 0 < beta) :
    Theta_beta beta < 1 := by
  have h := Psi_beta_lt_self hbeta
  rw [Psi_beta_eq_beta_mul_Theta_beta hbeta] at h
  rw [← div_self (ne_of_gt hbeta)]
  rw [lt_div_iff₀ hbeta]
  rwa [mul_comm]

lemma Theta_beta_le_one {beta : ℝ} (hbeta : 0 ≤ beta) :
    Theta_beta beta ≤ 1 := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
  · exact le_of_lt (Theta_beta_lt_one (lt_of_le_of_ne hbeta (Ne.symm hzero)))





/-- Direct scalar form of Paper2 Lemma 2.5, without going through the
theorem-shaped `Prop` wrapper. -/
theorem Lemma_2_5_direct
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  have hvden_pos : 0 < 1 + v := by linarith
  have hweights : 1 / (1 + beta) + beta / (1 + beta) = 1 := by
    field_simp [ne_of_gt hden_pos]
  have hgm :=
    Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 1 / (1 + beta) by positivity)
      (show 0 ≤ beta / (1 + beta) by positivity)
      (mul_nonneg hbeta.le hv.le)
      (show 0 ≤ (1 : ℝ) by norm_num)
      hweights
      (p₁ := beta * v) (p₂ := 1)
  have hgm' :
      (beta * v) ^ (1 / (1 + beta)) ≤ beta * (1 + v) / (1 + beta) := by
    calc
      (beta * v) ^ (1 / (1 + beta))
          ≤ beta / (beta + 1) + (beta + 1)⁻¹ * (beta * v) := by
            simpa [Real.one_rpow, one_div, add_comm] using hgm
      _ = beta * (1 + v) / (1 + beta) := by
            field_simp [ne_of_gt hden_pos]
            ring
  have hpow :=
    Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg hbeta.le hv.le) _)
      hgm' (show 0 ≤ 1 + beta by linarith)
  have hleft_eq :
      ((beta * v) ^ (1 / (1 + beta))) ^ (1 + beta) = beta * v := by
    rw [← Real.rpow_mul (mul_nonneg hbeta.le hv.le)]
    have hprod : 1 / (1 + beta) * (1 + beta) = 1 := by
      field_simp [ne_of_gt hden_pos]
    rw [hprod, Real.rpow_one]
  have hrhs_eq :
      (beta * (1 + v) / (1 + beta)) ^ (1 + beta) =
        Psi_beta beta * (1 + v) ^ (1 + beta) := by
    have hbase : beta * (1 + v) / (1 + beta) = (beta / (1 + beta)) * (1 + v) := by
      ring
    rw [hbase]
    rw [Real.mul_rpow (div_nonneg hbeta.le hden_pos.le) hvden_pos.le]
    rfl
  have hmain : beta * v ≤ Psi_beta beta * (1 + v) ^ (1 + beta) := by
    rw [hleft_eq, hrhs_eq] at hpow
    exact hpow
  have hden_rpow_pos : 0 < (1 + v) ^ (1 + beta) :=
    Real.rpow_pos_of_pos hvden_pos _
  exact (div_le_iff₀ hden_rpow_pos).mpr hmain



/-- Paper2 Lemma 2.5 as a sharp bound: every positive `v` is bounded by
`Psi_beta beta`, and equality is attained by the positive point `1 / beta`.
Implied by `Chemotaxis.Paper2.Lemma_2_5_full_statement`. -/
theorem Lemma_2_5_sharp_bound
    {beta : ℝ} (hbeta : 0 < beta) :
    (∀ v > 0, beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta) ∧
      ∃ v > 0, beta * v / (1 + v) ^ (1 + beta) = Psi_beta beta := by
  refine ⟨?_, ?_⟩
  · intro v hv
    exact Chemotaxis.Paper2.Lemma_2_5_direct hbeta hv
  · refine ⟨1 / beta, div_pos one_pos hbeta, ?_⟩
    exact Chemotaxis.Paper2.Psi_beta_eq_at_inv hbeta



/-- End-to-end form of the full scalar content of Paper2 Lemma 2.5: the
pointwise inequality, equality at `1 / beta`, strict monotonicity of the sharp
constant, and the two endpoint limits. -/
theorem Lemma_2_5_full_statement :
    (∀ beta v : ℝ, 0 < beta → 0 < v →
      beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta) ∧
    (∀ beta : ℝ, 0 < beta →
      beta * (1 / beta) / (1 + 1 / beta) ^ (1 + beta) =
        Psi_beta beta) ∧
    StrictMonoOn Psi_beta (Set.Ioi (0 : ℝ)) ∧
    Tendsto Psi_beta (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto Psi_beta atTop (𝓝 (Real.exp (-1))) := by
  exact ⟨
    (fun beta v hbeta hv => Lemma_2_5_direct hbeta hv),
    fun beta hbeta => Chemotaxis.Paper2.Psi_beta_eq_at_inv hbeta,
    Psi_beta_strictMonoOn_Ioi, Psi_beta_tendsto_atRight_zero,
    Psi_beta_tendsto_atTop⟩













/-- Normalized `Theta_beta` form of Paper2 Lemma 2.5.  This is the same sharp
bound after dividing the Lemma 2.5 expression by the positive parameter
`beta`. -/
theorem Lemma_2_5_normalized_Theta_bound
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    v / (1 + v) ^ (1 + beta) ≤ Theta_beta beta := by
  have h :=
    Chemotaxis.Paper2.Lemma_2_5_direct (beta := beta) (v := v) hbeta hv
  rw [Psi_beta_eq_beta_mul_Theta_beta hbeta] at h
  have hmul :
      beta * (v / (1 + v) ^ (1 + beta)) ≤
        beta * Theta_beta beta := by
    simpa [mul_div_assoc] using h
  exact le_of_mul_le_mul_left hmul hbeta



def AbstractLpBootstrapHypothesis
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ)
    (N T rho p0 : ℝ) : Prop :=
  0 < rho ∧
    0 < T ∧
    max 1 (rho * N / 2) < p0 ∧
    LpPowerBoundedBefore D p0 T u

def Lemma_2_6 (D : BoundedDomainData) : Prop :=
  ∀ N > 0, ∀ u : ℝ → D.Point → ℝ, ∀ T rho p0,
    AbstractLpBootstrapHypothesis D u N T rho p0 →
      LpBootstrapEnergyInequality D u T rho p0 →
        ∀ pExp > 1, LpPowerBoundedBefore D pExp T u

lemma AbstractLpBootstrapHypothesis.rho_pos
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {N T rho p0 : ℝ}
    (h : AbstractLpBootstrapHypothesis D u N T rho p0) :
    0 < rho :=
  h.1

lemma AbstractLpBootstrapHypothesis.T_pos
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {N T rho p0 : ℝ}
    (h : AbstractLpBootstrapHypothesis D u N T rho p0) :
    0 < T :=
  h.2.1

lemma AbstractLpBootstrapHypothesis.p0_gt_threshold
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {N T rho p0 : ℝ}
    (h : AbstractLpBootstrapHypothesis D u N T rho p0) :
    max 1 (rho * N / 2) < p0 :=
  h.2.2.1

lemma AbstractLpBootstrapHypothesis.initial_lp_bound
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {N T rho p0 : ℝ}
    (h : AbstractLpBootstrapHypothesis D u N T rho p0) :
    LpPowerBoundedBefore D p0 T u :=
  h.2.2.2

def Corollary_2_1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      (∃ rho > 0, CrossDiffusionBootstrapEstimate D p T rho u v ∧
        ∃ p0 > max 1 (rho * (p.N : ℝ) / 2),
          LpPowerBoundedBefore D p0 T u) →
      ∀ pExp > 1, LpPowerBoundedBefore D pExp T u

























def Proposition_2_1
    (D : BoundedDomainData) (p : CM2Params)
    (S : SemigroupEstimateData D) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      ∀ pExp, 1 ≤ pExp →
        ∀ t, 0 < t → t < T →
          S.lpNorm pExp (v t) ≤
            (p.ν / p.μ) * S.lpNorm pExp (fun x => (u t x) ^ p.γ)









def Proposition_2_2 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      ∀ pExp > 1, ∃ Mstar > 0,
        WeightedGradientEstimate D pExp p.β p.γ Mstar T u v






def Proposition_2_3 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      ∀ pExp, max 1 p.β < pExp →
        ∀ eps > 0, ∃ Ceps > 0,
          WeightedSignalEstimate D pExp p.β p.γ eps Ceps T u v






def Proposition_2_4 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
    ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
      IsPaper2ClassicalSolution D p T u v →
      InitialTrace D u₀ u →
        (p.a = 0 → p.b = 0 → MassConservedBefore D T u₀ u) ∧
          (0 < p.a → 0 < p.b → LogisticMassUpperBoundBefore D p T u₀ u)

/-- The no-flux mass-balance identity for Proposition 2.4.

This is the analytic step obtained by integrating the `u` equation over the
domain and killing the diffusion and chemotaxis-divergence boundary fluxes. -/
def Paper2MassDerivativeIdentity
    (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      ∀ t, 0 < t → t < T →
        HasDerivAt (fun τ => D.integral (u τ))
          (D.integral
            (fun x => u t x * (p.a - p.b * (u t x) ^ p.α))) t

/-- The ODE-comparison step for Proposition 2.4 once the exact mass derivative
identity has been proved.  It packages the initial trace at `t = 0`, the
constant-mass case `a = b = 0`, and the positive-logistic comparison bound. -/
def Paper2MassComparisonPrinciple
    (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
    ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
      IsPaper2ClassicalSolution D p T u v →
      InitialTrace D u₀ u →
      (∀ t, 0 < t → t < T →
        HasDerivAt (fun τ => D.integral (u τ))
          (D.integral
            (fun x => u t x * (p.a - p.b * (u t x) ^ p.α))) t) →
        (p.a = 0 → p.b = 0 → MassConservedBefore D T u₀ u) ∧
          (0 < p.a → 0 < p.b → LogisticMassUpperBoundBefore D p T u₀ u)










def Proposition_2_5 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
    ∀ Tmax > 0, ∀ u v : ℝ → D.Point → ℝ,
      IsPaper2ClassicalSolution D p Tmax u v →
      InitialTrace D u₀ u →
        ∀ pExp,
          max (p.N : ℝ) (max (p.m * (p.N : ℝ)) (p.γ * (p.N : ℝ))) < pExp →
            LpPowerBoundedBefore D pExp Tmax u →
              IsPaper2BoundedBefore D Tmax u










def Lemma_2_7 (D : BoundedDomainData) : Prop :=
  ∀ u : ℝ → D.Point → ℝ, ∀ T pExp C1 C2 C3 C4 eps alpha,
    0 < T → 1 < pExp →
      0 ≤ C1 → 0 ≤ C2 → 0 ≤ C3 → 0 < C4 →
        0 < eps → eps ≤ alpha →
          (∀ t, 0 < t → t < T →
            deriv (fun τ => D.integral (fun x => (u τ x) ^ pExp)) t +
                C3 * D.integral (fun x => (u t x) ^ (pExp + alpha - eps)) ≤
              C1 + C2 * D.integral (fun x => (u t x) ^ pExp) -
                C4 * D.integral (fun x => (u t x) ^ (pExp + alpha))) →
            LpPowerBoundedBefore D pExp T u










def Lemma_3_1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  p.χ₀ ≤ 0 →
    (0 < p.a → 0 < p.b →
      ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
        IsPaper2ClassicalSolution D p T u v →
          ∀ t₀, 0 < t₀ → t₀ < T →
            (p.a / p.b) ^ (1 / p.α) < D.supNorm (u t₀) →
              SupNormNonincreasingOn D u (Set.Ioc (0 : ℝ) t₀)) ∧
    (p.a = 0 → p.b = 0 →
      ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
        IsPaper2ClassicalSolution D p T u v →
          SupNormNonincreasingOn D u (Set.Ioo (0 : ℝ) T))




/-! ### Parabolic max-principle structure

`BoundedDomainData` alone is too weak to imply the parabolic max principle
for the sup norm — `not_forall_Lemma_3_1` exhibits a counterexample.  The
`ParabolicMaxPrincipleData D p` structure below bundles three primitive
analytic ingredients:

1. temporal continuity of `D.supNorm ∘ u` (a regularity hypothesis on the
   abstract `D.supNorm` field, more primitive than antitonicity);
2. pointwise nonpositive derivative of `D.supNorm ∘ u` at times where the
   sup exceeds the carrying capacity threshold (the non-minimal branch);
3. pointwise nonpositive derivative throughout time (the minimal branch).

`Lemma_3_1_of_parabolicMaxPrinciple` derives the global antitonicity
conclusion from these pointwise facts via Mathlib's mean-value theorem,
plus a continuity-based argument that the sup stays above threshold on the
whole prior interval. -/


/-- Helper: under continuous `M` on `(0, T)` and the pointwise-nonpositive-derivative
hypothesis above a threshold, the threshold persists backwards through `(0, t₀]`
whenever it is exceeded at `t₀`.  Proved by a `sSup` closed-set argument plus
Mathlib's `antitoneOn_of_deriv_nonpos`. -/
lemma threshold_persists_below_of_hasDerivAt_nonpos
    {M : ℝ → ℝ} {t₀ threshold T : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_T : t₀ < T)
    (hM_cont : ContinuousOn M (Set.Ioo 0 T))
    (hM_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, threshold < M t →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt M d t)
    (hM_t₀ : threshold < M t₀) :
    ∀ t ∈ Set.Ioc (0 : ℝ) t₀, threshold < M t := by
  have _ := ht₀_pos
  intro t ht
  obtain ⟨ht_pos, ht_le⟩ := ht
  by_contra h_le
  push Not at h_le
  -- h_le : M t ≤ threshold; M t₀ > threshold ⇒ t ≠ t₀
  have ht_lt_t₀ : t < t₀ := by
    rcases lt_or_eq_of_le ht_le with h | h
    · exact h
    · exfalso
      rw [h] at h_le
      linarith
  -- Closed bounded nonempty set S of times in [t, t₀] where M ≤ threshold
  set S : Set ℝ := Set.Icc t t₀ ∩ M ⁻¹' Set.Iic threshold with hS_def
  have ht_in_S : t ∈ S := ⟨⟨le_refl t, ht_le⟩, h_le⟩
  have hS_bdd : BddAbove S := ⟨t₀, fun s hs => hs.1.2⟩
  have hS_ne : S.Nonempty := ⟨t, ht_in_S⟩
  -- M continuous on Icc t t₀ via restriction
  have hIcc_sub_Ioo : Set.Icc t t₀ ⊆ Set.Ioo (0 : ℝ) T := fun s ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le ht_pos h1, lt_of_le_of_lt h2 ht₀_T⟩
  have hM_cont_Icc : ContinuousOn M (Set.Icc t t₀) := hM_cont.mono hIcc_sub_Ioo
  -- S is closed
  have hS_closed : IsClosed S :=
    hM_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  -- Sup of S is in S (closed bounded nonempty in ℝ)
  set s_star := sSup S with hs_star_def
  have hs_star_mem : s_star ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  obtain ⟨⟨hs_star_t_le, hs_star_le_t₀⟩, hs_star_M_raw⟩ := hs_star_mem
  have hs_star_M : M s_star ≤ threshold := hs_star_M_raw
  -- s_star < t₀ since M s_star ≤ threshold < M t₀
  have hs_star_lt_t₀ : s_star < t₀ := by
    rcases lt_or_eq_of_le hs_star_le_t₀ with h | h
    · exact h
    · exfalso
      rw [h] at hs_star_M
      linarith
  -- For s ∈ Ioc s_star t₀, M s > threshold (else s ∈ S, contradicting sup)
  have hM_gt_on_Ioc :
      ∀ s ∈ Set.Ioc s_star t₀, threshold < M s := by
    intro s ⟨hs_gt, hs_le⟩
    by_contra hM_le
    push Not at hM_le
    have hs_in_S : s ∈ S := ⟨⟨le_trans hs_star_t_le hs_gt.le, hs_le⟩, hM_le⟩
    have := le_csSup hS_bdd hs_in_S
    linarith
  -- Apply antitoneOn_of_deriv_nonpos on Icc s_star t₀
  have hConvex : Convex ℝ (Set.Icc s_star t₀) := convex_Icc _ _
  have hIcc_sub_Ioo' : Set.Icc s_star t₀ ⊆ Set.Ioo (0 : ℝ) T := fun s ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le ht_pos (le_trans hs_star_t_le h1),
      lt_of_le_of_lt h2 ht₀_T⟩
  have hM_cont_Icc' : ContinuousOn M (Set.Icc s_star t₀) :=
    hM_cont.mono hIcc_sub_Ioo'
  -- For each t' ∈ interior Icc s_star t₀ = Ioo s_star t₀: M > threshold, hence
  -- DifferentiableAt M t' with deriv ≤ 0.
  have hM_deriv_Ioo :
      ∀ t' ∈ Set.Ioo s_star t₀,
        DifferentiableAt ℝ M t' ∧ deriv M t' ≤ 0 := by
    intro t' ht'
    have ht'_in_Ioc : t' ∈ Set.Ioc s_star t₀ := ⟨ht'.1, ht'.2.le⟩
    have ht'_gt : threshold < M t' := hM_gt_on_Ioc t' ht'_in_Ioc
    have ht'_in_Ioo : t' ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_of_lt_of_le ht_pos (le_trans hs_star_t_le ht'.1.le),
        lt_of_lt_of_le ht'.2 ht₀_T.le⟩
    obtain ⟨d, hd_nonpos, hd⟩ := hM_deriv t' ht'_in_Ioo ht'_gt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact hd_nonpos
  have hDiff_Ioo : DifferentiableOn ℝ M (Set.Ioo s_star t₀) := fun t' ht' =>
    (hM_deriv_Ioo t' ht').1.differentiableWithinAt
  have hDeriv_nonpos : ∀ t' ∈ interior (Set.Icc s_star t₀), deriv M t' ≤ 0 := by
    intro t' ht'
    rw [interior_Icc] at ht'
    exact (hM_deriv_Ioo t' ht').2
  have hAntitone : AntitoneOn M (Set.Icc s_star t₀) := by
    apply antitoneOn_of_deriv_nonpos hConvex hM_cont_Icc'
    · rw [interior_Icc]
      exact hDiff_Ioo
    · exact hDeriv_nonpos
  -- Apply antitone at s_star and t₀
  have : M t₀ ≤ M s_star := hAntitone
    (Set.left_mem_Icc.mpr hs_star_le_t₀)
    (Set.right_mem_Icc.mpr hs_star_le_t₀)
    hs_star_le_t₀
  linarith


-- Paper2 Lemma 3.1: moved to IntervalLemma31Closure.lean (import cycle).
-- Use `Chemotaxis.Paper2.Lemma31Closure.Lemma_3_1_intervalDomain`.














def Lemma_4_1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
  ∀ T > 0, ∀ u v : ℝ → D.Point → ℝ,
    IsPaper2ClassicalSolution D p T u v →
      InitialTrace D u₀ u →
        ∀ eps > 0, ∀ pExp > 1, ∃ Ceps > 0,
          LpMassGradientInterpolationEstimate D pExp eps Ceps T u










structure Paper2Constants (p : CM2Params) where
  K : ℝ
  K_nonneg : 0 ≤ K

















def StrongLogisticCondition (p : CM2Params) (C : Paper2Constants p) : Prop :=
  (p.β ≥ 0 ∧ p.α > p.m + p.γ - 1) ∨
    (p.β ≥ 1 / 2 ∧ p.α > 2 * p.m + p.γ - 2) ∨
    (p.β ≥ 0 ∧ p.α = p.m + p.γ - 1 ∧
      (positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          ((positivePart ((p.N : ℝ) * p.α - 2) + 2 * p.m) * p.b) /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              (p.ν + Psi_beta p.β * C.K)))) ∨
    (p.β ≥ 1 / 2 ∧ p.α = 2 * p.m + p.γ - 2 ∧
      (positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          Real.sqrt
            (8 * p.b /
              (positivePart ((p.N : ℝ) * p.α - 2) *
                Theta_beta (2 * p.β - 1) * C.K))))

















/-- Paper2 Theorem 1.1: boundedness/global existence for negative sensitivity. -/
def Theorem_1_1 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  p.χ₀ ≤ 0 →
    (0 < p.a → 0 < p.b →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        ∃ Tmax > 0, ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2ClassicalSolution D p Tmax u v ∧
          InitialTrace D u₀ u ∧
          (∀ t, 0 < t → t < Tmax →
            D.supNorm (u t) ≤ max (D.supNorm u₀) ((p.a / p.b) ^ (1 / p.α))) ∧
          (1 ≤ p.m → IsPaper2GlobalClassicalSolution D p u v)) ∧
    (p.a = 0 → p.b = 0 →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        ∃ Tmax > 0, ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2ClassicalSolution D p Tmax u v ∧
          InitialTrace D u₀ u ∧
          (∀ t, 0 < t → t < Tmax → D.supNorm (u t) ≤ D.supNorm u₀) ∧
          (1 ≤ p.m → IsPaper2GlobalClassicalSolution D p u v))



/-- Paper2 Theorem 1.2: boundedness/global existence for weak nonlinear cross diffusion. -/
def Theorem_1_2 (D : BoundedDomainData) (p : CM2Params) : Prop :=
  0 ≤ p.a → 0 ≤ p.b → 1 ≤ p.β →
    ((0 < p.m → p.m < 1 →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        ∃ Tmax > 0, ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2ClassicalSolution D p Tmax u v ∧
            InitialTrace D u₀ u ∧
            IsPaper2BoundedBefore D Tmax u) ∧
    (p.m = 1 → p.χ₀ < chiBeta p →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2GlobalClassicalSolution D p u v ∧
            InitialTrace D u₀ u ∧
            IsPaper2Bounded D u))




/-- Paper2 Theorem 1.3: boundedness/global existence under a strong logistic source. -/
def Theorem_1_3 (D : BoundedDomainData) (p : CM2Params) (C : Paper2Constants p) : Prop :=
  0 < p.a → 0 < p.b → 0 < p.m → StrongLogisticCondition p C →
    (∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
      ∃ Tmax > 0, ∃ u v : ℝ → D.Point → ℝ,
        IsPaper2ClassicalSolution D p Tmax u v ∧
          InitialTrace D u₀ u ∧
          IsPaper2BoundedBefore D Tmax u) ∧
    (1 ≤ p.m →
      ∀ u₀ : D.Point → ℝ, PaperPositiveInitialDatum D u₀ →
        ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2GlobalClassicalSolution D p u v ∧
            InitialTrace D u₀ u ∧
            IsPaper2Bounded D u)










/-- Proposition 2.4 from the two named missing analytic facts: the no-flux
mass derivative identity and the resulting ODE comparison principle. -/
theorem Proposition_2_4.of_mass_derivative_identity_and_comparison
    {D : BoundedDomainData} {p : CM2Params}
    (hmassDeriv : Paper2MassDerivativeIdentity D p)
    (hcompare : Paper2MassComparisonPrinciple D p) :
    Proposition_2_4 D p := by
  intro u₀ hu₀ T hT u v hsol htrace
  exact hcompare u₀ hu₀ T hT u v hsol htrace
    (hmassDeriv T hT u v hsol)

































/-! ### Concrete unit-point bounded domain

Single-point spatial domain `Unit`.  Every classical solution `u` is
characterised by `t ↦ u t ()`, which solves the logistic ODE
`û' = û (a - b û^α)` plus pointwise positivity, with the elliptic equation
forcing `v t () = (ν/μ) (u t ())^γ`.  The parabolic max principle reduces to
standard ODE analysis; we instantiate `ParabolicMaxPrincipleData` directly. -/






























end

end Chemotaxis.Paper2
