/-
  Paper3 eventual local exponential stability.

  This additive statement layer keeps the original all-time Theorem 2.2 API
  unchanged.  Its nonlinear conclusion starts at an existential positive
  time, which is the faithful formulation available from rough initial data
  after parabolic smoothing.
-/
import Chemotaxis.Paper3.PersistenceAndStabilityCriteria

namespace Chemotaxis.Paper3

open Chemotaxis.Paper2

noncomputable section

/-- Exponential `C¹` convergence after an explicitly supplied starting time. -/
def EventualExponentialC1ConvergenceWith
    (D : BoundedDomainData) (N : StabilityNorms D)
    (u v : ℝ → D.Point → ℝ) (uStar vStar C rate t₀ : ℝ) : Prop :=
  ∀ t, t₀ ≤ t →
    N.c1Distance (u t) (fun _ => uStar) +
      N.c1Distance (v t) (fun _ => vStar) ≤ C * Real.exp (-rate * t)


/-- The two constants are a positive spatially homogeneous steady state of
the parabolic-elliptic Paper3 system. -/
structure Paper3ConstantEquilibrium
    (p : CM2Params) (uStar vStar : ℝ) : Prop where
  u_pos : 0 < uStar
  v_nonneg : 0 ≤ vStar
  reaction_eq_zero :
    uStar * (p.a - p.b * uStar ^ p.α) = 0
  elliptic_relation :
    p.μ * vStar = p.ν * uStar ^ p.γ

/-- The positive logistic equilibrium is a constant PDE equilibrium. -/
theorem paper3ConstantEquilibrium_positive
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b) :
    Paper3ConstantEquilibrium p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  exact
    { u_pos := positiveEquilibrium_fst_pos p ⟨ha, hb⟩
      v_nonneg := (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le
      reaction_eq_zero := positiveEquilibrium_reaction_zero p ⟨ha, hb⟩
      elliptic_relation := positiveEquilibrium_elliptic_relation p ⟨ha, hb⟩ }

/-- The mass-parametrized equilibrium is a constant PDE equilibrium when the
reaction coefficients vanish. -/
theorem paper3ConstantEquilibrium_minimal
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0)
    (uStar : ℝ) (huStar : 0 < uStar) :
    Paper3ConstantEquilibrium p
      (minimalEquilibrium p uStar).1
      (minimalEquilibrium p uStar).2 := by
  exact
    { u_pos := by simpa [minimalEquilibrium] using huStar
      v_nonneg := (minimalEquilibrium_snd_pos p huStar).le
      reaction_eq_zero :=
        minimalEquilibrium_reaction_zero_of_a_b_zero p uStar ha hb
      elliptic_relation := minimalEquilibrium_elliptic_relation p uStar }




/-- Sup-norm local stability with exponential `C¹` decay after a positive
smoothing time. -/
def EventualLocallyExponentiallyStableFromSup
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (uStar vStar : ℝ) : Prop :=
  ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
    ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
      SupCloseToConstant D u₀ uStar δ →
        ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2GlobalClassicalSolution D p u v ∧
          InitialTrace D u₀ u ∧
          EventualExponentialC1ConvergenceWith
            D N u v uStar vStar A rate t₀

/-- Mass-constrained counterpart of eventual sup-norm local stability. -/
def EventualMassConstrainedLocallyExponentiallyStableFromSup
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (uStar vStar : ℝ) : Prop :=
  ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
    ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
      SupCloseToConstant D u₀ uStar δ →
      D.integral u₀ = D.volume * uStar →
        ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2GlobalClassicalSolution D p u v ∧
          InitialTrace D u₀ u ∧
          EventualExponentialC1ConvergenceWith
            D N u v uStar vStar A rate t₀




/-- Additive eventual-exponential variant of Paper3 Theorem 2.2.

The original `Theorem_2_2` remains unchanged.  The only change here is that
the nonlinear `C¹` convergence conjunct begins at an existential positive
time `t₀`.  The linear stable/unstable conclusions are identical. -/
def Theorem_2_2_EventualExponentialStability
    (D : BoundedDomainData) (p : CM2Params) (S : SpectralData)
    (N : StabilityNorms D) (C : Paper3Constants D p) : Prop :=
  (∀ (ha : 0 < p.a) (hb : 0 < p.b),
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    p.χ₀ < C.chiCritical eq.1 →
      LinearlyStable S p eq.1 eq.2 ∧
      ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
        ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
          SupCloseToConstant D u₀ eq.1 δ →
            ∃ u v : ℝ → D.Point → ℝ,
              IsPaper2GlobalClassicalSolution D p u v ∧
              InitialTrace D u₀ u ∧
              EventualExponentialC1ConvergenceWith
                D N u v eq.1 eq.2 A rate t₀) ∧
  (∀ (ha : 0 < p.a) (hb : 0 < p.b),
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    C.chiCritical eq.1 < p.χ₀ →
      LinearlyUnstable S p eq.1 eq.2) ∧
  (p.a = 0 → p.b = 0 →
    ∀ uStar > 0,
      let eq := minimalEquilibrium p uStar
      p.χ₀ < C.chiCritical uStar →
        LinearlyStable S p eq.1 eq.2 ∧
        ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
          ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
            SupCloseToConstant D u₀ eq.1 δ →
            D.integral u₀ = D.volume * uStar →
              ∃ u v : ℝ → D.Point → ℝ,
                IsPaper2GlobalClassicalSolution D p u v ∧
                InitialTrace D u₀ u ∧
                EventualExponentialC1ConvergenceWith
                  D N u v eq.1 eq.2 A rate t₀) ∧
  (p.a = 0 → p.b = 0 →
    ∀ uStar > 0,
      let eq := minimalEquilibrium p uStar
      C.chiCritical uStar < p.χ₀ →
        LinearlyUnstable S p eq.1 eq.2)

/-- Constructor for the four branches of the eventual Theorem 2.2 variant. -/
theorem Theorem_2_2_EventualExponentialStability.of_parts
    {D : BoundedDomainData} {p : CM2Params} {S : SpectralData}
    {N : StabilityNorms D} {C : Paper3Constants D p}
    (hpos_stable : ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      p.χ₀ < C.chiCritical eq.1 →
        LinearlyStable S p eq.1 eq.2 ∧
        ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
          ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
            SupCloseToConstant D u₀ eq.1 δ →
              ∃ u v : ℝ → D.Point → ℝ,
                IsPaper2GlobalClassicalSolution D p u v ∧
                InitialTrace D u₀ u ∧
                EventualExponentialC1ConvergenceWith
                  D N u v eq.1 eq.2 A rate t₀)
    (hpos_unstable : ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      C.chiCritical eq.1 < p.χ₀ →
        LinearlyUnstable S p eq.1 eq.2)
    (hmin_stable : p.a = 0 → p.b = 0 →
      ∀ uStar > 0,
        let eq := minimalEquilibrium p uStar
        p.χ₀ < C.chiCritical uStar →
          LinearlyStable S p eq.1 eq.2 ∧
          ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
            ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
              SupCloseToConstant D u₀ eq.1 δ →
              D.integral u₀ = D.volume * uStar →
                ∃ u v : ℝ → D.Point → ℝ,
                  IsPaper2GlobalClassicalSolution D p u v ∧
                  InitialTrace D u₀ u ∧
                  EventualExponentialC1ConvergenceWith
                    D N u v eq.1 eq.2 A rate t₀)
    (hmin_unstable : p.a = 0 → p.b = 0 →
      ∀ uStar > 0,
        let eq := minimalEquilibrium p uStar
        C.chiCritical uStar < p.χ₀ →
          LinearlyUnstable S p eq.1 eq.2) :
    Theorem_2_2_EventualExponentialStability D p S N C :=
  ⟨hpos_stable, hpos_unstable, hmin_stable, hmin_unstable⟩



end

end Chemotaxis.Paper3
