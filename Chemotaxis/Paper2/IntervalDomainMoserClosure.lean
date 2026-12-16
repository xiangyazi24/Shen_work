import Chemotaxis.Paper2.IntervalLemma31Closure
/-
  Chemotaxis/Paper2/IntervalDomainMoserClosure.lean

  Closing the exponent-lattice part of the Moser iteration.

  Intended role in Paper 2 Lemma 2.6:
    The single-step bootstrap gives bounds at exponents p₀+nρ.  Since ρ>0,
    this arithmetic progression eventually dominates every target p>1.
    On a finite-measure domain, L^q control implies L^p control for p≤q.
    Combining these two facts closes the "all p>1" exponent step.

  This file proves the order/Archimedean part.  The finite-measure Lp
  monotonicity is kept as an explicit hypothesis because the abstract
  `BoundedDomainData` interface does not include measure-theoretic fields
  strong enough to derive it internally.

  Coverage audit for `Theorem_1_1 intervalDomain`:

    Parameter row                 Status
    `χ₀ > 0`                      Vacuous by the outer implication
                                   `χ₀ <= 0 -> ...`; no existence or
                                   boundedness input is needed.
    `χ₀ <= 0`, `0 < a`, `0 < b`   Active nonminimal branch.  The only
                                   remaining input is
                                   `IntervalDomainExistence p`; finite-time
                                   boundedness is discharged by
                                   `intervalDomain_boundedBefore_nonminimal_`
                                   `of_negative_sensitivity`.
    `χ₀ <= 0`, `a = 0`, `b = 0`   Active minimal branch.  The only remaining
                                   input is `IntervalDomainExistence p`;
                                   finite-time boundedness is discharged by
                                   `intervalDomain_boundedBefore_minimal_`
                                   `of_negative_sensitivity`.
    mixed or other `a/b` cases     No active branch in the statement unless
                                   one of the exact displayed hypotheses is
                                   supplied.  The branch implications are then
                                   vacuous; they do not need Moser endpoint,
                                   GN/Agmon, or energy-frontier hypotheses.

  The total `globalExtension` field assembled below has a fallback using its
  input `hbounded`, but `Theorem_1_1_intervalDomain_conditional` reaches that
  field only inside the two active theorem branches.  In those calls the
  nonminimal/minimal boundedness lemmas above replace `hbounded`, so the final
  exported theorem `Theorem_1_1_intervalDomain_reduces_to_existence` has no
  hidden branch hypothesis beyond `IntervalDomainExistence p`.

  Theorem 1.1 follows from the corrected global existence hypothesis
  via `Theorem_1_1_intervalDomain_of_corrected_existence`. Its premise
  `IntervalDomainGlobalSolutionExists p` concerns the given parameters.
-/
import Chemotaxis.Paper2.IntervalDomainBootstrap
import Chemotaxis.PDE.Interval.IntervalDomainExistence

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open MeasureTheory Set intervalIntegral
open scoped Interval

noncomputable section

namespace Chemotaxis.Paper2.IntervalDomainMoserClosure









/-! ### Solution-structured quantitative endpoint

The pure envelope endpoint above is intentionally left as a frontier and is
audited below: it is false without solution regularity.  The valid terminal
handoff for Theorem 1.1 is instead a quantitative Moser endpoint produced from
the solution's energy step together with interval GN/Agmon estimates.  At this
level we record the exact interval-domain terminal hook: once that structured
iteration gives a pointwise power control at some positive exponent, the
paper's finite-horizon `L∞` bound follows with no abstract envelope principle.
-/



/-- The concrete interval-domain terminal estimate: pointwise control of
`|u|^p` at one positive exponent controls the interval-domain sup norm. -/
theorem intervalDomain_supNorm_le_of_pointwise_power_control
    {v : intervalDomain.Point → ℝ} {pExp R : ℝ}
    (hp : 0 < pExp) (hR : 0 ≤ R)
    (hpoint : ∀ x : intervalDomain.Point, |v x| ^ pExp ≤ R ^ pExp) :
    intervalDomain.supNorm v ≤ R := by
  change intervalDomainSupNorm v ≤ R
  unfold intervalDomainSupNorm
  apply Real.sSup_le
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact (Real.rpow_le_rpow_iff (abs_nonneg (v x)) hR hp).mp (hpoint x)
  · exact hR





/-! ### Relative-energy Moser chain

The relative GN/Young estimate used by the PDE has the form
`Z <= eps * G + Ceps * Y`.  The existing single-step Moser interface expects
`Z <= eps * G + C`.  The conversion is valid only inside the solution
iteration, where the current `Y = ∫u^p` bound is already known.  The lemmas in
this section make that dependency explicit and keep the final endpoint
solution-structured.
-/










/-- From Lemma 3.1 monotonicity on `(0,t]` and initial sup-norm approach,
derive `supNorm(u t) <= supNorm u₀`. -/
private theorem supNorm_le_initial_of_Ioc_monotone_and_approach
    {u : ℝ → intervalDomain.Point → ℝ} {u₀ : intervalDomain.Point → ℝ}
    {t : ℝ} (ht_pos : 0 < t)
    (hmono : SupNormNonincreasingOn intervalDomain u (Set.Ioc (0 : ℝ) t))
    (happroach : ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ →
      intervalDomain.supNorm (u s) ≤ intervalDomain.supNorm u₀ + ε) :
    intervalDomain.supNorm (u t) ≤ intervalDomain.supNorm u₀ := by
  by_contra h_gt
  push Not at h_gt
  set gap := intervalDomain.supNorm (u t) - intervalDomain.supNorm u₀ with hgap_def
  have hgap_pos : 0 < gap := by linarith
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := happroach (gap / 2) (by linarith)
  set s := min (δ / 2) (t / 2) with hs_def
  have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
  have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs_le_t : s ≤ t := le_of_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hs_in_Ioc : s ∈ Set.Ioc (0 : ℝ) t := ⟨hs_pos, hs_le_t⟩
  have ht_in_Ioc : t ∈ Set.Ioc (0 : ℝ) t := ⟨ht_pos, le_rfl⟩
  have h_mono := hmono s hs_in_Ioc t ht_in_Ioc hs_le_t
  have h_approach := hδ_bound s hs_pos hs_lt_δ
  linarith

/-- From Lemma 3.1 monotonicity on `(0,T)` and initial sup-norm approach,
derive `supNorm(u t) <= supNorm u₀`. -/
private theorem supNorm_le_initial_of_Ioo_monotone_and_approach
    {u : ℝ → intervalDomain.Point → ℝ} {u₀ : intervalDomain.Point → ℝ}
    {T : ℝ} (_hT : 0 < T)
    (hmono : SupNormNonincreasingOn intervalDomain u (Set.Ioo (0 : ℝ) T))
    (happroach : ∀ ε > 0, ∃ δ > 0, δ ≤ T ∧ ∀ s, 0 < s → s < δ →
      intervalDomain.supNorm (u s) ≤ intervalDomain.supNorm u₀ + ε)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < T) :
    intervalDomain.supNorm (u t) ≤ intervalDomain.supNorm u₀ := by
  by_contra h_gt
  push Not at h_gt
  set gap := intervalDomain.supNorm (u t) - intervalDomain.supNorm u₀ with hgap_def
  have hgap_pos : 0 < gap := by linarith
  obtain ⟨δ, hδ_pos, _hδ_le_T, hδ_bound⟩ :=
    happroach (gap / 2) (by linarith)
  set s := min (δ / 2) (t / 2) with hs_def
  have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
  have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs_lt_t : s < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hs_lt_T : s < T := lt_trans hs_lt_t ht_lt
  have hs_in_Ioo : s ∈ Set.Ioo (0 : ℝ) T := ⟨hs_pos, hs_lt_T⟩
  have ht_in_Ioo : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht_pos, ht_lt⟩
  have h_mono := hmono s hs_in_Ioo t ht_in_Ioo hs_lt_t.le
  have h_approach := hδ_bound s hs_pos hs_lt_δ
  linarith

/-- Nonminimal branch sup-norm estimate using only Lemma 3.1 and the concrete
initial sup-norm approach field. -/
private theorem nonminimal_supNorm_bound_of_negative_sensitivity_and_approach
    (p : CM2Params)
    (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {u₀ : intervalDomain.Point → ℝ} {T : ℝ} (hT : 0 < T)
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (happroach : ∀ ε > 0, ∃ δ > 0, δ ≤ T ∧ ∀ s, 0 < s → s < δ →
      intervalDomain.supNorm (u s) ≤ intervalDomain.supNorm u₀ + ε) :
    ∀ t, 0 < t → t < T →
      intervalDomain.supNorm (u t) ≤
        max (intervalDomain.supNorm u₀) ((p.a / p.b) ^ (1 / p.α)) := by
  intro t ht_pos ht_lt
  by_cases h_below :
      intervalDomain.supNorm (u t) ≤ (p.a / p.b) ^ (1 / p.α)
  · exact le_trans h_below (le_max_right _ _)
  · push Not at h_below
    have hL31 := Lemma31Closure.Lemma_3_1_intervalDomain p
    have hmono :=
      (hL31 hχ).1 ha hb T hT u v hsol t ht_pos ht_lt h_below
    have h_le_init :=
      supNorm_le_initial_of_Ioc_monotone_and_approach ht_pos hmono
        (fun ε hε => by
          obtain ⟨δ, hδ_pos, _hδ_le, hδ_bound⟩ := happroach ε hε
          exact ⟨δ, hδ_pos, hδ_bound⟩)
    exact le_trans h_le_init (le_max_left _ _)

/-- Minimal branch sup-norm estimate using only Lemma 3.1 and the concrete
initial sup-norm approach field. -/
private theorem minimal_supNorm_bound_of_negative_sensitivity_and_approach
    (p : CM2Params)
    (hχ : p.χ₀ ≤ 0) (ha : p.a = 0) (hb : p.b = 0)
    {u₀ : intervalDomain.Point → ℝ} {T : ℝ} (hT : 0 < T)
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (happroach : ∀ ε > 0, ∃ δ > 0, δ ≤ T ∧ ∀ s, 0 < s → s < δ →
      intervalDomain.supNorm (u s) ≤ intervalDomain.supNorm u₀ + ε) :
    ∀ t, 0 < t → t < T →
      intervalDomain.supNorm (u t) ≤ intervalDomain.supNorm u₀ := by
  intro t ht_pos ht_lt
  have hL31 := Lemma31Closure.Lemma_3_1_intervalDomain p
  have hmono := (hL31 hχ).2 ha hb T hT u v hsol
  exact supNorm_le_initial_of_Ioo_monotone_and_approach
    hT hmono happroach ht_pos ht_lt





/-- Corrected-existence bridge for Paper 2 Theorem 1.1 on `intervalDomain`.

This avoids the legacy same-tail `globalExtension` field.  If `1 <= m`, the
solution used in the theorem conclusion is chosen from the corrected global
existence field itself; otherwise a local branch is enough because the global
conclusion is a vacuous implication.  In both cases the branch sup-norm bound
is proved from Lemma 3.1 plus initial sup-norm approach. -/
theorem Theorem_1_1_intervalDomain_of_corrected_existence
    (p : CM2Params)
    (hexist :
      Chemotaxis.IntervalDomainExistence.IntervalDomainGlobalSolutionExists p) :
    Theorem_1_1 intervalDomain p := by
  intro hχ
  constructor
  · intro ha hb u₀ hu₀paper
    -- `Theorem_1_1` now quantifies over the paper-faithful datum (uniform floor);
    -- the existence package only needs interior positivity, so project down.
    have hu₀ : PositiveInitialDatum intervalDomain u₀ := hu₀paper.toPositive
    by_cases hm : 1 ≤ p.m
    · rcases hexist.globalSolutionExists u₀ hu₀ hm with
        ⟨u, v, hglobal, htrace⟩
      have hT : (0 : ℝ) < 1 := by norm_num
      have hsol : IsPaper2ClassicalSolution intervalDomain p 1 u v :=
        hglobal.classical hT
      have happroach :=
        hexist.initialSupNormApproach u₀ hu₀ 1 hT u v hsol htrace
      refine ⟨1, hT, u, v, hsol, htrace, ?_, ?_⟩
      · exact
          nonminimal_supNorm_bound_of_negative_sensitivity_and_approach
            p hχ ha hb hT hsol happroach
      · intro _hm
        exact hglobal
    · obtain ⟨Tmax, hTmax, u, v, hsol, htrace⟩ :=
        hexist.localExistence u₀ hu₀
      have happroach :=
        hexist.initialSupNormApproach u₀ hu₀ Tmax hTmax u v hsol htrace
      refine ⟨Tmax, hTmax, u, v, hsol, htrace, ?_, ?_⟩
      · exact
          nonminimal_supNorm_bound_of_negative_sensitivity_and_approach
            p hχ ha hb hTmax hsol happroach
      · intro hm'
        exact False.elim (hm hm')
  · intro ha hb u₀ hu₀paper
    have hu₀ : PositiveInitialDatum intervalDomain u₀ := hu₀paper.toPositive
    by_cases hm : 1 ≤ p.m
    · rcases hexist.globalSolutionExists u₀ hu₀ hm with
        ⟨u, v, hglobal, htrace⟩
      have hT : (0 : ℝ) < 1 := by norm_num
      have hsol : IsPaper2ClassicalSolution intervalDomain p 1 u v :=
        hglobal.classical hT
      have happroach :=
        hexist.initialSupNormApproach u₀ hu₀ 1 hT u v hsol htrace
      refine ⟨1, hT, u, v, hsol, htrace, ?_, ?_⟩
      · exact minimal_supNorm_bound_of_negative_sensitivity_and_approach
          p hχ ha hb hT hsol happroach
      · intro _hm
        exact hglobal
    · obtain ⟨Tmax, hTmax, u, v, hsol, htrace⟩ :=
        hexist.localExistence u₀ hu₀
      have happroach :=
        hexist.initialSupNormApproach u₀ hu₀ Tmax hTmax u v hsol htrace
      refine ⟨Tmax, hTmax, u, v, hsol, htrace, ?_, ?_⟩
      · exact minimal_supNorm_bound_of_negative_sensitivity_and_approach
          p hχ ha hb hTmax hsol happroach
      · intro hm'
        exact False.elim (hm hm')








/-! ### Concrete interval-domain endpoint audit

The abstract frontier above cannot be discharged from an Lp envelope alone,
even for `intervalDomain`.  The real one-dimensional GN/Agmon theorems require
space regularity and gradient/integrability hypotheses.  Those hypotheses are
not present in `GagliardoNirenbergAgmonLpToLinftyFrontier`, whose input only
records upper bounds for the interval integrals of powers.

The endpoint spike below is invisible to the interval integral, but visible to
the pointwise `supNorm`.  It is the concrete obstruction to treating the
frontier as an holds interval-domain theorem. -/







end Chemotaxis.Paper2.IntervalDomainMoserClosure

end
