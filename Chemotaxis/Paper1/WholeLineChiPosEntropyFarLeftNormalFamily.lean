import Chemotaxis.Paper1.WholeLineChiPosEntropyFarLeftCriterion
import Chemotaxis.Paper1.WholeLineWeightedRegularityChiNegPlateauPersistenceNatural

open Chemotaxis.Paper1

/-!
# Normal-family bridge for far-left entropy compactness

This file separates the genuinely parabolic input in
`ChiOneFarLeftEntropyCompactness` from its entropy/Liouville consumer.  A
space-time locally uniform normal-family limit carrying the entire weighted
entropy certificate is enough, and the persistent plateau together with the
canonical ceiling gives the uniform zeroth-order bounds on every translated
compact box.

The criterion observes its `orbit` through `coMovingPath`; consequently its
canonical argument is the laboratory-coordinate orbit
`wholeLineCauchyGlobalU p u₀`, not that orbit after a prior co-moving change
of variables.  The first lemma records the resulting double-speed identity.
-/

open Filter Real Set Topology

noncomputable section

namespace Chemotaxis.Paper1


/-- A time-space translate of the orbit already observed in the frame moving
at speed `c`. -/
def chiOneFarLeftTranslate
    (c : ℝ) (orbit : ℝ → ℝ → ℝ)
    (timeShift spaceShift : ℕ → ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  coMovingPath c orbit (timeShift n + t) (spaceShift n + x)

/-- Local uniform convergence on every compact space-time box. -/
def SpaceTimeLocallyUniformConverges
    (seq : ℕ → ℝ → ℝ → ℝ) (limit : ℝ → ℝ → ℝ) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop,
    ∀ t ∈ Set.Icc (-R) R, ∀ x ∈ Set.Icc (-R) R,
      |seq n t x - limit t x| < ε

namespace SpaceTimeLocallyUniformConverges

theorem tendsto_at
    {seq : ℕ → ℝ → ℝ → ℝ} {limit : ℝ → ℝ → ℝ}
    (h : SpaceTimeLocallyUniformConverges seq limit) (t x : ℝ) :
    Tendsto (fun n : ℕ => seq n t x) atTop (𝓝 (limit t x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max |t| |x| + 1
  have hR : 0 < R := by
    dsimp only [R]
    have hmax : 0 ≤ max |t| |x| :=
      le_trans (abs_nonneg t) (le_max_left _ _)
    linarith
  have htR : t ∈ Set.Icc (-R) R := by
    apply abs_le.mp
    dsimp only [R]
    exact le_trans (le_max_left |t| |x|) (le_add_of_nonneg_right zero_le_one)
  have hxR : x ∈ Set.Icc (-R) R := by
    apply abs_le.mp
    dsimp only [R]
    exact le_trans (le_max_right |t| |x|) (le_add_of_nonneg_right zero_le_one)
  rcases eventually_atTop.1 (h R hR ε hε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  simpa only [Real.dist_eq] using hN n hn t htR x hxR


end SpaceTimeLocallyUniformConverges



/-- Eventual zeroth-order bounds in one co-moving left half-line. -/
def EventualCoMovingLeftBand
    (c ell M : ℝ) (orbit : ℝ → ℝ → ℝ) : Prop :=
  ∃ start cut : ℝ, ∀ t, start ≤ t → ∀ z, z ≤ cut →
    ell ≤ coMovingPath c orbit t z ∧ coMovingPath c orbit t z ≤ M

/-- A far-left band becomes a uniform band on each fixed compact box of any
translation sequence going to late times and to the far left. -/
theorem EventualCoMovingLeftBand.eventually_translated_box_bounds
    {c ell M : ℝ} {orbit : ℝ → ℝ → ℝ}
    (H : EventualCoMovingLeftBand c ell M orbit)
    {timeShift spaceShift : ℕ → ℝ}
    (htime : ∀ n : ℕ, (n : ℝ) ≤ timeShift n)
    (hspace : ∀ n : ℕ, spaceShift n ≤ -(n : ℝ)) :
    ∀ R > 0, ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc (-R) R, ∀ x ∈ Set.Icc (-R) R,
        ell ≤ chiOneFarLeftTranslate c orbit timeShift spaceShift n t x ∧
          chiOneFarLeftTranslate c orbit timeShift spaceShift n t x ≤ M := by
  obtain ⟨start, cut, H⟩ := H
  intro R _hR
  obtain ⟨Ntime, hNtime⟩ := exists_nat_ge (start + R)
  obtain ⟨Nspace, hNspace⟩ := exists_nat_ge (R - cut)
  filter_upwards [eventually_ge_atTop (max Ntime Nspace)] with n hn
  intro t ht x hx
  have hnTime : Ntime ≤ n := le_trans (le_max_left _ _) hn
  have hnSpace : Nspace ≤ n := le_trans (le_max_right _ _) hn
  have hnTimeReal : (Ntime : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnTime
  have hnSpaceReal : (Nspace : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnSpace
  have hlate : start ≤ timeShift n + t := by
    have hN : start + R ≤ (n : ℝ) := le_trans hNtime hnTimeReal
    have hn := htime n
    linarith [ht.1]
  have hleft : spaceShift n + x ≤ cut := by
    have hN : R - cut ≤ (n : ℝ) := le_trans hNspace hnSpaceReal
    have hn := hspace n
    linarith [hx.2]
  exact H (timeShift n + t) hlate (spaceShift n + x) hleft

/-- The already-proved persistent plateau floor and global stable ceiling give
the full zeroth-order band needed by parabolic compactness. -/
theorem exists_eventualCoMovingLeftBand_of_persistent_plateau
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {N : ℕ} {c kappa kappaTilde D : ℝ}
    (hkappa : 0 < kappa) (hgap : kappa < kappaTilde) (hD : 1 ≤ D)
    (hpersist : ∀ n : ℕ, N ≤ n →
      ∀ r ∈ Set.Icc (0 : ℝ) (wholeLineCauchyGlobalStep p u₀), ∀ x,
        lowerBarrierPlateau kappa kappaTilde D x ≤
          wholeLineCauchyGlobalU p u₀
            (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
            (x + c * (((n : ℝ) + 1) *
              wholeLineCauchyGlobalStep p u₀ + r))) :
    ∃ ell M : ℝ, 0 < ell ∧
      EventualCoMovingLeftBand c ell M (wholeLineCauchyGlobalU p u₀) := by
  obtain ⟨T, R, d, hd, hlower⟩ :=
    wholeLineCauchyGlobal_eventual_coMoving_left_floor_of_persistent_plateau
      p u₀ hkappa hgap hD hpersist
  refine ⟨d, wholeLineCauchyStableCeiling p u₀, hd, max T 0, R, ?_⟩
  intro t ht z hz
  have hT : T ≤ t := le_trans (le_max_left T 0) ht
  have ht0 : 0 ≤ t := le_trans (le_max_right T 0) ht
  constructor
  · simpa only [coMovingPath] using hlower t hT z hz
  · simpa only [coMovingPath] using
      wholeLineCauchyGlobal_le_stableCeiling p hregime u₀ hu₀ ht0 (z + c * t)



section AxiomAudit


end AxiomAudit

end Chemotaxis.Paper1
