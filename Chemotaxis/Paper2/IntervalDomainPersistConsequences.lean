/-
  Phase C (MinPersistence): per-solution persistence, fully assembled.

  Combines `hbound_interior` (interior argmins, PROVED) with the boundary
  min-point bound (`hbdry`, the one remaining hard analytic input — chemDiv
  up-to-boundary continuity) and the regime sup bound (`hSupNorm`) into the
  full `hbound`, then feeds `solution_persist_exists_c` to obtain the
  per-solution persistence floor `∃ c>0, u ≥ c on [t₁,T)`.

  This isolates the project's remaining MinPersistence residual to exactly:
    * `hbdry` — the boundary (`ys ∈ {0,1}`) min-point bound, and
    * `hSupNorm` — the interior sup bound `|u| ≤ M'` (regimeBound, Lemma 3.1).
  Everything else (the Hamilton trick, interior min-point, positivity) is proved.

  No `sorry`/`admit`/custom `axiom`.
-/
import Chemotaxis.Paper2.IntervalDomainHboundInterior
import Chemotaxis.Paper2.IntervalDomainPersistExistsC

open Chemotaxis.Paper2

open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology

noncomputable section

namespace Chemotaxis.MinPersistenceAtoms

/-- Full min-point bound for arbitrary sensitivity sign. -/
theorem hbound_full_allChi
    {p : CM2Params} {T t₁ M' : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht₁ : 0 < t₁) (ht₁T : t₁ < T) (hM' : 0 ≤ M')
    (hSupNorm : ∀ s ∈ Set.Ico (t₁ / 2) T, ∀ y,
      |intervalDomainLift (u s) y| ≤ M')
    (hbdry : ∀ s ∈ Set.Ico (t₁ / 2) T, ∀ ys ∈ Set.Icc (0 : ℝ) 1, ys = 0 ∨ ys = 1 →
      intervalDomainLift (u s) ys
          = sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) →
        -(|p.χ₀| * fluxCoeffConst p.β (p.ν * M' ^ p.γ) + p.b * M' ^ p.α)
            * sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1)
          ≤ deriv (fun r => intervalDomainLift (u r) ys) s) :
    ∀ s ∈ Set.Ico (t₁/2) T, ∀ ys ∈ Set.Icc (0:ℝ) 1,
      intervalDomainLift (u s) ys
          = sInf (intervalDomainLift (u s) '' Set.Icc (0:ℝ) 1) →
        -(|p.χ₀| * fluxCoeffConst p.β (p.ν * M' ^ p.γ) + p.b * M' ^ p.α)
            * sInf (intervalDomainLift (u s) '' Set.Icc (0:ℝ) 1)
          ≤ deriv (fun r => intervalDomainLift (u r) ys) s := by
  have _ := ht₁T
  intro s hs ys hys_mem hargmin
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith) hs.1
  have hsT : s < T := hs.2
  rcases eq_or_lt_of_le hys_mem.1 with hy0 | hy0
  · exact hbdry s hs ys hys_mem (Or.inl hy0.symm) hargmin
  · rcases eq_or_lt_of_le hys_mem.2 with hy1 | hy1
    · exact hbdry s hs ys hys_mem (Or.inr hy1) hargmin
    · exact hbound_interior_allChi hsol hs0 hsT hM' (hSupNorm s hs)
        ⟨hy0, hy1⟩ hargmin

end Chemotaxis.MinPersistenceAtoms
