import Chemotaxis.Paper2.IntervalLemma31Closure
/-
  Paper3 intervalDomain stability-chain composites.

  These theorems do not prove the missing analytic inputs.  They assemble the
  statement-level Paper3 stability theorems on `intervalDomain` from explicit
  frontiers: sectorial local exponential estimates, small-data existence,
  Lyapunov moment decay, moment-to-uniform convergence, and C¹ exponential
  upgrade.
-/
import Chemotaxis.Paper3.IntervalDomainSectorial
import Chemotaxis.Paper3.LyapunovFunction

open Filter Topology
open MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open scoped Interval

namespace Chemotaxis.Paper3

noncomputable section

/-- Concrete Paper3 constants on the unit interval, with the critical threshold
and the strong/minimal thresholds fixed to the paper's explicit formulas.  The
parameters `M0`, `uBar`, and `vLower` keep the eventual-bound frontiers visible
instead of hiding them in an arbitrary constants package. -/
def intervalDomainPaper3Constants
    (p : CM2Params) (M0 uBar vLower : ℝ) :
    Paper3Constants intervalDomain p where
  chiCritical := fun uStar =>
    paperCriticalSensitivity unitIntervalNeumannSpectrum p uStar
      (p.ν / p.μ * uStar ^ p.γ)
  chiStrong1 := fun uStar =>
    chiStrong1Formula p uStar (p.ν / p.μ * uStar ^ p.γ)
  chiStrong2 := fun uStar => chiStrong2Formula p uStar
  chiStrong3 := fun uStar =>
    chiStrong3Formula p M0 uStar (p.ν / p.μ * uStar ^ p.γ)
  chiStrong4 := fun uStar => chiStrong4Formula p M0 uStar
  chiMinimal1 := fun uStar => chiMinimal1Formula p 1 uStar uBar vLower
  chiMinimal2 := fun _uStar => chiMinimal2Formula p uBar vLower
  eventualMinimalUBound := fun _uStar => uBar
  gaussianLowerConst := 1
  gaussianLowerConst_pos := by norm_num


/-! ### Concrete interval stability gauges -/

/-- Concrete `C¹` distance on the unit interval: sup distance plus sup norm of
the spatial derivative of the difference. -/
def intervalDomainC1Distance
    (f g : intervalDomain.Point → ℝ) : ℝ :=
  intervalDomain.supNorm (fun x => f x - g x) +
    intervalDomain.supNorm
      (fun x => intervalDomain.gradNorm (fun y => f y - g y) x)

/-- Concrete `X^σ_p` gauge used by the current interval stability chain.

This is the sup-distance gauge.  It is intentionally stronger than the abstract
neighborhood input expected by `SectorialLocalExponentialRaw`, and therefore
the sup-to-`X^σ_p` bridge is definitional rather than an extra hypothesis. -/
def intervalDomainXpSigmaDistance
    (_sigma _pNorm : ℝ) (f g : intervalDomain.Point → ℝ) : ℝ :=
  intervalDomain.supNorm (fun x => f x - g x)

/-- Concrete Paper3 stability norm package for `intervalDomain`. -/
def intervalDomainStabilityNorms :
    StabilityNorms intervalDomain where
  c1Distance := intervalDomainC1Distance
  xpSigmaDistance := intervalDomainXpSigmaDistance





/-! ### Concrete upper-envelope monotonicity -/

/-- The interval upper envelope can be taken to be the concrete sup norm.
Its monotonicity follows from Paper2 `Lemma_3_1_intervalDomain`, which was
proved from the certified interval parabolic max-principle certificate in
`intervalDomain.classicalRegularity`. -/
theorem intervalDomain_upperEnvelopeMonotonicityRaw_supNorm
    (p : CM2Params) :
    UpperEnvelopeMonotonicityRaw intervalDomain p intervalDomain.supNorm := by
  intro u v huv
  refine ⟨?_, ?_⟩
  · intro hχ ha hb t₀ ht₀ hlarge t₁ t₂ ht₁ h12 h2₀
    have hT : 0 < t₀ + 1 := by linarith
    have ht₀T : t₀ < t₀ + 1 := by linarith
    have hsol :
        IsPaper2ClassicalSolution intervalDomain p (t₀ + 1) u v :=
      huv.1 (t₀ + 1) hT
    have hmono :
        SupNormNonincreasingOn intervalDomain u (Set.Ioc (0 : ℝ) t₀) :=
      (Chemotaxis.Paper2.Lemma31Closure.Lemma_3_1_intervalDomain p hχ).1
        ha hb (t₀ + 1) hT u v hsol t₀ ht₀ ht₀T hlarge
    have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
    exact hmono t₁ ⟨ht₁, le_trans h12 h2₀⟩ t₂ ⟨ht₂, h2₀⟩ h12
  · intro hχ ha hb t₁ t₂ ht₁ h12
    let T : ℝ := t₂ + 1
    have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
    have hT : 0 < T := by
      dsimp [T]
      linarith
    have ht₂T : t₂ < T := by
      dsimp [T]
      linarith
    have ht₁T : t₁ < T := lt_of_le_of_lt h12 ht₂T
    have hsol : IsPaper2ClassicalSolution intervalDomain p T u v :=
      huv.1 T hT
    have hmono :
        SupNormNonincreasingOn intervalDomain u (Set.Ioo (0 : ℝ) T) :=
      (Chemotaxis.Paper2.Lemma31Closure.Lemma_3_1_intervalDomain p hχ).2
        ha hb T hT u v hsol
    exact hmono t₁ ⟨ht₁, ht₁T⟩ t₂ ⟨ht₂, ht₂T⟩ h12

/-- Paper3 `Lemma_3_4` for any compactness package whose upper-envelope field is
the concrete interval sup norm.  No assumptions on the other `CompactnessData`
fields are used. -/
theorem intervalDomain_Lemma_3_4_of_upperEnvelope_eq_supNorm
    (p : CM2Params) (K : CompactnessData intervalDomain)
    (hupper : ∀ f : intervalDomain.Point → ℝ,
      K.upperEnvelope f = intervalDomain.supNorm f) :
    Lemma_3_4 intervalDomain p K := by
  intro u v huv
  have hraw := intervalDomain_upperEnvelopeMonotonicityRaw_supNorm p u v huv
  refine ⟨?_, ?_⟩
  · intro hχ ha hb t₀ ht₀ hlarge t₁ t₂ ht₁ h12 h2₀
    have hlarge' :
        (p.a / p.b) ^ (1 / p.α) < intervalDomain.supNorm (u t₀) := by
      simpa [hupper] using hlarge
    have hbound := hraw.1 hχ ha hb t₀ ht₀ hlarge' t₁ t₂ ht₁ h12 h2₀
    simpa [hupper] using hbound
  · intro hχ ha hb t₁ t₂ ht₁ h12
    have hbound := hraw.2 hχ ha hb t₁ t₂ ht₁ h12
    simpa [hupper] using hbound

/-! ### Concrete norm-continuity and persistence mainline -/

/-- Exact norm-continuity frontier for the concrete interval stability gauge.
The distance functional is exposed directly rather than hidden behind an
abstract `StabilityNorms` field. -/
def IntervalDomainInitialContinuityRaw (p : CM2Params) : Prop :=
  ∀ uStar > 0,
    InitialContinuityRaw intervalDomain p
      intervalDomainStabilityNorms.xpSigmaDistance uStar

/-- Paper3 `Lemma_3_3` for the concrete interval stability norms, routed from
the exposed raw initial-continuity frontier. -/
theorem intervalDomain_Lemma_3_3_for_concreteStabilityNorms_of_initialContinuityRaw
    (p : CM2Params)
    (hcont : IntervalDomainInitialContinuityRaw p) :
    Lemma_3_3 intervalDomain p intervalDomainStabilityNorms := by
  intro uStar huStar
  simpa [IntervalDomainInitialContinuityRaw, InitialContinuityRaw,
    InitialContinuityConclusion] using hcont uStar huStar


/-- Interval-domain compactness/regularization support from the exposed
frontiers, with the upper-envelope component discharged by the concrete
interval sup-norm max principle.

The remaining inputs are exactly the analytic frontiers not supplied by the
max-principle bridge: time-translate compactness, initial norm-continuity,
minimal upper bounds, and the Neumann-resolvent gradient estimate. -/
theorem intervalDomain_compactness_regularization_support_of_criteria
    (p : CM2Params) (K : CompactnessData intervalDomain)
    (N : StabilityNorms intervalDomain) (C : Paper3Constants intervalDomain p)
    (hupper : ∀ f : intervalDomain.Point → ℝ,
      K.upperEnvelope f = intervalDomain.supNorm f)
    (hcompact :
      TimeTranslateCompactnessRaw intervalDomain p K.locallyConverges)
    (hcont : ∀ uStar > 0,
      InitialContinuityConclusion intervalDomain p N uStar)
    (hminUpper : p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
      0 < p.χ₀ → p.χ₀ < min (chiBeta p / 2) (Real.sqrt (chiBeta p)) →
        ∀ u v : ℝ → intervalDomain.Point → ℝ,
          PositiveGlobalBoundedSolution intervalDomain p u v →
            EventuallyUpperBoundMinimalConclusion intervalDomain p C u)
    (hres :
      NeumannResolventGradientBoundExistsRaw intervalDomain
        K.neumannResolventGradientBound) :
    Lemma_3_1 intervalDomain p ∧
      Lemma_3_2 intervalDomain p K ∧
      Lemma_3_3 intervalDomain p N ∧
      Lemma_3_4 intervalDomain p K ∧
      Lemma_3_5 intervalDomain p C ∧
      Lemma_7_1 intervalDomain K :=
  ⟨Lemma_3_1.holds intervalDomain p,
    Lemma_3_2.of_timeTranslateCompactnessRaw hcompact,
    Lemma_3_3.of_assumed_continuity_branch hcont,
    intervalDomain_Lemma_3_4_of_upperEnvelope_eq_supNorm p K hupper,
    Lemma_3_5.of_assumed_bound_branch hminUpper,
    Lemma_7_1.of_neumannResolventGradientBoundExistsRaw hres⟩

















































/-! ### Concrete-norm global stability wrappers -/





end

end Chemotaxis.Paper3
