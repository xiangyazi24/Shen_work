import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.WeightedPaths

/-!
# The nonlinear contraction and a profile-independent lifespan

This file contains N06--N07. The trajectory metric is the maximum of the
two product norms. The route's sum-norm upper constants remain valid for
this metric and give the same dependence only on the positive value band.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace ShenWork.HigherDim.Existence

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
variable {τ δ M : ℝ} {H : NeumannHeat Ω φ} {P : Parameters}

/-- The upper bound for the distance from the heat center after one Picard step. -/
noncomputable def selfMapSize (CH : ℝ) (C : CoefficientBounds H P δ M)
    (t : ℝ) : ℝ :=
  (2 + Real.pi * CH) * C.B0 * (CH * M + δ / 2) * Real.sqrt t +
    (1 + 2 * CH) * C.C0 * t

/-- The Lipschitz factor for one Picard step. -/
noncomputable def contractionSize (CH : ℝ) (C : CoefficientBounds H P δ M)
    (t : ℝ) : ℝ :=
  (2 + Real.pi * CH) * (C.B0 + C.LB * (CH * M + δ / 2)) * Real.sqrt t +
    (1 + 2 * CH) * C.LC * t

/-- An explicit positive time depending only on the band and coefficient constants. -/
noncomputable def chosenLocalTime (CH : ℝ) (C : CoefficientBounds H P δ M) : ℝ :=
  let r := δ / 2
  let A := (2 + Real.pi * CH) * C.B0 * (CH * M + r)
  let D := (1 + 2 * CH) * C.C0
  let E := (2 + Real.pi * CH) * (C.B0 + C.LB * (CH * M + r))
  let F := (1 + 2 * CH) * C.LC
  min 1 (min ((r / (2 * (A + 1))) ^ 2)
    (min (r / (2 * (D + 1)))
      (min ((1 / (4 * (E + 1))) ^ 2) (1 / (4 * (F + 1))))))

/-- N07: the explicit time satisfies both smallness inequalities. -/
theorem chosenLocalTime_spec {CH : ℝ} (hCH : 0 ≤ CH)
    (hδ : 0 < δ) (hδM : δ ≤ M) (C : CoefficientBounds H P δ M) :
    0 < chosenLocalTime CH C ∧ chosenLocalTime CH C ≤ 1 ∧
      selfMapSize CH C (chosenLocalTime CH C) ≤ δ / 2 ∧
      contractionSize CH C (chosenLocalTime CH C) ≤ 1 / 2 := by
  sorry

/-- The actual Picard value formula, before packaging its derivative graph. -/
noncomputable def picardValues (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (w : WeightedSpace Ω τ) (t : ℝ) : KFun Ω :=
  H.op t f +
    ∫ s in Ioo (0 : ℝ) t, H.op (t - s) (nonlinearForcing H P (weightedEval w s))

/-- H04 makes the Picard formula an actual weighted trajectory on the positive ball. -/
theorem exists_picard_lift (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    ∃ W : WeightedSpace Ω τ,
      ∀ t ∈ Icc 0 τ, weightedEval W t = picardValues H P f w.val t := by
  sorry

/-- The derivative-graph representative of the explicitly prescribed Picard formula. -/
noncomputable def picardLift (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) : WeightedSpace Ω τ :=
  Classical.choose (exists_picard_lift hn hΩ H P hτ hτ1 hδ hδM hf hc w)

/-- The selected lift has the exact displayed values at every closed-interval time. -/
theorem picardLift_values (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    ∀ t ∈ Icc 0 τ,
      weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) t =
        picardValues H P f w.val t := by
  sorry

/-- N06: the quantitative self-map estimate in the actual weighted metric. -/
theorem picard_self_map_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    dist (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) c ≤
      selfMapSize CH C τ := by
  sorry

/-- N07: the quantitative difference estimate in the actual weighted metric. -/
theorem picard_difference_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w z : PositiveBall c f δ) :
    dist (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w)
      (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc z) ≤
        contractionSize CH C τ * dist w z := by
  sorry

/-- The small self-map bound places the prescribed Picard lift back in the ball. -/
theorem picardLift_mem (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M) (hsmall : selfMapSize CH C τ ≤ δ / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w ∈ positiveBall c f δ := by
  sorry

/-- The genuine self-map of the complete positive ball. -/
noncomputable def picardMap (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M) (hsmall : selfMapSize CH C τ ≤ δ / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) :
    PositiveBall c f δ → PositiveBall c f δ :=
  fun w =>
    ⟨picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w,
      picardLift_mem hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hf hc w⟩

/-- N07: the numerical smallness condition gives a Mathlib contraction. -/
theorem picard_contracting (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M)
    (hsmall : selfMapSize CH C τ ≤ δ / 2)
    (hcontract : contractionSize CH C τ ≤ 1 / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) :
    ContractingWith (1 / 2 : ℝ≥0)
      (picardMap hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hf hc) := by
  sorry

end

end ShenWork.HigherDim.Existence
