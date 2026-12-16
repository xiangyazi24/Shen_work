import Chemotaxis.Paper1.WholeLineCauchyTruncation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation

open Chemotaxis.Paper1

open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction

noncomputable section

namespace Chemotaxis.Paper1

set_option maxSynthPendingDepth 10

/-!
# The paper-faithful BUC phase space

The paper defines `C_unif^b(R)` as the bounded uniformly continuous functions.
The historical repository predicate `IsCUnifBdd` only stores continuity and
boundedness, so it is retained for compatibility while the genuine Cauchy
construction uses the stronger predicate below.
-/

/-- Bounded continuous functions whose underlying maps are uniformly
continuous form a real vector subspace of the ambient sup-norm space. -/
def wholeLineBUCSubmodule : Submodule ℝ (BoundedContinuousFunction ℝ ℝ) where
  carrier := {f | UniformContinuous (f : ℝ → ℝ)}
  zero_mem' := by
    change UniformContinuous (fun _ : ℝ => (0 : ℝ))
    exact uniformContinuous_const
  add_mem' := by
    intro f g hf hg
    have hsimpa := hf.add hg
    simp only [mem_ofPred_eq, BoundedContinuousFunction.coe_add] at hsimpa ⊢; exact hsimpa
  smul_mem' := by
    intro c f hf
    have hsimpa := hf.const_smul c
    simp only [mem_ofPred_eq, BoundedContinuousFunction.coe_smul, smul_eq_mul] at hsimpa ⊢;
    exact hsimpa

/-- The genuine complete normed phase space `BUC(ℝ)`. -/
abbrev WholeLineBUC := wholeLineBUCSubmodule

instance : SecondCountableTopologyEither ℝ WholeLineBUC :=
  secondCountableTopologyEither_of_left ℝ WholeLineBUC

/-- Uniformly continuous bounded functions form a closed subset of the
complete sup-norm space of bounded continuous functions. -/
theorem isClosed_wholeLineBUC :
    IsClosed (wholeLineBUCSubmodule :
      Set (BoundedContinuousFunction ℝ ℝ)) := by
  apply IsSeqClosed.isClosed
  intro fs f hfs hlim
  have hunif : TendstoUniformly (fun n => (fs n : ℝ → ℝ))
      (f : ℝ → ℝ) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  exact hunif.uniformContinuous (Frequently.of_forall hfs)

noncomputable instance wholeLineBUCCompleteSpace : CompleteSpace WholeLineBUC :=
  isClosed_wholeLineBUC.completeSpace_coe

/-- Completeness for the norm-induced uniformity selected by generic Banach
space theorems.  The subtype uniformity above and this metric uniformity have
the same distance, but Lean does not identify the two reducible instance paths
for `WholeLineBUC`. -/
theorem wholeLineBUCMetricCompleteSpace :
    @CompleteSpace WholeLineBUC
      (@PseudoMetricSpace.toUniformSpace WholeLineBUC inferInstance) := by
  let : UniformSpace WholeLineBUC := PseudoMetricSpace.toUniformSpace
  let f : WholeLineBUC → BoundedContinuousFunction ℝ ℝ := fun u => u.1
  have hf : Isometry f := by
    intro u v
    rfl
  apply (completeSpace_iff_isComplete_range hf.isUniformInducing).2
  have hrange : Set.range f =
      (wholeLineBUCSubmodule : Set (BoundedContinuousFunction ℝ ℝ)) := by
    ext g
    simp [f]
  rw [hrange]
  exact isClosed_wholeLineBUC.isComplete

/- Mathlib's `NormedAddCommGroup → NormedAddGroup → ENormedAddMonoid`
instance chain is not synthesized through this reducible submodule alias. -/
noncomputable instance wholeLineBUCENormedAddMonoid :
    ENormedAddMonoid WholeLineBUC :=
  NormedAddGroup.toENormedAddMonoid

noncomputable instance wholeLineBUCNormSMulClass :
    NormSMulClass ℝ WholeLineBUC :=
  NormedSpace.toNormSMulClass

theorem WholeLineBUC.isCUnifBdd (u : WholeLineBUC) :
    IsCUnifBdd (u.1 : ℝ → ℝ) := by
  refine ⟨u.2.continuous, ⟨‖u.1‖, ?_⟩⟩
  intro x
  simpa [Real.norm_eq_abs] using
    BoundedContinuousFunction.norm_coe_le_norm u.1 x

/-- Bridge the subtype metric and the inherited submodule norm.  Lean selects
these through different reducible-instance paths for `WholeLineBUC`, although
both are the ambient sup metric. -/
theorem WholeLineBUC.dist_eq_norm_sub (u w : WholeLineBUC) :
    dist u w = ‖u - w‖ := by
  change dist u.1 w.1 = ‖u.1 - w.1‖
  exact dist_eq_norm _ _

theorem WholeLineBUC.dist_zero_eq_norm (u : WholeLineBUC) :
    dist u 0 = ‖u‖ := by
  change dist u.1 0 = ‖u.1‖
  simp

theorem WholeLineBUC.abs_apply_le_norm (u : WholeLineBUC) (x : ℝ) :
    |u.1 x| ≤ ‖u‖ := by
  change |u.1 x| ≤ ‖u.1‖
  simpa [Real.norm_eq_abs] using
    BoundedContinuousFunction.norm_coe_le_norm u.1 x

theorem WholeLineBUC.apply_le_norm (u : WholeLineBUC) (x : ℝ) :
    u.1 x ≤ ‖u‖ :=
  (le_abs_self _).trans (WholeLineBUC.abs_apply_le_norm u x)

/-- Point evaluation on the genuine BUC phase space, as a continuous linear
map.  This is the bridge used to commute pointwise evaluation with BUC-valued
Bochner integrals. -/
def wholeLineBUCEvalCLM (x : ℝ) : WholeLineBUC →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp
    wholeLineBUCSubmodule.subtypeL


/-- Construct a BUC element from an explicit uniform bound. -/
def wholeLineBUCOfUniformBound
    (f : ℝ → ℝ) (hf : UniformContinuous f) (M : ℝ)
    (hM : ∀ x, |f x| ≤ M) : WholeLineBUC :=
  ⟨{
    toContinuousMap := ⟨f, hf.continuous⟩
    map_bounded' := ⟨2 * M, fun x y => by
      rw [Real.dist_eq]
      exact (abs_sub (f x) (f y)).trans
        (by linarith [hM x, hM y])⟩ }, hf⟩

@[simp] theorem wholeLineBUCOfUniformBound_apply
    (f : ℝ → ℝ) (hf : UniformContinuous f) (M : ℝ)
    (hM : ∀ x, |f x| ≤ M) (x : ℝ) :
    (wholeLineBUCOfUniformBound f hf M hM).1 x = f x :=
  rfl

/-- Build an element of the genuine BUC space from a paper-level function. -/
def wholeLineBUCOfPaperCUnifBdd
    (f : ℝ → ℝ) (hf : PaperCUnifBdd f) : WholeLineBUC := by
  let M : ℝ := Classical.choose hf.2
  have hM : ∀ x, |f x| ≤ M := Classical.choose_spec hf.2
  refine ⟨{
    toContinuousMap := ⟨f, hf.1.continuous⟩
    map_bounded' := ⟨2 * M, ?_⟩ }, hf.1⟩
  intro x y
  rw [Real.dist_eq]
  calc
    |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM x) (hM y)
    _ = 2 * M := by ring


/-- Continuous BUC-valued trajectories on a compact time interval. -/
abbrev WholeLineBUCTrajectory (T : ℝ) :=
  ContinuousMap (Set.Icc (0 : ℝ) T) WholeLineBUC


/-- Evaluation of a BUC trajectory is jointly continuous in time and space. -/
theorem wholeLineBUCTrajectory_jointContinuous
    {T : ℝ} (U : WholeLineBUCTrajectory T) :
    Continuous (fun z : Set.Icc (0 : ℝ) T × ℝ => (U z.1).1 z.2) := by
  fun_prop




section WholeLineCauchyBUCAxiomAudit


end WholeLineCauchyBUCAxiomAudit

end Chemotaxis.Paper1
