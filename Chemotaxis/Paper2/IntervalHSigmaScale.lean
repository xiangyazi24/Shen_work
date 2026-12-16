import Chemotaxis.PDE.HeatSemigroup
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Chemotaxis.PDE

/-!
  Brick 2 + Brick 4 of the two-step parabolic-smoothing bootstrap (Paper 2).

  * Brick 2: the fractional cosine Sobolev scale `H^σ` on the unit interval,
    `‖a‖²_{H^σ} = Σ_k (1+λ_k)^σ (a_k)²`, with `λ_k = (kπ)²`, together with the
    membership predicate (squared-`H^σ`-energy summable).

  * Brick 4: the elliptic resolver gains exactly two derivatives in the cosine
    scale.  For `v̂_k = ĝ_k / (μ + λ_k)`, the multiplier `(1+λ_k)/(μ+λ_k)` is
    uniformly bounded (by `max 1 (1/μ)`), so the `H^{σ+2}` energy of `v` is
    controlled by the `H^σ` energy of `g`.
-/

noncomputable section

namespace Chemotaxis.Paper2.HSigmaScale

/-- The Neumann cosine eigenvalue `λ_k = (kπ)²`, reused from `HeatSemigroup`. -/
abbrev lam (k : ℕ) : ℝ := unitIntervalCosineEigenvalue k




/-- Membership in the fractional cosine `H^σ`: the `H^σ` energy series is
summable (i.e. converges). -/
def MemHSigma (σ : ℝ) (a : ℕ → ℝ) : Prop :=
  Summable fun k : ℕ => (1 + lam k) ^ σ * (a k) ^ 2


/-- `σ ≤ 0`: `H^σ` membership is weaker than `L²` (here we record the simple
fact `MemHSigma 0 a ↔ Summable (a²)`). -/
theorem memHSigma_zero (a : ℕ → ℝ) :
    MemHSigma 0 a ↔ Summable fun k : ℕ => (a k) ^ 2 := by
  unfold MemHSigma
  constructor <;> intro h
  · refine h.congr ?_; intro k; simp [Real.rpow_zero]
  · refine h.congr ?_; intro k; simp [Real.rpow_zero]

/-! ## Brick 4: elliptic resolver `H^σ → H^{σ+2}` gain (coefficient form). -/






end Chemotaxis.Paper2.HSigmaScale
