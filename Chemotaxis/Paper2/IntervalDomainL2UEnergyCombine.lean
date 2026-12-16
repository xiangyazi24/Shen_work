/-
  The chemotaxis-flux integration-by-parts lemma and the flux-difference
  pointwise bound, toward the `u`-only parabolic energy inequality
  `E_u' ≤ K · E_u`.

  This file proves, with no `sorry`/`admit`/`axiom`:

  * `intervalFluxByParts` — **(3)** the chemotaxis IBP
    `∫₀¹ φ·F' = − ∫₀¹ φ'·F` for `C¹` `φ` and `F` with the flux `F` vanishing at
    the endpoints (`F 0 = F 1 = 0`, the genuine Neumann content for the
    chemotaxis flux `u·∂ₓv/(1+v)^β`, whose `∂ₓv` factor is `0` at `0,1`).  This
    is the single-IBP cousin of `intervalEnergyByParts`.
-/
import Chemotaxis.Paper2.IntervalDomainL2UEnergyInequality
import Chemotaxis.Paper2.IntervalDomainL2StaticVDifference

open Chemotaxis.Paper2

open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology

namespace Chemotaxis.Paper2

noncomputable section

open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)

/-! ## deriv↔RGrad bridge: `∂ₓ(lift v) = resolverGradReal` on the interior

The chemotaxis flux reads the genuine spatial derivative `deriv (lift (v t))` of
the solution's `v`.  Step (1) (`solution_v_eq_resolver_pointwise_of_solution_interior`)
plus the resolver value-series form (`resolverR_apply_eq`) identify
`lift (v t)` with the resolver cosine value series on the OPEN interval `(0,1)`;
`solution_resolver_grad_hasDerivAt` differentiates that series to the gradient
series `resolverGradReal`.  Since `deriv` respects local equality on an open
neighbourhood, the two derivatives agree on `(0,1)`. -/

/-- On the open interior `(0,1)`, the genuine spatial derivative of the solution's
`v(·,t)` equals the resolver gradient series `resolverGradReal p (u t)`. -/
theorem solution_lift_v_deriv_eq_resolverGrad
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  classical
  -- The resolver cosine value series.
  set S : ℝ → ℝ := fun z : ℝ =>
    ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
      Real.cos ((k : ℝ) * Real.pi * z) with hS
  -- `S` has derivative `resolverGradReal` at `x` (via the gradient bridge).
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hSderiv : HasDerivAt S (intervalNeumannResolverRGrad p (u t) ⟨x, hxIcc⟩) x := by
    rw [hS]; exact solution_resolver_grad_hasDerivAt hsol ht hxIcc
  -- `lift (v t)` agrees with `S` on the open `(0,1)` (step (1) + `resolverR_apply_eq`).
  have hEq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, intervalDomainLift (v t) y = S y := by
    intro y hy
    have h1 := solution_v_eq_resolver_pointwise_of_solution_interior hsol ht hy
    rw [resolverR_apply_eq] at h1
    rw [hS]; exact h1.symm
  -- `deriv` is local: agreement on the open nbhd `(0,1)` ⇒ equal derivatives.
  have hloc : intervalDomainLift (v t) =ᶠ[𝓝 x] S := by
    refine Filter.eventuallyEq_of_mem ?_ hEq
    exact IsOpen.mem_nhds isOpen_Ioo hx
  rw [hloc.deriv_eq, hSderiv.deriv, resolverGradReal_eq p (u t) ⟨x, hxIcc⟩]

/-- `resolverGradReal p u 0 = 0`: every term carries `sin(kπ·0) = 0`. -/
theorem resolverGradReal_zero (p : CM2Params) (u : intervalDomainPoint → ℝ) :
    resolverGradReal p u 0 = 0 := by
  unfold resolverGradReal
  have : (fun k : ℕ => (intervalNeumannResolverCoeff p u k).re *
      (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * (0:ℝ)))) = fun _ => 0 := by
    funext k; simp
  rw [this, tsum_zero]

/-- `resolverGradReal p u 1 = 0`: every term carries `sin(kπ·1) = sin(kπ) = 0`. -/
theorem resolverGradReal_one (p : CM2Params) (u : intervalDomainPoint → ℝ) :
    resolverGradReal p u 1 = 0 := by
  unfold resolverGradReal
  have : (fun k : ℕ => (intervalNeumannResolverCoeff p u k).re *
      (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * (1:ℝ)))) = fun _ => 0 := by
    funext k
    have hsin : Real.sin ((k : ℝ) * Real.pi * 1) = 0 := by
      rw [mul_one]; exact Real.sin_nat_mul_pi k
    rw [hsin]; ring
  rw [this, tsum_zero]

/-- On the CLOSED interval `[0,1]`, `deriv(lift v) = resolverGradReal p (u t)`.
Interior agreement is `solution_lift_v_deriv_eq_resolverGrad`; at the endpoints both
sides are `0` (Neumann: `deriv(lift v) 0 = deriv(lift v) 1 = 0` from conjunct 7, and
`resolverGradReal` vanishes at `0,1` since every sine term does). -/
theorem solution_lift_v_deriv_eq_resolverGrad_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · -- `x = 0`
    subst hx0
    have hbc0 : deriv (intervalDomainLift (v t)) 0 = 0 :=
      (hsol.regularity.2.2.2.2.1 t ht).2.2.1
    rw [hbc0, resolverGradReal_zero]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · -- `x = 1`
      subst hx1
      have hbc1 : deriv (intervalDomainLift (v t)) 1 = 0 :=
        (hsol.regularity.2.2.2.2.1 t ht).2.2.2
      rw [hbc1, resolverGradReal_one]
    · -- interior
      exact solution_lift_v_deriv_eq_resolverGrad hsol ht ⟨hx0, hx1⟩

/-! ## (4) Flux-difference pointwise bound

The chemotaxis flux at a point is `flux = u · g / (1+v)^β` with `g = ∂ₓv`.  For two
solutions we bound `|flux₁ − flux₂|` by a constant times
`|u₁−u₂| + |g₁−g₂| + |v₁−v₂|`, using:

  * `(1+v)^β ≥ 1` (base `≥ 1`, exponent `β ≥ 0`), so `1/(1+v)^β ≤ 1`;
  * uniform L∞ bounds `|uᵢ| ≤ U`, `|gᵢ| ≤ G` on `[0,1]`;
  * the local Lipschitz of `s ↦ (1+s)^β` on the bounded positive range of `v`.

We isolate the pure algebraic estimate here (in terms of abstract bounded reals),
then specialise to the lift values. -/

/-- **(4) Algebraic flux-difference bound.**

Write `flux = a · g · q` where `q = 1/(1+v)^β ∈ (0,1]` (since `1+v ≥ 1`, `β ≥ 0`).
With `|aᵢ| ≤ U`, `|gᵢ| ≤ G`, `0 < qᵢ ≤ 1`, and the quotient `q` Lipschitz in `v`
with constant `Lq` on the relevant range (`|q₁ − q₂| ≤ Lq · |v₁ − v₂|`),

  `|a₁ g₁ q₁ − a₂ g₂ q₂|
     ≤ |a₁ − a₂| + U · |g₁ − g₂| + U·G·Lq · |v₁ − v₂|`.

(Telescoping `a₁g₁q₁ − a₂g₂q₂ = (a₁−a₂)g₁q₁ + a₂(g₁−g₂)q₁ + a₂g₂(q₁−q₂)` and
bounding each factor.) -/
theorem flux_diff_pointwise_bound
    {a₁ a₂ g₁ g₂ q₁ q₂ v₁ v₂ U G Lq : ℝ}
    (ha₁ : |a₁| ≤ U) (ha₂ : |a₂| ≤ U)
    (hg₁ : |g₁| ≤ G) (hg₂ : |g₂| ≤ G)
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (hUnn : 0 ≤ U) (hGnn : 0 ≤ G)
    (hqLip : |q₁ - q₂| ≤ Lq * |v₁ - v₂|) :
    |a₁ * g₁ * q₁ - a₂ * g₂ * q₂|
      ≤ G * |a₁ - a₂| + U * |g₁ - g₂| + U * G * Lq * |v₁ - v₂| := by
  have _ := ha₁
  have _ := hq₂0
  have _ := hq₂1
  have htel : a₁ * g₁ * q₁ - a₂ * g₂ * q₂
      = (a₁ - a₂) * g₁ * q₁ + a₂ * (g₁ - g₂) * q₁ + a₂ * g₂ * (q₁ - q₂) := by ring
  rw [htel]
  refine (abs_add_three _ _ _).trans ?_
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- |(a₁−a₂) g₁ q₁| ≤ G·|a₁−a₂|
    rw [abs_mul, abs_mul]
    have h1 : |a₁ - a₂| * |g₁| * |q₁| ≤ |a₁ - a₂| * G * 1 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hg₁ (abs_nonneg _)
      · rw [abs_of_nonneg hq₁0]; exact hq₁1
      · exact abs_nonneg _
      · positivity
    calc |a₁ - a₂| * |g₁| * |q₁| ≤ |a₁ - a₂| * G * 1 := h1
      _ = G * |a₁ - a₂| := by ring
  · -- |a₂ (g₁−g₂) q₁| ≤ U·|g₁−g₂|
    rw [abs_mul, abs_mul]
    have h1 : |a₂| * |g₁ - g₂| * |q₁| ≤ U * |g₁ - g₂| * 1 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right ha₂ (abs_nonneg _)
      · rw [abs_of_nonneg hq₁0]; exact hq₁1
      · exact abs_nonneg _
      · positivity
    calc |a₂| * |g₁ - g₂| * |q₁| ≤ U * |g₁ - g₂| * 1 := h1
      _ = U * |g₁ - g₂| := by ring
  · -- |a₂ g₂ (q₁−q₂)| ≤ U·G·Lq·|v₁−v₂|
    rw [abs_mul, abs_mul]
    calc |a₂| * |g₂| * |q₁ - q₂|
        ≤ U * G * (Lq * |v₁ - v₂|) := by
          apply mul_le_mul
          · exact mul_le_mul ha₂ hg₂ (abs_nonneg _) hUnn
          · exact hqLip
          · exact abs_nonneg _
          · positivity
      _ = U * G * Lq * |v₁ - v₂| := by ring

/-! ## (A) helper bounds for the chemotaxis quotient `q = (1+v)^{-β}`

`q(v) = (1+v)^{-β}` for `v ≥ 0` (the positive solution range gives `lift(v t) ≥ 0`
since `v t` is a positive classical solution, but here we only need `v ≥ 0`,
equivalently `1+v ≥ 1`).  Two facts:

  * `q ∈ (0,1]`: base `1+v ≥ 1`, exponent `−β ≤ 0` ⇒ `(1+v)^{-β} ≤ 1`, and `> 0`;
  * `q` is `β`-Lipschitz in `v` on `v ≥ 0`: derivative `−β(1+v)^{-β-1}` has
    absolute value `β(1+v)^{-β-1} ≤ β` (since `1+v ≥ 1`, `-β-1 ≤ 0`). -/

/-- `(1+v)^{-β} ∈ (0,1]` for `v ≥ 0` and `β ≥ 0`. -/
theorem chemQuotient_mem_Ioc
    {β v : ℝ} (hβ : 0 ≤ β) (hv : 0 ≤ v) :
    0 < (1 + v) ^ (-β) ∧ (1 + v) ^ (-β) ≤ 1 := by
  have hbase : (1 : ℝ) ≤ 1 + v := by linarith
  have hbase_pos : (0 : ℝ) < 1 + v := by linarith
  refine ⟨Real.rpow_pos_of_pos hbase_pos _, ?_⟩
  -- `(1+v)^{-β} ≤ 1^{-β} = 1` since `1+v ≥ 1` and exponent `-β ≤ 0`.
  have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) hbase
    (by linarith : -β ≤ 0)
  simpa using this

/-- **(A)-helper (iii): `β`-Lipschitz of `s ↦ (1+s)^{-β}` on `s ≥ 0`.**
For `v₁, v₂ ≥ 0`,
`|(1+v₁)^{-β} − (1+v₂)^{-β}| ≤ β · |v₁ − v₂|`.
MVT on the convex `Icc 0 (max v₁ v₂) ⊆ [0,∞)`; the derivative
`−β·(1+s)^{-β-1}` has norm `β·(1+s)^{-β-1} ≤ β` there (`1+s ≥ 1`, exponent `≤ 0`). -/
theorem chemQuotient_lipschitz
    {β : ℝ} (hβ : 0 ≤ β) {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    |(1 + v₁) ^ (-β) - (1 + v₂) ^ (-β)| ≤ β * |v₁ - v₂| := by
  set M : ℝ := max v₁ v₂ with hM
  have hv₁M : v₁ ∈ Set.Icc (0:ℝ) M := ⟨hv₁, le_max_left _ _⟩
  have hv₂M : v₂ ∈ Set.Icc (0:ℝ) M := ⟨hv₂, le_max_right _ _⟩
  have hconv : Convex ℝ (Set.Icc (0:ℝ) M) := convex_Icc 0 M
  -- derivative on `Icc 0 M`.
  have hderiv : ∀ s ∈ Set.Icc (0:ℝ) M,
      HasDerivWithinAt (fun y : ℝ => (1 + y) ^ (-β))
        (-β * (1 + s) ^ (-β - 1)) (Set.Icc (0:ℝ) M) s := by
    intro s hs
    have hbase_pos : (0:ℝ) < 1 + s := by have := hs.1; linarith
    have hb : HasDerivAt (fun y : ℝ => (1 + y)) (1 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_add (1 : ℝ)
    have hrp : HasDerivAt (fun y : ℝ => (1 + y) ^ (-β))
        ((-β) * (1 + s) ^ (-β - 1) * 1) s :=
      (Real.hasDerivAt_rpow_const (p := -β) (Or.inl (ne_of_gt hbase_pos))).comp s hb
    have : (-β) * (1 + s) ^ (-β - 1) * 1 = -β * (1 + s) ^ (-β - 1) := by ring
    rw [this] at hrp
    exact hrp.hasDerivWithinAt
  -- derivative norm bound `≤ β` on `Icc 0 M`.
  have hbound : ∀ s ∈ Set.Icc (0:ℝ) M, ‖-β * (1 + s) ^ (-β - 1)‖ ≤ β := by
    intro s hs
    have hbase : (1:ℝ) ≤ 1 + s := by have := hs.1; linarith
    have hbase_pos : (0:ℝ) < 1 + s := by linarith
    have hle1 : (1 + s) ^ (-β - 1) ≤ 1 := by
      have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) hbase
        (by linarith : -β - 1 ≤ 0)
      simpa using this
    have hpos : (0:ℝ) ≤ (1 + s) ^ (-β - 1) := (Real.rpow_pos_of_pos hbase_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_nonneg hpos]
    calc β * (1 + s) ^ (-β - 1) ≤ β * 1 := mul_le_mul_of_nonneg_left hle1 hβ
      _ = β := by ring
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hv₂M hv₁M
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt

/-! ## (A) uniform L∞ helper bounds on `[0,1]` -/

/-- **(A)-helper (i): `resolverGradReal p (u τ)` is continuous on ℝ** (exported from
the inline argument inside `static_v_grad_L2_le_Eu`).  Uniform-limit of continuous
terms under the summable gradient majorant `∑ₖ |coeffₖ.re|·kπ` from source decay. -/
theorem resolverGradReal_continuous_of_sourceDecay
    {p : CM2Params} {w : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p w) :
    Continuous (fun x : ℝ => resolverGradReal p w x) := by
  have hmaj := resolverGrad_majorant_summable_of_sourceDecay hdecay.C_nonneg hdecay.decay
  refine continuous_tsum (fun k => ?_) hmaj (fun k x => ?_)
  · exact continuous_const.mul (continuous_const.mul
      (Real.continuous_sin.comp (by fun_prop)))
  · rw [Real.norm_eq_abs, abs_mul]
    have hsin : |(-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * x))|
        ≤ (k : ℝ) * Real.pi := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)),
        abs_of_nonneg Real.pi_pos.le]
      have h1 : |Real.sin ((k : ℝ) * Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
      nlinarith [mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le, abs_nonneg
        (Real.sin ((k : ℝ) * Real.pi * x)), h1]
    exact mul_le_mul_of_nonneg_left hsin (abs_nonneg _)

/-- Classical-solution corollary of `resolverGradReal_continuous_of_sourceDecay`. -/
theorem resolverGradReal_continuous
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    Continuous (fun x : ℝ => resolverGradReal p (u τ) x) :=
  resolverGradReal_continuous_of_sourceDecay (sourceCoeffQuadraticDecay_of_solution hsol hτ)

/-- The termwise SECOND-derivative cosine series of the resolver gradient:
`z ↦ ∑ₖ (v̂_k).re · (−(kπ)² · cos(kπ z))`.  This is the derivative of
`resolverGradReal p u` once the gradient `ℓ¹` (second-derivative) majorant
`∑ₖ |(v̂_k).re|·(kπ)²` is summable. -/
noncomputable def resolverGrad2Real (p : CM2Params) (u : intervalDomainPoint → ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
    (-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * z))

/-- **(B)-helper: `resolverGrad2Real p (u τ)` is continuous on ℝ.**  Uniform-limit
of continuous terms under the summable second-derivative majorant
`∑ₖ |(v̂_k).re|·(kπ)²` (from source quadratic decay). -/
theorem resolverGrad2Real_continuous_of_sourceDecay
    {p : CM2Params} {w : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p w) :
    Continuous (fun z : ℝ => resolverGrad2Real p w z) := by
  have hmaj :=
    Chemotaxis.IntervalResolverGradientTransfer.resolverGrad2_majorant_summable_of_sourceDecay
      hdecay.C_nonneg hdecay.decay
  refine continuous_tsum (fun k => ?_) hmaj (fun k z => ?_)
  · exact continuous_const.mul (continuous_const.mul
      (Real.continuous_cos.comp (by fun_prop)))
  · rw [Real.norm_eq_abs, abs_mul]
    have hcos : |(-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * z))|
        ≤ ((k : ℝ) * Real.pi) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ) * Real.pi) ^ 2)]
      have h1 : |Real.cos ((k : ℝ) * Real.pi * z)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [sq_nonneg ((k:ℝ) * Real.pi), abs_nonneg (Real.cos ((k : ℝ) * Real.pi * z)), h1]
    exact mul_le_mul_of_nonneg_left hcos (abs_nonneg _)

/-- **(B): `resolverGradReal p (u τ)` has derivative `resolverGrad2Real p (u τ)` at
every real point**, for a positive classical solution.  Via the second-derivative
bridge `resolverGrad_hasDerivAt_grad2` fed the summable `∑ |(v̂_k).re|·(kπ)²` from
source decay.  (`resolverGradReal` is definitionally the sine series.) -/
theorem resolverGradReal_hasDerivAt_of_sourceDecay
    {p : CM2Params} {w : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p w) (z : ℝ) :
    HasDerivAt (fun y : ℝ => resolverGradReal p w y) (resolverGrad2Real p w z) z := by
  have hmaj :=
    Chemotaxis.IntervalResolverGradientTransfer.resolverGrad2_majorant_summable_of_sourceDecay
      hdecay.C_nonneg hdecay.decay
  -- `resolverGradReal p w` is definitionally the sine series; `resolverGrad2Real`
  -- is the termwise second-derivative cosine series — exactly the bridge conclusion.
  exact Chemotaxis.IntervalResolverGradientTransfer.resolverGrad_hasDerivAt_grad2 hmaj z

/-- **(B): `resolverGradReal p (u τ)` is `C¹` on `Icc 0 1`.**  It is differentiable
everywhere with derivative `resolverGrad2Real p (u τ)` (a uniformly-convergent
continuous series), so by `contDiff_one_iff_deriv` it is `C¹` on all of ℝ, hence on
the closed `[0,1]`.  This is the missing closed-interval input for the flux factor
`∂ₓ(lift v) = resolverGradReal` of `flux_contDiffOn_Icc`. -/
theorem resolverGradReal_contDiffOn_Icc_of_sourceDecay
    {p : CM2Params} {w : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p w) :
    ContDiffOn ℝ 1 (fun x : ℝ => resolverGradReal p w x) (Set.Icc (0:ℝ) 1) := by
  have hderiv : ∀ z : ℝ,
      HasDerivAt (fun y : ℝ => resolverGradReal p w y) (resolverGrad2Real p w z) z :=
    fun z => resolverGradReal_hasDerivAt_of_sourceDecay hdecay z
  have hdiff : Differentiable ℝ (fun x : ℝ => resolverGradReal p w x) :=
    fun z => (hderiv z).differentiableAt
  -- `deriv (resolverGradReal …) = resolverGrad2Real …`, which is continuous.
  have hderiv_eq : deriv (fun y : ℝ => resolverGradReal p w y)
      = fun z => resolverGrad2Real p w z := by
    funext z; exact (hderiv z).deriv
  have hcontD : Continuous (deriv (fun y : ℝ => resolverGradReal p w y)) := by
    rw [hderiv_eq]; exact resolverGrad2Real_continuous_of_sourceDecay hdecay
  have hC1 : ContDiff ℝ 1 (fun x : ℝ => resolverGradReal p w x) :=
    contDiff_one_iff_deriv.2 ⟨hdiff, hcontD⟩
  exact hC1.contDiffOn

/-- Classical-solution corollary of `resolverGradReal_contDiffOn_Icc_of_sourceDecay`. -/
theorem resolverGradReal_contDiffOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ContDiffOn ℝ 1 (fun x : ℝ => resolverGradReal p (u τ) x) (Set.Icc (0:ℝ) 1) :=
  resolverGradReal_contDiffOn_Icc_of_sourceDecay (sourceCoeffQuadraticDecay_of_solution hsol hτ)

/-! ## (A) The L²-integrated flux-difference bound

The chemotaxis flux at `(τ, y)` is
`fluxᵢ(τ,y) = lift(uᵢ τ) y · deriv(lift(vᵢ τ)) y / (1 + lift(vᵢ τ) y)^β`
(so that `chemDivᵢ = ∂ₓ(fluxᵢ) = intervalDomainChemotaxisDiv p (uᵢ τ) (vᵢ τ)`).  We
prove `∫₀¹ (flux₁ − flux₂)² ≤ C · E_u(τ)`.

The bound needs `1 + lift(vᵢ τ) > 0` on `[0,1]`; we record the (physical-model)
nonnegativity of the chemical concentration `vᵢ ≥ 0` on `[0,1]` as the named
hypotheses `hv₁nn`/`hv₂nn` (it is exactly `q = (1+v)^{-β} ∈ (0,1]`, and the genuine
content of the resolver of a positive source `ν u^γ` under the maximum principle —
a fact not carried by the abstract `IsPaper2ClassicalSolution`).  Everything else is
holds. -/

/-- The chemotaxis flux of a solution, as a plain real function on ℝ. -/
def intervalFlux (p : CM2Params) (u v : intervalDomainPoint → ℝ) (y : ℝ) : ℝ :=
  intervalDomainLift u y * deriv (intervalDomainLift v) y /
    (1 + intervalDomainLift v y) ^ p.β

/-- The continuous interior representative of the flux: `deriv(lift v)` replaced by
`resolverGradReal` and the quotient written as a product with `(1+v)^{-β}`.  Equal to
`intervalFlux` on the open interior `(0,1)` (where `deriv(lift v) = resolverGradReal`
and `a/b^β = a·b^{-β}` for `b > 0`). -/
def intervalFluxRepr (p : CM2Params) (u v : intervalDomainPoint → ℝ) (y : ℝ) : ℝ :=
  intervalDomainLift u y * resolverGradReal p u y *
    (1 + intervalDomainLift v y) ^ (-p.β)

/-- **Nonnegativity of the lifted chemical concentration, for free from a solution.**
A paper solution is a positive classical solution: `v ≥ 0` on the closed domain
(`IsPaper2ClassicalSolution.v_nonneg`).  For `x ∈ [0,1]` the lift `intervalDomainLift
(v τ) x` equals `v τ ⟨x, _⟩`, hence `≥ 0`.  This discharges every `hvnn`-style
hypothesis without an extra assumption. -/
theorem solution_lift_v_nonneg_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ intervalDomainLift (v τ) x := by
  intro x hx
  simp only [intervalDomainLift, hx, dif_pos]
  exact hsol.v_nonneg hτ.1 hτ.2

/-- Interior version of `solution_lift_v_nonneg_Icc` (`x ∈ (0,1) ⊆ [0,1]`). -/
theorem solution_lift_v_nonneg_Ioo
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 ≤ intervalDomainLift (v τ) x :=
  fun x hx => solution_lift_v_nonneg_Icc hsol hτ x (Set.Ioo_subset_Icc_self hx)

/-- On the interior `(0,1)`, the flux equals its continuous representative.  Uses
`solution_lift_v_deriv_eq_resolverGrad` (interior deriv↔RGrad) and
`a / b^β = a · b^{-β}` (valid since `1+v > 0`). -/
theorem intervalFlux_eq_repr_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hvnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ intervalDomainLift (v τ) x)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalFlux p (u τ) (v τ) y = intervalFluxRepr p (u τ) (v τ) y := by
  have hyIcc : y ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hy
  have hgrad := solution_lift_v_deriv_eq_resolverGrad hsol hτ hy
  have hbase_pos : (0:ℝ) < 1 + intervalDomainLift (v τ) y := by
    have := hvnn y hyIcc; linarith
  unfold intervalFlux intervalFluxRepr
  rw [hgrad, div_eq_mul_inv, ← Real.rpow_neg hbase_pos.le]

/-- `intervalFluxRepr` is continuous on `[0,1]` (each factor: `lift u` continuous;
`resolverGradReal` continuous; `(1+lift v)^{-β}` continuous since `1+lift v > 0`). -/
theorem intervalFluxRepr_continuousOn
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hvnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ intervalDomainLift (v τ) x) :
    ContinuousOn (intervalFluxRepr p (u τ) (v τ)) (Set.Icc (0:ℝ) 1) := by
  have hu : ContinuousOn (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    ((hsol.regularity.2.2.2.2.1 τ hτ).1.1).continuousOn
  have hg : ContinuousOn (fun x => resolverGradReal p (u τ) x) (Set.Icc (0:ℝ) 1) :=
    (resolverGradReal_continuous hsol hτ).continuousOn
  have hv : ContinuousOn (intervalDomainLift (v τ)) (Set.Icc (0:ℝ) 1) :=
    ((hsol.regularity.2.2.2.2.1 τ hτ).2.1).continuousOn
  have hbase : ContinuousOn (fun x => 1 + intervalDomainLift (v τ) x) (Set.Icc (0:ℝ) 1) :=
    continuousOn_const.add hv
  have hq : ContinuousOn (fun x => (1 + intervalDomainLift (v τ) x) ^ (-p.β))
      (Set.Icc (0:ℝ) 1) :=
    hbase.rpow_const (fun x hx => Or.inl (by have := hvnn x hx; linarith))
  exact (hu.mul hg).mul hq

/-- The `u`-difference integral equals `E_u`: `∫₀¹(lift u₁ − lift u₂)² = E_u(τ)`. -/
theorem lift_u_diff_sq_integral_eq_Eu
    (u₁ u₂ : ℝ → intervalDomainPoint → ℝ) (τ : ℝ) :
    (∫ y in (0:ℝ)..1,
        (intervalDomainLift (u₁ τ) y - intervalDomainLift (u₂ τ) y) ^ 2)
      = intervalDomainClassicalL2DifferenceEnergyU u₁ u₂ τ := by
  rw [intervalDomainL2UEnergy_eq_integral u₁ u₂ τ]
  refine intervalIntegral.integral_congr (fun y _ => ?_)
  by_cases hy : y ∈ Set.Icc (0:ℝ) 1
  · simp only [intervalDomainLift, hy, dif_pos]
  · simp [intervalDomainLift, hy]

/-! ## (B) flux C¹ regularity + endpoint vanishing -/

/-- **(B) flux endpoint vanishing.**  `fluxᵢ(τ,0) = fluxᵢ(τ,1) = 0` — the genuine
homogeneous-Neumann content (`∂ₓvᵢ = 0` at the endpoints, conjunct 7).  This is the
boundary datum `F 0 = F 1 = 0` consumed by `intervalFluxByParts`. -/
theorem flux_endpoint_zero
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    intervalFlux p (u τ) (v τ) 0 = 0 ∧ intervalFlux p (u τ) (v τ) 1 = 0 := by
  have hreg := (hsol.regularity.2.2.2.2.1 τ hτ).2
  have hbc0 : deriv (intervalDomainLift (v τ)) 0 = 0 := hreg.2.1
  have hbc1 : deriv (intervalDomainLift (v τ)) 1 = 0 := hreg.2.2
  refine ⟨?_, ?_⟩
  · unfold intervalFlux; rw [hbc0]; simp
  · unfold intervalFlux; rw [hbc1]; simp

/-- **(B) flux C¹ regularity on the interior `(0,1)`.**  Each `fluxᵢ(τ,·)` is `C¹`
on the open interior `(0,1)`: `fluxᵢ = lift(uᵢ)·∂ₓ(lift vᵢ)/(1+lift vᵢ)^β`, where
`lift uᵢ` is `C²` (conjunct 7, so `C¹`), `∂ₓ(lift vᵢ) = deriv(lift vᵢ)` is `C¹`
(`lift vᵢ` is `C²`, so its derivative is `C¹` on the interior), and `(1+lift vᵢ)^{-β}`
is `C¹` (rpow on the positive base `1+v ≥ 1 > 0`, using `hvnn`).  Hence
`chemDivᵢ = ∂ₓ(fluxᵢ)` is well-defined on the interior, which is exactly where the
chemotaxis integration-by-parts integrates. -/
theorem flux_contDiffOn_Ioo
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hvnn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ intervalDomainLift (v τ) x) :
    ContDiffOn ℝ 1 (intervalFlux p (u τ) (v τ)) (Set.Ioo (0:ℝ) 1) := by
  have hreg := hsol.regularity.1 τ hτ
  -- interior `C²` of `lift u` and `lift v`.
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) := hreg.1
  have hCv : ContDiffOn ℝ 2 (intervalDomainLift (v τ)) (Set.Ioo (0:ℝ) 1) := hreg.2
  -- `lift u` is `C¹` on the interior.
  have hu1 : ContDiffOn ℝ 1 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    hCu.of_le (by norm_num)
  -- `deriv (lift v)` is `C¹` on the open interior (derivative of a `C²` function;
  -- `deriv = derivWithin` on the open set, and `ContDiffOn.deriv_of_isOpen`).
  have hdv1 : ContDiffOn ℝ 1 (deriv (intervalDomainLift (v τ))) (Set.Ioo (0:ℝ) 1) := by
    have hderivWithin : ContDiffOn ℝ 1
        (derivWithin (intervalDomainLift (v τ)) (Set.Ioo (0:ℝ) 1)) (Set.Ioo (0:ℝ) 1) :=
      hCv.derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)
    refine hderivWithin.congr (fun x hx => ?_)
    exact (derivWithin_of_isOpen isOpen_Ioo hx).symm
  -- `(1+lift v)^{-β}` is `C¹` on the interior (rpow on positives).
  have hbase1 : ContDiffOn ℝ 1 (fun x => 1 + intervalDomainLift (v τ) x)
      (Set.Ioo (0:ℝ) 1) := contDiffOn_const.add (hCv.of_le (by norm_num))
  have hne : ∀ x ∈ Set.Ioo (0:ℝ) 1, (1 + intervalDomainLift (v τ) x) ≠ 0 := by
    intro x hx; have := hvnn x hx; positivity
  have hq1 : ContDiffOn ℝ 1 (fun x => (1 + intervalDomainLift (v τ) x) ^ (-p.β))
      (Set.Ioo (0:ℝ) 1) := hbase1.rpow_const_of_ne hne
  -- assemble: flux = (lift u · deriv(lift v)) · (1+lift v)^{-β} (quotient as product).
  have hprod : ContDiffOn ℝ 1
      (fun x => intervalDomainLift (u τ) x * deriv (intervalDomainLift (v τ)) x
        * (1 + intervalDomainLift (v τ) x) ^ (-p.β)) (Set.Ioo (0:ℝ) 1) :=
    (hu1.mul hdv1).mul hq1
  refine hprod.congr (fun x hx => ?_)
  -- `a·g/(1+v)^β = a·g·(1+v)^{-β}` (base `> 0`).
  have hbase_pos : (0:ℝ) < 1 + intervalDomainLift (v τ) x := by
    have := hvnn x hx; linarith
  unfold intervalFlux
  rw [div_eq_mul_inv, ← Real.rpow_neg hbase_pos.le]

/-- **(B) flux C¹ on the interior, holds for solutions.**  The `hvnn`
hypothesis of `flux_contDiffOn_Ioo` is supplied for free by paper positivity
(`v ≥ 0`), via `solution_lift_v_nonneg_Ioo`. -/
theorem flux_contDiffOn_Ioo_of_solution
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ContDiffOn ℝ 1 (intervalFlux p (u τ) (v τ)) (Set.Ioo (0:ℝ) 1) :=
  flux_contDiffOn_Ioo hsol hτ (solution_lift_v_nonneg_Ioo hsol hτ)

/-- **(B) flux C¹ regularity on the CLOSED interval `[0,1]`, for a positive
classical solution.**  All three factors of `flux = lift(u)·∂ₓ(lift v)/(1+lift v)^β`
are now `C¹` on the *closed* `[0,1]`:

  * `lift u` is `C²` on `Icc 0 1` (regularity conjunct 7), hence `C¹`;
  * `∂ₓ(lift v) = deriv(lift v)` equals `resolverGradReal p (u τ)` on all of `[0,1]`
    (`solution_lift_v_deriv_eq_resolverGrad_Icc`: interior + endpoint vanishing), and
    `resolverGradReal` is `C¹` on `[0,1]` via the second-derivative cosine majorant
    `∑ |(v̂_k).re|·(kπ)² < ∞` (`resolverGradReal_contDiffOn_Icc`);
  * `(1+lift v)^{-β}` is `C¹` (rpow on the positive base `1+v ≥ 1 > 0`, from `v ≥ 0`).

This is the two-sided-endpoint-derivative input that lets `intervalFluxByParts` be
applied on the closed interval `uIcc 0 1`. -/
theorem flux_contDiffOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ContDiffOn ℝ 1 (intervalFlux p (u τ) (v τ)) (Set.Icc (0:ℝ) 1) := by
  have hvnn : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ intervalDomainLift (v τ) x :=
    solution_lift_v_nonneg_Icc hsol hτ
  -- closed-Icc C² of `lift u` and `lift v` (conjunct 7).
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.1
  have hCv : ContDiffOn ℝ 2 (intervalDomainLift (v τ)) (Set.Icc (0:ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 τ hτ).2.1
  -- `lift u` is `C¹` on `[0,1]`.
  have hu1 : ContDiffOn ℝ 1 (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    hCu.of_le (by norm_num)
  -- `deriv (lift v)` is `C¹` on `[0,1]`: it equals `resolverGradReal p (u τ)` there,
  -- and the latter is `C¹` (second-derivative majorant).
  have hdv1 : ContDiffOn ℝ 1 (deriv (intervalDomainLift (v τ))) (Set.Icc (0:ℝ) 1) := by
    refine (resolverGradReal_contDiffOn_Icc hsol hτ).congr (fun x hx => ?_)
    exact solution_lift_v_deriv_eq_resolverGrad_Icc hsol hτ hx
  -- `(1+lift v)^{-β}` is `C¹` on `[0,1]` (rpow on positives).
  have hbase1 : ContDiffOn ℝ 1 (fun x => 1 + intervalDomainLift (v τ) x)
      (Set.Icc (0:ℝ) 1) := contDiffOn_const.add (hCv.of_le (by norm_num))
  have hne : ∀ x ∈ Set.Icc (0:ℝ) 1, (1 + intervalDomainLift (v τ) x) ≠ 0 := by
    intro x hx; have := hvnn x hx; positivity
  have hq1 : ContDiffOn ℝ 1 (fun x => (1 + intervalDomainLift (v τ) x) ^ (-p.β))
      (Set.Icc (0:ℝ) 1) := hbase1.rpow_const_of_ne hne
  -- assemble: flux = (lift u · deriv(lift v)) · (1+lift v)^{-β} on `[0,1]`.
  have hprod : ContDiffOn ℝ 1
      (fun x => intervalDomainLift (u τ) x * deriv (intervalDomainLift (v τ)) x
        * (1 + intervalDomainLift (v τ) x) ^ (-p.β)) (Set.Icc (0:ℝ) 1) :=
    (hu1.mul hdv1).mul hq1
  refine hprod.congr (fun x hx => ?_)
  have hbase_pos : (0:ℝ) < 1 + intervalDomainLift (v τ) x := by
    have := hvnn x hx; linarith
  unfold intervalFlux
  rw [div_eq_mul_inv, ← Real.rpow_neg hbase_pos.le]

/-! ## (C) The parabolic `u`-energy differential inequality `Eprime ≤ K·E_u`

The Leibniz half (`intervalDomainL2UEnergy_hasDerivAt_of_slabContinuous`) gives the
derivative `Eprime τ = ∫₀¹ intervalDomainUEnergyIntegrandDeriv u₁ u₂ τ y`, which is
`∫₀¹ 2·(lift w τ)·(∂ₜ lift w τ)`.  We bound it by `K·E_u(τ)`.

Substituting the parabolic `u`-PDE (`pde_u`) for `u₁,u₂` and subtracting, at each
interior point `∂ₜ(lift w) = Δ(lift w) − χ₀·∂ₓ(flux₁−flux₂) + (reaction₁−reaction₂)`,
where `Δ = deriv∘deriv∘lift`, `flux = intervalFlux`, `reaction = intervalLogisticSource`.
Then
  * `∫ (lift w)·Δ(lift w) = −∫ (∂ₓ lift w)² ≤ 0`   (`intervalEnergyByParts`, conj. 7);
  * `∫ (lift w)·∂ₓ(flux₁−flux₂) = −∫ (∂ₓ lift w)·(flux₁−flux₂)` (`intervalFluxByParts`),
    Young-absorbed: `|χ₀·∫…| ≤ ½D + K₂·E_u` with `∫(flux₁−flux₂)² ≤ C·E_u`;
  * `|∫ (lift w)·(react₁−react₂)| ≤ K₁·E_u` (`intervalLogisticSource_lipschitz` + Cauchy-Schwarz).

Combine: `½ Eprime ≤ −D + ½D + K₂E_u + K₁E_u ≤ (K₁+K₂)E_u`, so `Eprime ≤ K·E_u`,
`K = 2(K₁+K₂) ≥ 0`.

This subsection proves the *pointwise* PDE substitution and the integral
dissipation identity; the full Young/Lipschitz integral assembly is
`intervalDomainL2U_energy_diffIneq_bound`. -/

/-- The lift of the `u`-difference as an `ℝ → ℝ` function, equal on `[0,1]` to
`lift(u₁ τ) − lift(u₂ τ)`. -/
theorem intervalDomainLift_uDiff_eq
    (u₁ u₂ : ℝ → intervalDomainPoint → ℝ) (τ : ℝ) (y : ℝ) :
    intervalDomainLift (fun x => u₁ τ x - u₂ τ x) y
      = intervalDomainLift (u₁ τ) y - intervalDomainLift (u₂ τ) y := by
  unfold intervalDomainLift
  by_cases hy : y ∈ Set.Icc (0:ℝ) 1
  · simp [hy]
  · simp [hy]

/-- **Pointwise PDE substitution for the interior time derivative of the lifted
`u`-difference.**  At every interior `y ∈ (0,1)`, with `w = u₁ − u₂`,
`deriv (fun r => lift (u₁ r − u₂ r) y) τ
   = (Δ(lift u₁) − Δ(lift u₂))(y)
     − χ₀·(deriv(flux₁) − deriv(flux₂))(y)
     + (react₁ − react₂)(y)`,
where `Δ = deriv∘deriv∘lift`, `fluxᵢ = intervalFlux p (uᵢ τ)(vᵢ τ)`,
`reactᵢ y = intervalDomainLift (uᵢ τ) y · (p.a − p.b·(lift (uᵢ τ) y)^α)`.
Pure unfolding of `intervalDomain`'s `timeDeriv`/`laplacian`/`chemotaxisDiv` through
the `pde_u` identity for `u₁,u₂`. -/
theorem intervalDomainUEnergy_timeDeriv_pde
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) (min T₁ T₂))
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun r => intervalDomainLift (fun x => u₁ r x - u₂ r x) y) τ
      = (deriv (fun z => deriv (intervalDomainLift (u₁ τ)) z) y
          - deriv (fun z => deriv (intervalDomainLift (u₂ τ)) z) y)
        - p.χ₀ * (deriv (intervalFlux p (u₁ τ) (v₁ τ)) y
            - deriv (intervalFlux p (u₂ τ) (v₂ τ)) y)
        + (intervalDomainLift (u₁ τ) y
              * (p.a - p.b * intervalDomainLift (u₁ τ) y ^ p.α)
            - intervalDomainLift (u₂ τ) y
              * (p.a - p.b * intervalDomainLift (u₂ τ) y ^ p.α)) := by
  classical
  have hyIcc : y ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hy
  set x : intervalDomainPoint := ⟨y, hyIcc⟩ with hx
  have hxin : x ∈ intervalDomain.inside := hy
  have hτ₁ : τ ∈ Set.Ioo (0:ℝ) T₁ := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
  have hτ₂ : τ ∈ Set.Ioo (0:ℝ) T₂ := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
  -- the slice deriv equals timeDeriv u₁ - timeDeriv u₂.
  have hslice :
      deriv (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) y) τ
        = intervalDomain.timeDeriv u₁ τ x - intervalDomain.timeDeriv u₂ τ x := by
    have hlift : (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) y)
        = fun r => u₁ r x - u₂ r x := by
      funext r; simp [intervalDomainLift, hyIcc, hx]
    rw [hlift]
    exact (intervalDomain_difference_hasDerivAt_time hsol₁ hsol₂ hy hτ).deriv
  rw [hslice]
  -- pde_u for each solution.
  have hp1 := hsol₁.pde_u hτ₁.1 hτ₁.2 hxin
  have hp2 := hsol₂.pde_u hτ₂.1 hτ₂.2 hxin
  rw [hp1, hp2]
  -- unfold the abstract spatial operators of `intervalDomain`.
  change _ = _
  simp only [intervalDomain, intervalDomainLaplacian, intervalDomainChemotaxisDiv]
  -- `intervalFlux` is definitionally the chemotaxisDiv integrand.
  have hfluxeq : ∀ (u v : intervalDomainPoint → ℝ),
      (fun yy : ℝ => intervalDomainLift u yy * deriv (intervalDomainLift v) yy
        / (1 + intervalDomainLift v yy) ^ p.β)
        = intervalFlux p u v := by
    intro u v; funext yy; rfl
  rw [hfluxeq (u₁ τ) (v₁ τ), hfluxeq (u₂ τ) (v₂ τ)]
  -- lift values at the interior point `x` are the slice values.
  have hu₁ : intervalDomainLift (u₁ τ) y = u₁ τ x := by simp [intervalDomainLift, hyIcc, hx]
  have hu₂ : intervalDomainLift (u₂ τ) y = u₂ τ x := by simp [intervalDomainLift, hyIcc, hx]
  rw [hu₁, hu₂]
  ring

/-! ### Building blocks for the integral assembly -/

/-- **Open-interior dissipation integration-by-parts.**  The closed-interval IBP
`intervalEnergyByParts` over-requires two-sided `HasDerivAt` of `w` at the
endpoints, which the lift (a zero-extension that jumps at `0,1`) does NOT satisfy.
This variant requires only: continuity of `w` and `w'` on the closed `[0,1]`,
interior `HasDerivAt` of `w` (deriv `w'`) and `w'` (deriv `w''`), the Neumann
endpoint VALUES `w' 0 = w' 1 = 0`, and integrability of `w', w''`.  Conclusion
`∫₀¹ w·w'' = −∫₀¹ (w')²`, via Mathlib's
`integral_mul_deriv_eq_deriv_mul_of_hasDerivAt` (interior `HasDerivAt`). -/
theorem intervalEnergyByParts_open
    {w w' w'' : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.uIcc (0 : ℝ) 1))
    (hw'_cont : ContinuousOn w' (Set.uIcc (0 : ℝ) 1))
    (hw : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w (w' x) x)
    (hw' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w' (w'' x) x)
    (hw'int : IntervalIntegrable w' MeasureTheory.volume 0 1)
    (hw''int : IntervalIntegrable w'' MeasureTheory.volume 0 1)
    (hbc0 : w' 0 = 0) (hbc1 : w' 1 = 0) :
    (∫ x in (0 : ℝ)..1, w x * w'' x) = - ∫ x in (0 : ℝ)..1, (w' x) ^ 2 := by
  classical
  have hmm : Set.Ioo (min (0:ℝ) 1) (max 0 1) = Set.Ioo (0:ℝ) 1 := by
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  have hw_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt w (w' x) x := by
    rw [hmm]; exact hw
  have hw'_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt w' (w'' x) x := by
    rw [hmm]; exact hw'
  have hIBP :
      (∫ x in (0:ℝ)..1, w x * w'' x) =
        w 1 * w' 1 - w 0 * w' 0 - ∫ x in (0:ℝ)..1, w' x * w' x :=
    integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hw_cont hw'_cont hw_io hw'_io hw'int hw''int
  rw [hIBP, hbc0, hbc1]
  rw [show (∫ x in (0:ℝ)..1, w' x * w' x) = ∫ x in (0:ℝ)..1, (w' x) ^ 2 from by
    apply integral_congr; intro x _; ring]
  ring

/-- **Continuity of `deriv (lift (u τ))` on the CLOSED `[0,1]`** for a classical
solution.  Interior continuity is from `C²` (conjunct from `.2.2.1`); endpoint
continuity (within `[0,1]`) is the genuine one-sided Neumann limit
`deriv(lift u) → 0` (conjunct 6) glued with the recorded endpoint value
`deriv(lift u) e = 0` (conjunct 7) — both sides agree with the value `0`. -/
theorem solution_deriv_lift_continuousOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (deriv (intervalDomainLift (u τ))) (Set.Icc (0:ℝ) 1) := by
  classical
  have hC1 : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have h6 := (hsol.regularity.2.2.2.1 τ hτ).1
  obtain ⟨htend0, htend1⟩ := h6
  have hbc0 : deriv (intervalDomainLift (u τ)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.2.1
  have hbc1 : deriv (intervalDomainLift (u τ)) 1 = 0 :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.2.2
  -- interior continuity of `deriv` (C² ⇒ `deriv` continuous on the open interior).
  have hint : ContinuousOn (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) :=
    hC1.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  -- now glue continuity at the endpoints.
  intro e he
  rcases eq_or_lt_of_le he.1 with he0 | he0
  · -- e = 0.
    subst he0
    rw [ContinuousWithinAt]
    rw [hbc0, nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0:ℝ) < 1)]
    -- `𝓝[≥] 0 = 𝓝[>] 0 ⊔ pure 0`; tendsto along each.
    have hsplit : 𝓝[Set.Ici (0:ℝ)] 0 = 𝓝[Set.Ioi (0:ℝ)] 0 ⊔ 𝓝[{(0:ℝ)}] 0 := by
      rw [← nhdsWithin_union, Set.Ioi_union_left]
    rw [hsplit, Filter.tendsto_sup]
    refine ⟨htend0, ?_⟩
    rw [nhdsWithin_singleton]
    have := tendsto_pure_nhds (deriv (intervalDomainLift (u τ))) (0:ℝ)
    rwa [hbc0] at this
  · rcases eq_or_lt_of_le he.2 with he1 | he1
    · -- e = 1.
      subst he1
      rw [ContinuousWithinAt]
      rw [hbc1, nhdsWithin_Icc_eq_nhdsLE (by norm_num : (0:ℝ) < 1)]
      have hsplit : 𝓝[Set.Iic (1:ℝ)] 1 = 𝓝[Set.Iio (1:ℝ)] 1 ⊔ 𝓝[{(1:ℝ)}] 1 := by
        rw [← nhdsWithin_union, Set.Iio_union_right]
      rw [hsplit, Filter.tendsto_sup]
      refine ⟨htend1, ?_⟩
      rw [nhdsWithin_singleton]
      have := tendsto_pure_nhds (deriv (intervalDomainLift (u τ))) (1:ℝ)
      rwa [hbc1] at this
    · -- interior.
      have hcw : ContinuousWithinAt (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) e :=
        hint e ⟨he0, he1⟩
      exact hcw.mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds isOpen_Ioo ⟨he0, he1⟩))

/-- Interior `HasDerivAt` of the lift of a `u`-difference (and of its derivative
field) for a classical solution, with the second derivative the abstract Laplacian.
The genuine input is the `C²` interior regularity (`.2.2.1`). -/
theorem lift_hasDerivAt_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (intervalDomainLift (u τ)) (deriv (intervalDomainLift (u τ)) x) x
      ∧ HasDerivAt (deriv (intervalDomainLift (u τ)))
          (deriv (fun z => deriv (intervalDomainLift (u τ)) z) x) x := by
  have hC1 : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have hd1 : DifferentiableAt ℝ (intervalDomainLift (u τ)) x :=
    (hC1.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hx)
  have hC1d : ContDiffOn ℝ 1 (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) :=
    hC1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv (intervalDomainLift (u τ))) x :=
    (hC1d.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hx)
  exact ⟨hd1.hasDerivAt, hd2.hasDerivAt⟩

/-- **Dissipation identity for the `u`-difference.**  With `wL = lift u₁ − lift u₂`,
`dwL = deriv(lift u₁) − deriv(lift u₂)`,
`∫₀¹ wL·(Δ(lift u₁) − Δ(lift u₂)) = − ∫₀¹ (dwL)²`,
where `Δ = deriv∘deriv∘lift`.  Open-interval IBP (`intervalEnergyByParts_open`)
with the Neumann endpoint values `dwL 0 = dwL 1 = 0` (conjunct 7). -/
theorem uDiff_dissipation
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {τ : ℝ} (hτ₁ : τ ∈ Set.Ioo (0 : ℝ) T₁) (hτ₂ : τ ∈ Set.Ioo (0 : ℝ) T₂) :
    (∫ y in (0:ℝ)..1,
        (intervalDomainLift (u₁ τ) y - intervalDomainLift (u₂ τ) y)
          * (deriv (fun z => deriv (intervalDomainLift (u₁ τ)) z) y
              - deriv (fun z => deriv (intervalDomainLift (u₂ τ)) z) y))
      = - ∫ y in (0:ℝ)..1,
          (deriv (intervalDomainLift (u₁ τ)) y - deriv (intervalDomainLift (u₂ τ)) y) ^ 2 := by
  classical
  set wL : ℝ → ℝ := fun y => intervalDomainLift (u₁ τ) y - intervalDomainLift (u₂ τ) y with hwL
  set dwL : ℝ → ℝ := fun y => deriv (intervalDomainLift (u₁ τ)) y
      - deriv (intervalDomainLift (u₂ τ)) y with hdwL
  set ddwL : ℝ → ℝ := fun y => deriv (fun z => deriv (intervalDomainLift (u₁ τ)) z) y
      - deriv (fun z => deriv (intervalDomainLift (u₂ τ)) z) y with hddwL
  -- continuity of `wL` and `dwL` on `[0,1]`.
  have hwLcont : ContinuousOn wL (Set.Icc (0:ℝ) 1) := by
    have h1 : ContinuousOn (intervalDomainLift (u₁ τ)) (Set.Icc (0:ℝ) 1) :=
      ((hsol₁.regularity.2.2.2.2.1 τ hτ₁).1.1).continuousOn
    have h2 : ContinuousOn (intervalDomainLift (u₂ τ)) (Set.Icc (0:ℝ) 1) :=
      ((hsol₂.regularity.2.2.2.2.1 τ hτ₂).1.1).continuousOn
    exact h1.sub h2
  have hdwLcont : ContinuousOn dwL (Set.Icc (0:ℝ) 1) :=
    (solution_deriv_lift_continuousOn_Icc hsol₁ hτ₁).sub
      (solution_deriv_lift_continuousOn_Icc hsol₂ hτ₂)
  -- interior `HasDerivAt wL (dwL x) x` and `HasDerivAt dwL (ddwL x) x`.
  have hwLderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt wL (dwL x) x := by
    intro x hx
    exact ((lift_hasDerivAt_interior hsol₁ hτ₁ hx).1).sub
      ((lift_hasDerivAt_interior hsol₂ hτ₂ hx).1)
  have hdwLderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt dwL (ddwL x) x := by
    intro x hx
    exact ((lift_hasDerivAt_interior hsol₁ hτ₁ hx).2).sub
      ((lift_hasDerivAt_interior hsol₂ hτ₂ hx).2)
  -- endpoint vanishing of `dwL`.
  have hbc0 : dwL 0 = 0 := by
    change deriv (intervalDomainLift (u₁ τ)) 0 - deriv (intervalDomainLift (u₂ τ)) 0 = 0
    rw [(hsol₁.regularity.2.2.2.2.1 τ hτ₁).1.2.1,
      (hsol₂.regularity.2.2.2.2.1 τ hτ₂).1.2.1, sub_zero]
  have hbc1 : dwL 1 = 0 := by
    change deriv (intervalDomainLift (u₁ τ)) 1 - deriv (intervalDomainLift (u₂ τ)) 1 = 0
    rw [(hsol₁.regularity.2.2.2.2.1 τ hτ₁).1.2.2,
      (hsol₂.regularity.2.2.2.2.1 τ hτ₂).1.2.2, sub_zero]
  -- integrability of `dwL` and `ddwL` (continuous on `[0,1]`).
  have hdwLint : IntervalIntegrable dwL volume 0 1 := by
    have : ContinuousOn dwL (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hdwLcont
    exact this.intervalIntegrable
  -- integrability of `ddwL`: it agrees on the interior with the closed-`Icc`
  -- second derivative `derivWithin (derivWithin (lift u) Icc) Icc`, which is
  -- continuous on the compact `[0,1]` (closed-`Icc` `C²`), hence integrable; the
  -- two endpoints are null, so interval-integrability transports.
  set ddIcc : ℝ → ℝ := fun y =>
      derivWithin (derivWithin (intervalDomainLift (u₁ τ)) (Set.Icc (0:ℝ) 1)) (Set.Icc (0:ℝ) 1) y
        - derivWithin (derivWithin (intervalDomainLift (u₂ τ)) (Set.Icc (0:ℝ) 1))
            (Set.Icc (0:ℝ) 1) y with hddIcc
  have hddIccCont : ContinuousOn ddIcc (Set.Icc (0:ℝ) 1) := by
    have hcont : ∀ (u : ℝ → intervalDomainPoint → ℝ) {Tj : ℝ} {vj : ℝ → intervalDomainPoint → ℝ},
        IsPaper2ClassicalSolution intervalDomain p Tj u vj → τ ∈ Set.Ioo (0:ℝ) Tj →
        ContinuousOn (derivWithin (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1))
          (Set.Icc (0:ℝ) 1)) (Set.Icc (0:ℝ) 1) := by
      intro u Tj vj hsolj htj
      have hC : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
        (hsolj.regularity.2.2.2.2.1 τ htj).1.1
      have huniq : UniqueDiffOn ℝ (Set.Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
      have hd1 : ContDiffOn ℝ 1 (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1))
          (Set.Icc (0:ℝ) 1) := hC.derivWithin huniq (by norm_num)
      exact hd1.continuousOn_derivWithin huniq (by norm_num)
    exact (hcont u₁ hsol₁ hτ₁).sub (hcont u₂ hsol₂ hτ₂)
  have hddIccInt : IntervalIntegrable ddIcc volume 0 1 := by
    have : ContinuousOn ddIcc (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hddIccCont
    exact this.intervalIntegrable
  -- `ddwL = ddIcc` on the open interior (deriv = derivWithin on the open set).
  have hddeq : Set.EqOn ddwL ddIcc (Set.Ioo (0:ℝ) 1) := by
    intro y hy
    have hcong : ∀ (u : ℝ → intervalDomainPoint → ℝ) {Tj : ℝ}
        {vj : ℝ → intervalDomainPoint → ℝ},
        IsPaper2ClassicalSolution intervalDomain p Tj u vj → τ ∈ Set.Ioo (0:ℝ) Tj →
        deriv (fun z => deriv (intervalDomainLift (u τ)) z) y
          = derivWithin (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1))
              (Set.Icc (0:ℝ) 1) y := by
      intro u Tj vj hsolj htj
      have hC : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
        (hsolj.regularity.1 τ htj).1
      have hCc : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
        (hsolj.regularity.2.2.2.2.1 τ htj).1.1
      have huniq : UniqueDiffOn ℝ (Set.Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
      -- inner: deriv (lift u) y = derivWithin (lift u) Icc y on the interior.
      have hinner : ∀ z ∈ Set.Ioo (0:ℝ) 1,
          deriv (intervalDomainLift (u τ)) z
            = derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) z := by
        intro z hz
        have hd : DifferentiableAt ℝ (intervalDomainLift (u τ)) z :=
          (hC.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hz)
        rw [hd.derivWithin (huniq.uniqueDiffWithinAt (Set.Ioo_subset_Icc_self hz))]
      -- outer: deriv of the (equal-on-interior) functions at the interior point `y`.
      have hO : deriv (fun z => deriv (intervalDomainLift (u τ)) z) y
          = deriv (fun z => derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) z) y := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with z hz using hinner z hz
      rw [hO]
      -- finally deriv = derivWithin Icc for the (C¹) function `derivWithin (lift u) Icc`.
      have hd1 : ContDiffOn ℝ 1 (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1))
          (Set.Icc (0:ℝ) 1) := hCc.derivWithin huniq (by norm_num)
      have hdd : DifferentiableAt ℝ (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1)) y :=
        (hd1.differentiableOn (by norm_num)).differentiableAt
          (mem_nhds_iff.2 ⟨Set.Ioo (0:ℝ) 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, hy⟩)
      rw [hdd.derivWithin (huniq.uniqueDiffWithinAt (Set.Ioo_subset_Icc_self hy))]
    change deriv (fun z => deriv (intervalDomainLift (u₁ τ)) z) y
        - deriv (fun z => deriv (intervalDomainLift (u₂ τ)) z) y
      = derivWithin (derivWithin (intervalDomainLift (u₁ τ)) (Set.Icc (0:ℝ) 1))
            (Set.Icc (0:ℝ) 1) y
        - derivWithin (derivWithin (intervalDomainLift (u₂ τ)) (Set.Icc (0:ℝ) 1))
            (Set.Icc (0:ℝ) 1) y
    rw [hcong u₁ hsol₁ hτ₁, hcong u₂ hsol₂ hτ₂]
  have hddwLint : IntervalIntegrable ddwL volume 0 1 := by
    refine hddIccInt.congr_ae ?_
    -- `ddIcc = ddwL` a.e. on `Ι 0 1 = Ioc 0 1`: they agree on `Ioo 0 1`, and `{1}` is null.
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    have hnull : volume ({(1:ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨hyIoc, hne⟩ := hy
    simp only [Set.mem_singleton_iff]
    by_contra hy1
    exact hne ((hddeq ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩).symm)
  -- IBP.
  have hibp := intervalEnergyByParts_open
    (w := wL) (w' := dwL) (w'' := ddwL)
    (by rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hwLcont)
    (by rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hdwLcont)
    hwLderiv hdwLderiv hdwLint hddwLint hbc0 hbc1
  exact hibp

/-- **Open-interior flux integration-by-parts** (the chemotaxis cousin of
`intervalEnergyByParts_open`).  Requires only continuity of `φ, F` on `[0,1]`,
interior `HasDerivAt`, integrability, and the flux endpoint vanishing
`F 0 = F 1 = 0`.  `∫₀¹ φ·F' = − ∫₀¹ φ'·F`. -/
theorem intervalFluxByParts_open
    {φ φ' F F' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.uIcc (0 : ℝ) 1))
    (hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1))
    (hφ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hF : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hφ'int : IntervalIntegrable φ' MeasureTheory.volume 0 1)
    (hF'int : IntervalIntegrable F' MeasureTheory.volume 0 1)
    (hbc0 : F 0 = 0) (hbc1 : F 1 = 0) :
    (∫ x in (0 : ℝ)..1, φ x * F' x) = - ∫ x in (0 : ℝ)..1, φ' x * F x := by
  classical
  have hmm : Set.Ioo (min (0:ℝ) 1) (max 0 1) = Set.Ioo (0:ℝ) 1 := by
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  have hφ_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt φ (φ' x) x := by
    rw [hmm]; exact hφ
  have hF_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt F (F' x) x := by
    rw [hmm]; exact hF
  have hIBP :
      (∫ x in (0:ℝ)..1, φ x * F' x) =
        φ 1 * F 1 - φ 0 * F 0 - ∫ x in (0:ℝ)..1, φ' x * F x :=
    integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hφ_cont hF_cont hφ_io hF_io hφ'int hF'int
  rw [hIBP, hbc0, hbc1]; ring

/-- Interval-integrability of `deriv (intervalFlux p (u τ)(v τ))` over `[0,1]`:
the flux is `C¹` on the closed `[0,1]` (`flux_contDiffOn_Icc`), so `derivWithin …
Icc` is continuous on the compact `[0,1]` (integrable), and `deriv = derivWithin`
on the open interior (the two null endpoints don't affect integrability). -/
theorem solution_deriv_flux_intervalIntegrable
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    IntervalIntegrable (deriv (intervalFlux p (u τ) (v τ))) volume 0 1 := by
  classical
  set f : ℝ → ℝ := intervalFlux p (u τ) (v τ) with hfdef
  have hC1c : ContDiffOn ℝ 1 f (Set.Icc (0:ℝ) 1) := flux_contDiffOn_Icc hsol hτ
  have hC1o : ContDiffOn ℝ 1 f (Set.Ioo (0:ℝ) 1) := flux_contDiffOn_Ioo_of_solution hsol hτ
  have huniq : UniqueDiffOn ℝ (Set.Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  -- continuous closed-Icc derivative.
  have hdWcont : ContinuousOn (derivWithin f (Set.Icc (0:ℝ) 1)) (Set.Icc (0:ℝ) 1) :=
    hC1c.continuousOn_derivWithin huniq (by norm_num)
  have hdWint : IntervalIntegrable (derivWithin f (Set.Icc (0:ℝ) 1)) volume 0 1 := by
    have : ContinuousOn (derivWithin f (Set.Icc (0:ℝ) 1)) (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hdWcont
    exact this.intervalIntegrable
  -- `deriv f = derivWithin f Icc` on the open interior.
  have heq : Set.EqOn (deriv f) (derivWithin f (Set.Icc (0:ℝ) 1)) (Set.Ioo (0:ℝ) 1) := by
    intro z hz
    have hd : DifferentiableAt ℝ f z :=
      (hC1o.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hz)
    rw [hd.derivWithin (huniq.uniqueDiffWithinAt (Set.Ioo_subset_Icc_self hz))]
  refine hdWint.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1:ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  exact hne ((heq ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩).symm)

/-- **Chemotaxis IBP for the `u`-difference.**  With `wL = lift u₁ − lift u₂`,
`dwL = deriv(lift u₁) − deriv(lift u₂)`,
`∫₀¹ wL·(∂ₓflux₁ − ∂ₓflux₂) = − ∫₀¹ dwL·(flux₁ − flux₂)`,
where `∂ₓfluxᵢ = deriv (intervalFlux p (uᵢ τ)(vᵢ τ))`.  Open-interior flux IBP with
the flux endpoint vanishing (`flux_endpoint_zero`) and `C¹` flux (`flux_contDiffOn_Icc`). -/
theorem uDiff_chemotaxis_ibp
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {τ : ℝ} (hτ₁ : τ ∈ Set.Ioo (0 : ℝ) T₁) (hτ₂ : τ ∈ Set.Ioo (0 : ℝ) T₂) :
    (∫ y in (0:ℝ)..1,
        (intervalDomainLift (u₁ τ) y - intervalDomainLift (u₂ τ) y)
          * (deriv (intervalFlux p (u₁ τ) (v₁ τ)) y
              - deriv (intervalFlux p (u₂ τ) (v₂ τ)) y))
      = - ∫ y in (0:ℝ)..1,
          (deriv (intervalDomainLift (u₁ τ)) y - deriv (intervalDomainLift (u₂ τ)) y)
            * (intervalFlux p (u₁ τ) (v₁ τ) y - intervalFlux p (u₂ τ) (v₂ τ) y) := by
  classical
  set wL : ℝ → ℝ := fun y => intervalDomainLift (u₁ τ) y - intervalDomainLift (u₂ τ) y with hwL
  set dwL : ℝ → ℝ := fun y => deriv (intervalDomainLift (u₁ τ)) y
      - deriv (intervalDomainLift (u₂ τ)) y with hdwL
  set F : ℝ → ℝ := fun y => intervalFlux p (u₁ τ) (v₁ τ) y - intervalFlux p (u₂ τ) (v₂ τ) y with hF
  set F' : ℝ → ℝ := fun y => deriv (intervalFlux p (u₁ τ) (v₁ τ)) y
      - deriv (intervalFlux p (u₂ τ) (v₂ τ)) y with hF'
  -- flux `C¹` on closed `[0,1]`.
  have hfC1 : ContDiffOn ℝ 1 (intervalFlux p (u₁ τ) (v₁ τ)) (Set.Icc (0:ℝ) 1) :=
    flux_contDiffOn_Icc hsol₁ hτ₁
  have hfC2 : ContDiffOn ℝ 1 (intervalFlux p (u₂ τ) (v₂ τ)) (Set.Icc (0:ℝ) 1) :=
    flux_contDiffOn_Icc hsol₂ hτ₂
  -- continuity of `wL` on `[0,1]`.
  have hwLcont : ContinuousOn wL (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (((hsol₁.regularity.2.2.2.2.1 τ hτ₁).1.1).continuousOn).sub
      (((hsol₂.regularity.2.2.2.2.1 τ hτ₂).1.1).continuousOn)
  -- continuity of `F` on `[0,1]`.
  have hFcont : ContinuousOn F (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (hfC1.continuousOn).sub (hfC2.continuousOn)
  -- interior `HasDerivAt wL (dwL x) x`.
  have hwLderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt wL (dwL x) x := by
    intro x hx
    exact ((lift_hasDerivAt_interior hsol₁ hτ₁ hx).1).sub
      ((lift_hasDerivAt_interior hsol₂ hτ₂ hx).1)
  -- interior `HasDerivAt F (F' x) x` (flux C¹ on interior).
  have hFderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt F (F' x) x := by
    intro x hx
    have hf1 : HasDerivAt (intervalFlux p (u₁ τ) (v₁ τ))
        (deriv (intervalFlux p (u₁ τ) (v₁ τ)) x) x := by
      have hd : DifferentiableAt ℝ (intervalFlux p (u₁ τ) (v₁ τ)) x :=
        ((flux_contDiffOn_Ioo_of_solution hsol₁ hτ₁).differentiableOn
          (by norm_num)).differentiableAt
          (IsOpen.mem_nhds isOpen_Ioo hx)
      exact hd.hasDerivAt
    have hf2 : HasDerivAt (intervalFlux p (u₂ τ) (v₂ τ))
        (deriv (intervalFlux p (u₂ τ) (v₂ τ)) x) x := by
      have hd : DifferentiableAt ℝ (intervalFlux p (u₂ τ) (v₂ τ)) x :=
        ((flux_contDiffOn_Ioo_of_solution hsol₂ hτ₂).differentiableOn
          (by norm_num)).differentiableAt
          (IsOpen.mem_nhds isOpen_Ioo hx)
      exact hd.hasDerivAt
    exact hf1.sub hf2
  -- integrability of `dwL` (continuous on `[0,1]`).
  have hdwLint : IntervalIntegrable dwL volume 0 1 := by
    have : ContinuousOn dwL (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact (solution_deriv_lift_continuousOn_Icc hsol₁ hτ₁).sub
        (solution_deriv_lift_continuousOn_Icc hsol₂ hτ₂)
    exact this.intervalIntegrable
  -- integrability of `F'` (difference of two integrable flux-derivatives).
  have hF'int : IntervalIntegrable F' volume 0 1 :=
    (solution_deriv_flux_intervalIntegrable hsol₁ hτ₁).sub
      (solution_deriv_flux_intervalIntegrable hsol₂ hτ₂)
  -- endpoint vanishing of `F`.
  have hbc0 : F 0 = 0 := by
    change intervalFlux p (u₁ τ) (v₁ τ) 0 - intervalFlux p (u₂ τ) (v₂ τ) 0 = 0
    rw [(flux_endpoint_zero hsol₁ hτ₁).1, (flux_endpoint_zero hsol₂ hτ₂).1, sub_zero]
  have hbc1 : F 1 = 0 := by
    change intervalFlux p (u₁ τ) (v₁ τ) 1 - intervalFlux p (u₂ τ) (v₂ τ) 1 = 0
    rw [(flux_endpoint_zero hsol₁ hτ₁).2, (flux_endpoint_zero hsol₂ hτ₂).2, sub_zero]
  exact intervalFluxByParts_open hwLcont hFcont hwLderiv hFderiv hdwLint hF'int hbc0 hbc1

/-- Interval-integrability of `deriv (deriv (lift (u τ)))` over `[0,1]` (closed-`Icc`
`C²` ⇒ `derivWithin²` continuous; `deriv² = derivWithin²` on the interior). -/
theorem solution_lap_lift_intervalIntegrable
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    IntervalIntegrable
      (fun y => deriv (fun z => deriv (intervalDomainLift (u τ)) z) y) volume 0 1 := by
  classical
  have hCc : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.1
  have hCo : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have huniq : UniqueDiffOn ℝ (Set.Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set ddIcc : ℝ → ℝ := derivWithin (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1))
    (Set.Icc (0:ℝ) 1) with hddIcc
  have hd1 : ContDiffOn ℝ 1 (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1))
      (Set.Icc (0:ℝ) 1) := hCc.derivWithin huniq (by norm_num)
  have hddIccCont : ContinuousOn ddIcc (Set.Icc (0:ℝ) 1) :=
    hd1.continuousOn_derivWithin huniq (by norm_num)
  have hddIccInt : IntervalIntegrable ddIcc volume 0 1 := by
    have : ContinuousOn ddIcc (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hddIccCont
    exact this.intervalIntegrable
  have heq : Set.EqOn (fun y => deriv (fun z => deriv (intervalDomainLift (u τ)) z) y)
      ddIcc (Set.Ioo (0:ℝ) 1) := by
    intro y hy
    have hinner : ∀ z ∈ Set.Ioo (0:ℝ) 1,
        deriv (intervalDomainLift (u τ)) z
          = derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) z := by
      intro z hz
      have hd : DifferentiableAt ℝ (intervalDomainLift (u τ)) z :=
        (hCo.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hz)
      rw [hd.derivWithin (huniq.uniqueDiffWithinAt (Set.Ioo_subset_Icc_self hz))]
    have hO : deriv (fun z => deriv (intervalDomainLift (u τ)) z) y
        = deriv (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1)) y := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with z hz using hinner z hz
    have hdd : DifferentiableAt ℝ (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1)) y :=
      (hd1.differentiableOn (by norm_num)).differentiableAt
        (mem_nhds_iff.2 ⟨Set.Ioo (0:ℝ) 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, hy⟩)
    change deriv (fun z => deriv (intervalDomainLift (u τ)) z) y = ddIcc y
    rw [hO, hddIcc, hdd.derivWithin (huniq.uniqueDiffWithinAt (Set.Ioo_subset_Icc_self hy))]
  refine hddIccInt.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1:ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  exact hne ((heq ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩).symm)

/-! ### The main parabolic energy differential inequality `Eprime ≤ K·E_u` -/

/-! ### Closed-slab joint continuity of the `u`-energy integrand time-derivative

For GENERAL positive classical solutions (not merely time-constant), the integrand
time-derivative field `(s,y) ↦ 2·(lift(u₁s−u₂s)y)·∂ₛ(lift(u₁s−u₂s)y)` is jointly
continuous on a closed slab `Icc(τ−δ,τ+δ) ×ˢ Icc 0 1 ⊆ Ioo 0 (min T₁ T₂) ×ˢ Icc 0 1`,
from regularity conjuncts (8) (`∂ₜ`-field continuity) and (9) (solution-field
continuity), once `∂ₛ` of the difference is rewritten as the difference of the two
`∂ₛ` fields (valid on the open-time interior, where both slices are differentiable). -/
theorem intervalDomainUEnergyIntegrandDeriv_continuousOn_closedSlab
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {τ δ : ℝ} (hδ : 0 < δ)
    (hslab : Set.Icc (τ - δ) (τ + δ) ⊆ Set.Ioo (0 : ℝ) (min T₁ T₂)) :
    ContinuousOn
      (Function.uncurry (intervalDomainUEnergyIntegrandDeriv u₁ u₂))
      (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  have _ := hδ
  classical
  -- conjunct (9): joint continuity of the solution fields on `Ioo 0 Tⱼ ×ˢ Icc 0 1`.
  have hfield₁ := (hsol₁.regularity.2.2.2.2.2.2).1
  have hfield₂ := (hsol₂.regularity.2.2.2.2.2.2).1
  -- conjunct (8): joint continuity of the `∂ₜ` fields on `Ioo 0 Tⱼ ×ˢ Icc 0 1`.
  have hdt₁ := (hsol₁.regularity.2.2.2.2.2.1).1
  have hdt₂ := (hsol₂.regularity.2.2.2.2.2.1).1
  -- the slab is `⊆ Ioo 0 Tⱼ ×ˢ Icc 0 1` for each `j`.
  have hsub₁ : Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1
      ⊆ Set.Ioo (0:ℝ) T₁ ×ˢ Set.Icc (0:ℝ) 1 := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨⟨(hslab hs).1, lt_of_lt_of_le (hslab hs).2 (min_le_left _ _)⟩, hy⟩
  have hsub₂ : Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1
      ⊆ Set.Ioo (0:ℝ) T₂ ×ˢ Set.Icc (0:ℝ) 1 := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨⟨(hslab hs).1, lt_of_lt_of_le (hslab hs).2 (min_le_right _ _)⟩, hy⟩
  -- continuity of the solution field difference factor `A(s,y) = lift(u₁s−u₂s)y`.
  have hA : ContinuousOn (fun q : ℝ × ℝ =>
      intervalDomainLift (fun x => u₁ q.1 x - u₂ q.1 x) q.2)
      (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => intervalDomainLift (u₁ q.1) q.2)
        (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := hfield₁.mono hsub₁
    have h2 : ContinuousOn (fun q : ℝ × ℝ => intervalDomainLift (u₂ q.1) q.2)
        (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := hfield₂.mono hsub₂
    refine (h1.sub h2).congr (fun q hq => ?_)
    exact intervalDomainLift_uDiff_eq u₁ u₂ q.1 q.2
  -- continuity of the `∂ₛ` difference factor `B(s,y) = ∂ₛ(lift(u₁s−u₂s)y)`.
  have hB : ContinuousOn (fun q : ℝ × ℝ =>
      deriv (fun r => intervalDomainLift (fun x => u₁ r x - u₂ r x) q.2) q.1)
      (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ =>
        deriv (fun r => intervalDomainLift (u₁ r) q.2) q.1)
        (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := hdt₁.mono hsub₁
    have h2 : ContinuousOn (fun q : ℝ × ℝ =>
        deriv (fun r => intervalDomainLift (u₂ r) q.2) q.1)
        (Set.Icc (τ - δ) (τ + δ) ×ˢ Set.Icc (0:ℝ) 1) := hdt₂.mono hsub₂
    refine (h1.sub h2).congr (fun q hq => ?_)
    obtain ⟨hs, hy⟩ := hq
    -- `∂ₛ(lift(u₁−u₂)y) = ∂ₛ lift(u₁)y − ∂ₛ lift(u₂)y` at interior times.
    have hsIoo₁ : q.1 ∈ Set.Ioo (0:ℝ) T₁ := (hsub₁ ⟨hs, hy⟩).1
    have hsIoo₂ : q.1 ∈ Set.Ioo (0:ℝ) T₂ := (hsub₂ ⟨hs, hy⟩).1
    by_cases hyIcc : q.2 ∈ Set.Icc (0:ℝ) 1
    · set x : intervalDomainPoint := ⟨q.2, hyIcc⟩ with hx
      have heq : (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) q.2)
          = fun r => u₁ r x - u₂ r x := by
        funext r; simp [intervalDomainLift, hyIcc, hx]
      have heq1 : (fun r => intervalDomainLift (u₁ r) q.2) = fun r => u₁ r x := by
        funext r; simp [intervalDomainLift, hyIcc, hx]
      have heq2 : (fun r => intervalDomainLift (u₂ r) q.2) = fun r => u₂ r x := by
        funext r; simp [intervalDomainLift, hyIcc, hx]
      -- differentiability of the time slices at `x`: conjunct (4) is now
      -- UNCONDITIONAL in `x` (closed-domain time `C¹`), so it covers the open
      -- interior AND the two Neumann endpoints `{0,1}` directly — no separate
      -- boundary hypothesis is needed.
      have hdd : DifferentiableAt ℝ (fun r => u₁ r x) q.1
          ∧ DifferentiableAt ℝ (fun r => u₂ r x) q.1 :=
        ⟨(hsol₁.regularity.2.1 x q.1 hsIoo₁).1.1,
          (hsol₂.regularity.2.1 x q.1 hsIoo₂).1.1⟩
      -- the slices, as functions of `r`, are `u₁ · x − u₂ · x` etc; use `HasDerivAt`.
      have hH1 : HasDerivAt (fun r => intervalDomainLift (u₁ r) q.2)
          (deriv (fun r => u₁ r x) q.1) q.1 := by
        rw [heq1]; exact hdd.1.hasDerivAt
      have hH2 : HasDerivAt (fun r => intervalDomainLift (u₂ r) q.2)
          (deriv (fun r => u₂ r x) q.1) q.1 := by
        rw [heq2]; exact hdd.2.hasDerivAt
      have hHd : HasDerivAt (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) q.2)
          (deriv (fun r => u₁ r x) q.1 - deriv (fun r => u₂ r x) q.1) q.1 := by
        rw [heq]; exact (hdd.1.hasDerivAt).sub (hdd.2.hasDerivAt)
      change deriv (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) q.2) q.1
        = deriv (fun r => intervalDomainLift (u₁ r) q.2) q.1
          - deriv (fun r => intervalDomainLift (u₂ r) q.2) q.1
      rw [hHd.deriv, hH1.deriv, hH2.deriv]
    · -- `y ∉ [0,1]`: every lift is `0`, so all three derivatives are `0`.
      have hz : ∀ (u : ℝ → intervalDomainPoint → ℝ),
          (fun r => intervalDomainLift (u r) q.2) = fun _ => (0:ℝ) := by
        intro u; funext r; simp [intervalDomainLift, hyIcc]
      have hzd : (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) q.2)
          = fun _ => (0:ℝ) := by funext r; simp [intervalDomainLift, hyIcc]
      change deriv (fun r => intervalDomainLift (fun z => u₁ r z - u₂ r z) q.2) q.1
        = deriv (fun r => intervalDomainLift (u₁ r) q.2) q.1
          - deriv (fun r => intervalDomainLift (u₂ r) q.2) q.1
      rw [hzd, hz u₁, hz u₂]; simp
  -- the integrand-deriv is `2·A·B`.
  have hform : Function.uncurry (intervalDomainUEnergyIntegrandDeriv u₁ u₂)
      = fun q : ℝ × ℝ => 2 * (intervalDomainLift (fun x => u₁ q.1 x - u₂ q.1 x) q.2)
          * deriv (fun r => intervalDomainLift (fun x => u₁ r x - u₂ r x) q.2) q.1 := by
    funext q; obtain ⟨s, y⟩ := q; rfl
  rw [hform]
  exact (continuousOn_const.mul hA).mul hB

end

end Chemotaxis.Paper2
