/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# First contact time for a continuous function on a space-time strip

If `F` is continuous on `(0,T) × [0,d]` and positive for small times, and `F`
is nonpositive somewhere, then there is a first time at which `F` vanishes.
Up to and including that time `F` is nonnegative.
-/

open Set Filter Topology

namespace ShenWork.SlowChemotaxis

/-- Let `F` be continuous on `(0,T) × [0,d]`, positive for times below `δ`, and nonpositive
at some point with time `t₁`.  Then there are a time `t ≤ t₁` and a point `x` with
`F t x = 0`, and `F` is nonnegative at all times up to and including `t`. -/
theorem exists_first_contact {F : ℝ → ℝ → ℝ} {T d δ t₁ x₁ : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ioo 0 T ×ˢ Icc 0 d))
    (hδ : 0 < δ)
    (hpos : ∀ t, 0 < t → t < δ → t < T → ∀ x ∈ Icc 0 d, 0 < F t x)
    (ht₁ : t₁ ∈ Ioo 0 T) (hx₁ : x₁ ∈ Icc 0 d) (hneg : F t₁ x₁ ≤ 0) :
    ∃ t ∈ Ioc 0 t₁, ∃ x ∈ Icc 0 d, F t x = 0 ∧
      ∀ s ∈ Ioc 0 t, ∀ y ∈ Icc 0 d, 0 ≤ F s y := by
  have hδt₁ : δ ≤ t₁ := by
    by_contra h
    exact absurd (hpos t₁ ht₁.1 (not_le.mp h) ht₁.2 x₁ hx₁) (not_lt.mpr hneg)
  set S : Set (ℝ × ℝ) := Icc (δ / 2) t₁ ×ˢ Icc 0 d with hS
  have hScompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSsub : S ⊆ Ioo 0 T ×ˢ Icc 0 d := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨(half_pos hδ).trans_le ht.1, ht.2.trans_lt ht₁.2⟩, hx⟩
  have hKclosed : IsClosed (S ∩ Function.uncurry F ⁻¹' Iic 0) :=
    (hF.mono hSsub).preimage_isClosed_of_isClosed hScompact.isClosed isClosed_Iic
  have hKcompact : IsCompact (S ∩ Function.uncurry F ⁻¹' Iic 0) :=
    hScompact.of_isClosed_subset hKclosed inter_subset_left
  have hKne : (S ∩ Function.uncurry F ⁻¹' Iic 0).Nonempty :=
    ⟨(t₁, x₁), ⟨⟨(half_le_self hδ.le).trans hδt₁, le_rfl⟩, hx₁⟩, hneg⟩
  obtain ⟨⟨t, x⟩, ⟨⟨ht, hx⟩, hFle⟩, hmin⟩ :=
    hKcompact.exists_isMinOn hKne continuous_fst.continuousOn
  have hFle' : F t x ≤ 0 := hFle
  have ht0 : 0 < t := (half_pos hδ).trans_le ht.1
  have htT : t < T := ht.2.trans_lt ht₁.2
  have hδt : δ ≤ t := by
    by_contra h
    exact absurd (hpos t ht0 (not_le.mp h) htT x hx) (not_lt.mpr hFle')
  have hbefore : ∀ s, 0 < s → s < t → ∀ y ∈ Icc 0 d, 0 < F s y := by
    intro s hs0 hst y hy
    by_contra h
    rcases lt_or_ge s δ with hsδ | hsδ
    · exact h (hpos s hs0 hsδ (hst.trans htT) y hy)
    · have hmem : (s, y) ∈ S ∩ Function.uncurry F ⁻¹' Iic 0 :=
        ⟨⟨⟨(half_le_self hδ.le).trans hsδ, hst.le.trans ht.2⟩, hy⟩, not_lt.mp h⟩
      have : t ≤ s := hmin hmem
      exact absurd hst (not_lt.mpr this)
  have hat : ∀ y ∈ Icc 0 d, 0 ≤ F t y := by
    intro y hy
    have hcont : ContinuousOn (fun s : ℝ => F s y) (Ioo 0 T) :=
      hF.comp (by fun_prop : Continuous fun s : ℝ => (s, y)).continuousOn
        (fun s hs => ⟨hs, hy⟩)
    have hlim : Tendsto (fun s : ℝ => F s y) (𝓝[<] t) (𝓝 (F t y)) :=
      ((hcont.continuousAt (Ioo_mem_nhds ht0 htT)).tendsto).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
    exact (hbefore s hs.1 hs.2 y hy).le
  refine ⟨t, ⟨ht0, ht.2⟩, x, hx, le_antisymm hFle' (hat x hx), ?_⟩
  intro s hs y hy
  rcases hs.2.lt_or_eq with hst | rfl
  · exact (hbefore s hs.1 hst y hy).le
  · exact hat y hy

end ShenWork.SlowChemotaxis

#print axioms ShenWork.SlowChemotaxis.exists_first_contact
