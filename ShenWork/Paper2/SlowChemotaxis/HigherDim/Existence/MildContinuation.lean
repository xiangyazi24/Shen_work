import ShenWork.Paper2.SlowChemotaxis.HigherDim.Existence.MildSolution

/-!
# Restart, coherent union, and the maximal mild horizon

M01--M03. Maximality is constructed in the positive mild class.
The coherent union has an explicit choice definition; uniqueness makes
all choices agree on their common nonnegative time intervals.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ShenWork.HigherDim.Existence

variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

/-- Translation of a Banach-valued trajectory in time. -/
def timeShift (s : ℝ) (U : ℝ → KFun Ω) : ℝ → KFun Ω :=
  fun t => U (s + t)

/-- Splice a restarted trajectory after a cut lying strictly inside the overlap. -/
def spliceAt (s r : ℝ) (U V : ℝ → KFun Ω) : ℝ → KFun Ω :=
  fun t => if t ≤ r then U t else V (t - s)

/-- Restriction to a shorter positive horizon preserves the strong mild class. -/
theorem mild_mono (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (_hS : 0 < S) (hST : S ≤ T) (hU : IsMildSolution H P T f U) :
    IsMildSolution H P S f U := by
  have hco : Ico (0 : ℝ) S ⊆ Ico 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_le hST⟩
  have hoo : Ioo (0 : ℝ) S ⊆ Ioo 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_le hST⟩
  exact
    { initial := hU.initial
      continuous := hU.continuous.mono hco
      positive := fun t ht => hU.positive t (hco ht)
      c1 := fun t ht => hU.c1 t (hoo ht)
      c1_continuous := fun t ht =>
        (hU.c1_continuous t (hoo ht)).mono_left (nhdsWithin_mono t hoo)
      weighted := fun b hb hbS => hU.weighted b hb (hbS.trans_le hST)
      mild := fun t ht => hU.mild t (hco ht) }

/-- Positive prefixes, including their right endpoints, have continuous forcing. -/
private theorem mct_forcing_prefix_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hbT : b < T) :
    ContinuousOn (fun t => nonlinearForcing H P (U t)) (Ioc 0 b) := by
  apply continuousOn_of_locally_continuousOn
  intro t ht
  have ht0 : 0 < t := ht.1
  have htb : t ≤ b := ht.2
  have hhalf : 0 < t / 2 := by linarith
  have hhalf' : t / 2 < t := by linarith
  refine ⟨Ioi (t / 2), isOpen_Ioi, hhalf', ?_⟩
  apply (mild_forcing_continuous hn hΩ H P hU hhalf (by linarith) hbT).mono
  intro s hs
  exact ⟨hs.2.le, hs.1.2⟩

/-- M01: the exact Duhamel identity after a restart, before any use of classicality. -/
theorem mild_restart_identity
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T s : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (_hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T) :
    ∀ t ∈ Ico 0 (T - s),
      U (s + t) = H.op t (U s) +
        ∫ r in Ioc 0 t,
          H.op (t - r) (nonlinearForcing H P (U (s + r))) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hz | hp
  · subst t
    simp [H.spec.zero]
  · have hstT : s + t < T := by linarith only [ht.2]
    have hst : 0 < s + t := add_pos_of_nonneg_of_pos hs.1 hp
    let F : ℝ → KFun Ω := fun a => nonlinearForcing H P (U a)
    have hFc : ContinuousOn F (Ioc 0 (s + t)) :=
      mct_forcing_prefix_continuous hn hΩ H P hU hstT
    obtain ⟨A, B, hA, hB, hF⟩ :=
      mild_prefix_forcing_bound hn hΩ H P hU hst hstT
    have hEq : U (s + t) = evolutionFrom H 0 f F (s + t) := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using
        hU.mild (s + t) ⟨hst.le, hstT⟩
    have hEqS : U s = evolutionFrom H 0 f F s := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild s hs
    have hrestart := evolution_restart (a := s) (t := s + t) H hst hA hB
      hFc hF hs.1 (by linarith only [hp]) le_rfl f
    rw [← hEq, ← hEqS] at hrestart
    let G : ℝ → KFun Ω := fun a => H.op (s + t - a) (F a)
    have htrans : (∫ r in (0 : ℝ)..t, G (s + r)) =
        ∫ r in s..(s + t), G r := by
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t) G s)
    have hle : s ≤ s + t := by linarith only [hp]
    have htrans' : (∫ r in Ioc 0 t, G (s + r)) =
        ∫ r in Ioo s (s + t), G r := by
      simpa only [intervalIntegral.integral_of_le hp.le,
        intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] using htrans
    have hd : duhamelFrom H s F (s + t) =
        ∫ r in Ioc 0 t, H.op (t - r) (F (s + r)) := by
      unfold duhamelFrom
      change (∫ r in Ioo s (s + t), G r) = _
      rw [← htrans']
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      change H.op (s + t - (s + r)) (F (s + r)) = H.op (t - r) (F (s + r))
      have he : s + t - (s + r) = t - r := by ring
      rw [he]
    have he : s + t - s = t := by ring
    rw [he, hd] at hrestart
    exact hrestart

/-- M01: positive-time slices can be used as new initial data in the same mild class. -/
theorem mild_restart
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T s : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T) :
    IsMildSolution H P (T - s) (U s) (timeShift s U) := by
  have hmap0 : MapsTo (fun t : ℝ => s + t) (Ico 0 (T - s)) (Ico 0 T) := by
    intro t ht
    exact ⟨add_nonneg hs.1 ht.1, by linarith only [ht.2]⟩
  have hmap : MapsTo (fun t : ℝ => s + t) (Ioo 0 (T - s)) (Ioo 0 T) := by
    intro t ht
    exact ⟨add_pos_of_nonneg_of_pos hs.1 ht.1, by linarith only [ht.2]⟩
  have hc : Continuous (fun t : ℝ => s + t) := continuous_const.add continuous_id
  refine
    { initial := by simp [timeShift]
      continuous := hU.continuous.comp' hc.continuousOn hmap0
      positive := fun t ht => hU.positive (s + t) (hmap0 ht)
      c1 := fun t ht => hU.c1 (s + t) (hmap ht)
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht
    have hm : Tendsto (fun r : ℝ => s + r) (𝓝[Ioo 0 (T - s)] t)
        (𝓝[Ioo 0 T] (s + t)) :=
      hc.continuousWithinAt.tendsto_nhdsWithin hmap
    exact (hU.c1_continuous (s + t) (hmap ht)).comp hm
  · intro b hb hbT
    have hsb : 0 < s + b := add_pos_of_nonneg_of_pos hs.1 hb
    have hsbT : s + b < T := by linarith only [hbT]
    obtain ⟨A, hA, hgrad⟩ := hU.weighted (s + b) hsb hsbT
    refine ⟨A, hA, ?_⟩
    intro t ht
    have hst : s + t ∈ Ioc 0 (s + b) :=
      ⟨add_pos_of_nonneg_of_pos hs.1 ht.1, by linarith only [ht.2]⟩
    have htT : s + t ∈ Ioo 0 T := ⟨hst.1, hst.2.trans_lt hsbT⟩
    have hd : 0 ≤ supNorm Ω (dWithin Ω (ambient Ω (U (s + t)))) :=
      le_csSup (hU.c1 (s + t) htT).2.2 (Set.mem_insert 0 _)
    have hle : t ≤ s + t := by linarith only [hs.1]
    change Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (U (s + t)))) ≤ A
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) hd).trans
      (hgrad (s + t) hst)
  · intro t ht
    change U (s + t) = H.op t (U s) +
      ∫ r in Ioo 0 t, H.op (t - r) (nonlinearForcing H P (U (s + r)))
    rw [← integral_Ioc_eq_integral_Ioo]
    exact mild_restart_identity hn hΩ H P hT hU hs t ht

/-- The square-root gradient budget survives a splice taken at a strictly positive
distance from the new initial time. -/
private theorem mct_splice_weighted
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r b : ℝ} {f : KFun Ω} {U V W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hV : IsMildSolution H P S (U s) V)
    (hs : s ∈ Ico 0 T) (hsr : s < r) (hrT : r < T)
    (hleft : ∀ q, q < T → q < s + S → W q = U q)
    (hright : ∀ q, s ≤ q → q < s + S → W q = V (q - s))
    (hb : 0 < b) (hbL : b < s + S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 b,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (W t))) ≤ A := by
  by_cases hbr : b ≤ r
  · obtain ⟨A, hA, hgrad⟩ := hU.weighted b hb (hbr.trans_lt hrT)
    refine ⟨A, hA, ?_⟩
    intro t ht
    rw [hleft t (ht.2.trans_lt (hbr.trans_lt hrT)) (ht.2.trans_lt hbL)]
    exact hgrad t ht
  · have hrb : r < b := lt_of_not_ge hbr
    have hr0 : 0 < r := hs.1.trans_lt hsr
    have hsb : s < b := hsr.trans hrb
    have hbS : b - s < S := by linarith only [hbL]
    obtain ⟨A, hA, hgradA⟩ := hU.weighted r hr0 hrT
    obtain ⟨B, hB, hgradB⟩ := hV.weighted (b - s) (sub_pos.mpr hsb) hbS
    let K : ℝ := Real.sqrt b / Real.sqrt (r - s)
    have hK : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hp : 0 < Real.sqrt (r - s) := Real.sqrt_pos.2 (sub_pos.mpr hsr)
    have hKmul : K * Real.sqrt (r - s) = Real.sqrt b := by
      dsimp only [K]
      exact div_mul_cancel₀ _ hp.ne'
    refine ⟨A + K * B, add_nonneg hA (mul_nonneg hK hB), ?_⟩
    intro t ht
    have htL : t < s + S := ht.2.trans_lt hbL
    by_cases htr : t ≤ r
    · rw [hleft t (htr.trans_lt hrT) htL]
      exact (hgradA t ⟨ht.1, htr⟩).trans
        (le_add_of_nonneg_right (mul_nonneg hK hB))
    · have hrt : r < t := lt_of_not_ge htr
      have hst : s < t := hsr.trans hrt
      have ht' : t - s ∈ Ioc 0 (b - s) :=
        ⟨sub_pos.mpr hst, sub_le_sub_right ht.2 s⟩
      have htS : t - s ∈ Ioo 0 S := ⟨ht'.1, ht'.2.trans_lt hbS⟩
      let D : ℝ := supNorm Ω (dWithin Ω (ambient Ω (V (t - s))))
      have hD : 0 ≤ D := le_csSup (hV.c1 (t - s) htS).2.2 (Set.mem_insert 0 _)
      have hsqrt : Real.sqrt t ≤ K * Real.sqrt (t - s) := by
        calc
          _ ≤ Real.sqrt b := Real.sqrt_le_sqrt ht.2
          _ = K * Real.sqrt (r - s) := hKmul.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (sub_le_sub_right hrt.le s)) hK
      rw [hright t hst.le htL]
      change Real.sqrt t * D ≤ A + K * B
      calc
        _ ≤ (K * Real.sqrt (t - s)) * D := mul_le_mul_of_nonneg_right hsqrt hD
        _ = K * (Real.sqrt (t - s) * D) := mul_assoc _ _ _
        _ ≤ K * B := mul_le_mul_of_nonneg_left (hgradB (t - s) ht') hK
        _ ≤ A + K * B := le_add_of_nonneg_left hA

/-- On each prefix crossing the cut, the glued forcing is continuous away from zero
and has a single integrable inverse-square-root majorant. -/
private theorem mct_splice_forcing_data (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r t : ℝ} {f : KFun Ω} {U V W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hV : IsMildSolution H P S (U s) V)
    (hs : s ∈ Ico 0 T) (hsr : s < r) (hrT : r < T)
    (hleft : ∀ q, q < T → q < s + S → W q = U q)
    (hright : ∀ q, s ≤ q → q < s + S → W q = V (q - s))
    (_hrt : r < t) (htL : t < s + S) :
    ContinuousOn (fun q => nonlinearForcing H P (W q)) (Ioc 0 t) ∧
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        ∀ q ∈ Ioc 0 t,
          ‖nonlinearForcing H P (W q)‖ ≤ A * q ^ (-(1 / 2 : ℝ)) + B := by
  have hr0 : 0 < r := hs.1.trans_lt hsr
  have htS : t - s < S := by linarith only [htL]
  have hc : Continuous (fun q : ℝ => q - s) := continuous_id.sub continuous_const
  have hm : MapsTo (fun q : ℝ => q - s) (Ioc s t) (Ioc 0 (t - s)) := by
    intro q hq
    exact ⟨sub_pos.mpr hq.1, sub_le_sub_right hq.2 s⟩
  have hFcV : ContinuousOn (fun q => nonlinearForcing H P (V (q - s))) (Ioc s t) :=
    (mct_forcing_prefix_continuous hn hΩ H P hV htS).comp' hc.continuousOn hm
  constructor
  · let R : ℝ := (r + T) / 2
    have hrR : r < R := by dsimp only [R]; linarith only [hrT]
    have hRT : R < T := by dsimp only [R]; linarith only [hrT]
    have hFcU := mct_forcing_prefix_continuous hn hΩ H P hU hRT
    apply continuousOn_of_locally_continuousOn
    intro q hq
    by_cases hqr : q ≤ r
    · refine ⟨Iio R, isOpen_Iio, hqr.trans_lt hrR, ?_⟩
      have hsub : Ioc (0 : ℝ) t ∩ Iio R ⊆ Ioc 0 R :=
        fun _ hz => ⟨hz.1.1, hz.2.le⟩
      apply (hFcU.mono hsub).congr
      intro z hz
      change nonlinearForcing H P (W z) = nonlinearForcing H P (U z)
      rw [hleft z (lt_trans hz.2 hRT) (hz.1.2.trans_lt htL)]
    · have hsq : s < q := hsr.trans (lt_of_not_ge hqr)
      refine ⟨Ioi s, isOpen_Ioi, hsq, ?_⟩
      have hsub : Ioc (0 : ℝ) t ∩ Ioi s ⊆ Ioc s t :=
        fun _ hz => ⟨hz.2, hz.1.2⟩
      apply (hFcV.mono hsub).congr
      intro z hz
      change nonlinearForcing H P (W z) = nonlinearForcing H P (V (z - s))
      rw [hright z hz.2.le (hz.1.2.trans_lt htL)]
  · obtain ⟨A, B, hA, hB, hUbd⟩ := mild_prefix_forcing_bound hn hΩ H P hU hr0 hrT
    have hsub : Icc r t ⊆ Ioc s t := fun _ hq => ⟨hsr.trans_le hq.1, hq.2⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hFcV.mono hsub)
    refine ⟨A, B + |C|, hA, add_nonneg hB (abs_nonneg _), ?_⟩
    intro q hq
    have hqL : q < s + S := hq.2.trans_lt htL
    by_cases hqr : q ≤ r
    · rw [hleft q (hqr.trans_lt hrT) hqL]
      exact (hUbd q ⟨hq.1, hqr⟩).trans (by linarith only [abs_nonneg C])
    · have hrq : r < q := lt_of_not_ge hqr
      rw [hright q (hsr.trans hrq).le hqL]
      have hbd : ‖nonlinearForcing H P (V (q - s))‖ ≤ |C| :=
        (hC q ⟨hrq.le, hq.2⟩).trans (le_abs_self C)
      exact hbd.trans (by
        linarith only [hB, mul_nonneg hA (Real.rpow_nonneg hq.1.le (-(1 / 2 : ℝ)))])

/-- Overlap equality identifies both pieces of the Duhamel evolution of the splice.
The global forcing majorant is obtained independently of the desired mild equation. -/
private theorem mct_splice_mild_identity (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r : ℝ} {f : KFun Ω} {U V W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hV : IsMildSolution H P S (U s) V)
    (hs : s ∈ Ico 0 T) (hsr : s < r) (hrT : r < T)
    (hleft : ∀ q, q < T → q < s + S → W q = U q)
    (hright : ∀ q, s ≤ q → q < s + S → W q = V (q - s))
    {t : ℝ} (ht : t ∈ Ico 0 (s + S)) :
    W t = H.op t f +
      ∫ q in Ioo (0 : ℝ) t, H.op (t - q) (nonlinearForcing H P (W q)) := by
  by_cases htr : t ≤ r
  · have htT : t < T := htr.trans_lt hrT
    rw [hleft t htT ht.2, hU.mild t ⟨ht.1, htT⟩]
    apply congrArg (fun v : KFun Ω => H.op t f + v)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro q hq
    change H.op (t - q) (nonlinearForcing H P (U q)) =
      H.op (t - q) (nonlinearForcing H P (W q))
    rw [hleft q (hq.2.trans htT) (hq.2.trans ht.2)]
  · have hrt : r < t := lt_of_not_ge htr
    have hst : s < t := hsr.trans hrt
    have ht0 : 0 < t := hs.1.trans_lt hst
    have hsL : s < s + S := hst.trans ht.2
    let F : ℝ → KFun Ω := fun q => nonlinearForcing H P (W q)
    obtain ⟨hFc, A, B, hA, hB, hFbd⟩ :=
      mct_splice_forcing_data hn hΩ H P hU hV hs hsr hrT hleft hright hrt ht.2
    have hsEq : U s = evolutionFrom H 0 f F s := by
      rw [hU.mild s hs]
      unfold evolutionFrom duhamelFrom
      rw [sub_zero]
      apply congrArg (fun v : KFun Ω => H.op s f + v)
      apply setIntegral_congr_fun measurableSet_Ioo
      intro q hq
      change H.op (s - q) (nonlinearForcing H P (U q)) =
        H.op (s - q) (nonlinearForcing H P (W q))
      rw [hleft q (hq.2.trans hs.2) (hq.2.trans hsL)]
    let G : ℝ → KFun Ω := fun q => H.op (t - q) (F q)
    have hsum : s + (t - s) = t := by ring
    have htrans : (∫ q in (0 : ℝ)..(t - s), G (s + q)) =
        ∫ q in s..t, G q := by
      simpa only [add_zero, hsum] using
        (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t - s) G s)
    have htrans' : (∫ q in Ioo 0 (t - s), G (s + q)) = ∫ q in Ioo s t, G q := by
      simpa only [intervalIntegral.integral_of_le (sub_nonneg.mpr hst.le),
        intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo] using htrans
    have htail : duhamelFrom H s F t =
        ∫ q in Ioo (0 : ℝ) (t - s),
          H.op (t - s - q) (nonlinearForcing H P (V q)) := by
      change (∫ q in Ioo s t, G q) = _
      rw [← htrans']
      apply setIntegral_congr_fun measurableSet_Ioo
      intro q hq
      change H.op (t - (s + q)) (nonlinearForcing H P (W (s + q))) =
        H.op (t - s - q) (nonlinearForcing H P (V q))
      have hqL : s + q < s + S := by linarith only [hq.2, ht.2]
      have hsq : s ≤ s + q := by linarith only [hq.1]
      have he : s + q - s = q := by ring
      have he' : t - (s + q) = t - s - q := by ring
      rw [hright (s + q) hsq hqL, he, he']
    have hrestart := evolution_restart (F := F) (a := s) (t := t) H ht0 hA hB
      hFc hFbd hs.1 hst le_rfl f
    rw [← hsEq, htail] at hrestart
    have hVeq : W t = H.op (t - s) (U s) +
        ∫ q in Ioo (0 : ℝ) (t - s),
          H.op (t - s - q) (nonlinearForcing H P (V q)) := by
      rw [hright t hst.le ht.2]
      exact hV.mild (t - s) ⟨sub_nonneg.mpr hst.le, by linarith only [ht.2]⟩
    simpa only [evolutionFrom, duhamelFrom, sub_zero, F] using hVeq.trans hrestart.symm

/-- First-order time continuity can be checked in the two overlapping open time windows. -/
private theorem mct_splice_c1_continuous
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r : ℝ} {f : KFun Ω} {U V W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hV : IsMildSolution H P S (U s) V)
    (hsr : s < r) (hrT : r < T)
    (hleft : ∀ q, q < T → q < s + S → W q = U q)
    (hright : ∀ q, s ≤ q → q < s + S → W q = V (q - s))
    {t : ℝ} (ht : t ∈ Ioo 0 (s + S)) :
    Tendsto (fun q => c1Norm Ω (ambient Ω (W q - W t)))
      (𝓝[Ioo 0 (s + S)] t) (𝓝 0) := by
  by_cases htr : t ≤ r
  · have htT : t < T := htr.trans_lt hrT
    have hnear : ∀ᶠ q in 𝓝[Ioo 0 (s + S)] t, q < T :=
      nhdsWithin_le_nhds (Iio_mem_nhds htT)
    have hev : ∀ᶠ q in 𝓝[Ioo 0 (s + S)] t, q ∈ Ioo 0 T := by
      filter_upwards [self_mem_nhdsWithin, hnear] with q hq hqT
      exact ⟨hq.1, hqT⟩
    have hlim := (hU.c1_continuous t ⟨ht.1, htT⟩).mono_left (nhdsWithin_le_of_mem hev)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hnear] with q hq hqT
    rw [hleft q hqT hq.2, hleft t htT ht.2]
  · have hst : s < t := hsr.trans (lt_of_not_ge htr)
    have ht' : t - s ∈ Ioo 0 S :=
      ⟨sub_pos.mpr hst, by linarith only [ht.2]⟩
    have hc : Continuous (fun q : ℝ => q - s) := continuous_id.sub continuous_const
    have hmap : MapsTo (fun q : ℝ => q - s) (Ioo s (s + S)) (Ioo 0 S) := by
      intro q hq
      exact ⟨sub_pos.mpr hq.1, by linarith only [hq.2]⟩
    have hm : Tendsto (fun q : ℝ => q - s) (𝓝[Ioo s (s + S)] t)
        (𝓝[Ioo 0 S] (t - s)) :=
      hc.continuousWithinAt.tendsto_nhdsWithin hmap
    have hnear : ∀ᶠ q in 𝓝[Ioo 0 (s + S)] t, s < q :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hst)
    have hev : ∀ᶠ q in 𝓝[Ioo 0 (s + S)] t, q ∈ Ioo s (s + S) := by
      filter_upwards [self_mem_nhdsWithin, hnear] with q hq hsq
      exact ⟨hsq, hq.2⟩
    have hlim := ((hV.c1_continuous (t - s) ht').comp hm).mono_left
      (nhdsWithin_le_of_mem hev)
    refine hlim.congr' ?_
    filter_upwards [hev] with q hq
    simp only [Function.comp_apply, hright q hq.1.le hq.2, hright t hst.le ht.2]

/-- Splicing inside an overlap avoids a new differentiability corner. -/
theorem mild_splice
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r : ℝ} {f : KFun Ω} {U V : ℝ → KFun Ω}
    (hT : 0 < T) (hS : 0 < S)
    (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T)
    (hV : IsMildSolution H P S (U s) V)
    (hsr : s < r) (hrT : r < T) (_hrS : r < s + S) :
    IsMildSolution H P (s + S) f (spliceAt s r U V) ∧
      ∀ t ∈ Ico 0 (min T (s + S)), spliceAt s r U V t = U t := by
  let W := spliceAt s r U V
  have hL : 0 < s + S := add_pos_of_nonneg_of_pos hs.1 hS
  have hUs := mild_restart hn hΩ H P hT hU hs
  have hover (q : ℝ) (hsq : s ≤ q) (hqT : q < T) (hqL : q < s + S) :
      U q = V (q - s) := by
    have hq : q - s ∈ Ico 0 (min (T - s) S) :=
      ⟨sub_nonneg.mpr hsq, lt_min (by linarith only [hqT])
        (by linarith only [hqL])⟩
    have he : s + (q - s) = q := by ring
    simpa only [timeShift, he] using
      mild_unique hn hΩ H P (sub_pos.mpr hs.2) hS hUs hV (q - s) hq
  have hleft (q : ℝ) (hqT : q < T) (hqL : q < s + S) : W q = U q := by
    change (if q ≤ r then U q else V (q - s)) = U q
    by_cases hqr : q ≤ r
    · rw [if_pos hqr]
    · rw [if_neg hqr]
      exact (hover q (hsr.trans (lt_of_not_ge hqr)).le hqT hqL).symm
  have hright (q : ℝ) (hsq : s ≤ q) (hqL : q < s + S) : W q = V (q - s) := by
    change (if q ≤ r then U q else V (q - s)) = V (q - s)
    by_cases hqr : q ≤ r
    · rw [if_pos hqr]
      exact hover q hsq (hqr.trans_lt hrT) hqL
    · rw [if_neg hqr]
  change IsMildSolution H P (s + S) f W ∧
    ∀ t ∈ Ico 0 (min T (s + S)), W t = U t
  refine ⟨?_, ?_⟩
  · refine
      { initial := (hleft 0 hT hL).trans hU.initial
        continuous := ?_
        positive := ?_
        c1 := ?_
        c1_continuous := fun t ht =>
          mct_splice_c1_continuous H P hU hV hsr hrT hleft hright ht
        weighted := fun b hb hbL =>
          mct_splice_weighted H P hU hV hs hsr hrT hleft hright hb hbL
        mild := fun t ht =>
          mct_splice_mild_identity hn hΩ H P hU hV hs hsr hrT hleft hright ht }
    · apply continuousOn_of_locally_continuousOn
      intro t ht
      by_cases htr : t ≤ r
      · refine ⟨Iio T, isOpen_Iio, htr.trans_lt hrT, ?_⟩
        have hsub : Ico 0 (s + S) ∩ Iio T ⊆ Ico 0 T :=
          fun _ hq => ⟨hq.1.1, hq.2⟩
        apply (hU.continuous.mono hsub).congr
        intro q hq
        exact hleft q hq.2 hq.1.2
      · have hst : s < t := hsr.trans (lt_of_not_ge htr)
        refine ⟨Ioi s, isOpen_Ioi, hst, ?_⟩
        have hc : Continuous (fun q : ℝ => q - s) := continuous_id.sub continuous_const
        have hm : MapsTo (fun q : ℝ => q - s) (Ico 0 (s + S) ∩ Ioi s) (Ico 0 S) := by
          intro q hq
          exact ⟨sub_nonneg.mpr hq.2.le, by linarith only [hq.1.2]⟩
        apply (hV.continuous.comp' hc.continuousOn hm).congr
        intro q hq
        exact hright q hq.2.le hq.1.2
    · intro t ht x
      by_cases htr : t ≤ r
      · have htT : t < T := htr.trans_lt hrT
        rw [hleft t htT ht.2]
        exact hU.positive t ⟨ht.1, htT⟩ x
      · have hst : s < t := hsr.trans (lt_of_not_ge htr)
        rw [hright t hst.le ht.2]
        exact hV.positive (t - s)
          ⟨sub_nonneg.mpr hst.le, by linarith only [ht.2]⟩ x
    · intro t ht
      by_cases htr : t ≤ r
      · have htT : t < T := htr.trans_lt hrT
        rw [hleft t htT ht.2]
        exact hU.c1 t ⟨ht.1, htT⟩
      · have hst : s < t := hsr.trans (lt_of_not_ge htr)
        rw [hright t hst.le ht.2]
        exact hV.c1 (t - s) ⟨sub_pos.mpr hst, by linarith only [ht.2]⟩
  · intro t ht
    exact hleft t (ht.2.trans_le (min_le_left _ _)) (ht.2.trans_le (min_le_right _ _))

/-- Positive horizons attained by solutions in the constructed mild class. -/
def reachableHorizons (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) : Set ℝ :=
  {T | 0 < T ∧ ∃ U : ℝ → KFun Ω, IsMildSolution H P T f U}

/-- The candidate finite endpoint, used only when the reachable set is bounded above. -/
def finiteReachableHorizon (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) : ℝ :=
  sSup (reachableHorizons H P f)

/-- Choose a trajectory through each time if one reaches that time, and otherwise use f. -/
def coherentTrajectory (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) :
    ℝ → KFun Ω := by
  classical
  exact fun t =>
    if h : ∃ U : ℝ → KFun Ω, ∃ T : ℝ,
        0 < T ∧ t < T ∧ IsMildSolution H P T f U
    then (Classical.choose h) t
    else f

/-- A positive continuous datum has at least one reachable horizon. -/
theorem reachableHorizons_nonempty
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x) :
    (reachableHorizons H P f).Nonempty := by
  obtain ⟨δ, hδ, hf⟩ := hf
  let M : ℝ := max δ ‖f‖
  have hδM : δ ≤ M := le_max_left _ _
  have hband : InValueBand δ M f := by
    intro x
    exact ⟨hf x, (BoundedContinuousFunction.apply_le_norm f x).trans
      (le_max_right _ _)⟩
  obtain ⟨τ, hτ, _, hex⟩ := exists_positive_mild hn hΩ H P hδ hδM
  obtain ⟨U, hU, _⟩ := hex f hband
  exact ⟨τ, hτ, U, hU⟩

/-- Reachable positive horizons are closed under shortening. -/
theorem reachableHorizons_downward
    (H : NeumannHeat Ω φ) (P : Parameters) {f : KFun Ω} {S T : ℝ}
    (hT : T ∈ reachableHorizons H P f) (hS : 0 < S) (hST : S ≤ T) :
    S ∈ reachableHorizons H P f := by
  obtain ⟨_, U, hU⟩ := hT
  exact ⟨hS, U, mild_mono H P hS hST hU⟩

/-- Uniqueness identifies the coherent choice with every existing trajectory. -/
theorem coherentTrajectory_agrees
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U) :
    ∀ t ∈ Ico 0 T, coherentTrajectory H P f t = U t := by
  intro t ht
  have hex : ∃ V : ℝ → KFun Ω, ∃ R : ℝ,
      0 < R ∧ t < R ∧ IsMildSolution H P R f V :=
    ⟨U, T, hT, ht.2, hU⟩
  unfold coherentTrajectory
  rw [dif_pos hex]
  obtain ⟨R, hR, htR, hV⟩ := Classical.choose_spec hex
  exact mild_unique hn hΩ H P hR hT hV hU t ⟨ht.1, lt_min htR ht.2⟩

/-- The coherent union is mild on every reachable interval. -/
theorem coherentTrajectory_mild_at_reachable
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} (hT : T ∈ reachableHorizons H P f) :
    IsMildSolution H P T f (coherentTrajectory H P f) := by
  obtain ⟨hT, U, hU⟩ := hT
  let W := coherentTrajectory H P f
  have he : EqOn W U (Ico 0 T) :=
    coherentTrajectory_agrees hn hΩ H P hT hU
  refine
    { initial := (he ⟨le_rfl, hT⟩).trans hU.initial
      continuous := hU.continuous.congr he
      positive := ?_
      c1 := ?_
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht x
    change 0 < W t x
    rw [he ht]
    exact hU.positive t ht x
  · intro t ht
    change C1Regular Ω (ambient Ω (W t))
    rw [he ⟨ht.1.le, ht.2⟩]
    exact hU.c1 t ht
  · intro t ht
    change Tendsto (fun s => c1Norm Ω (ambient Ω (W s - W t)))
      (𝓝[Ioo 0 T] t) (𝓝 0)
    refine (hU.c1_continuous t ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he ⟨hs.1.le, hs.2⟩, he ⟨ht.1.le, ht.2⟩]
  · intro b hb hbT
    obtain ⟨A, hA, hgrad⟩ := hU.weighted b hb hbT
    refine ⟨A, hA, ?_⟩
    intro t ht
    change Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (W t))) ≤ A
    rw [he ⟨ht.1.le, ht.2.trans_lt hbT⟩]
    exact hgrad t ht
  · intro t ht
    change W t = H.op t f +
      ∫ s in Ioo 0 t, H.op (t - s) (nonlinearForcing H P (W s))
    rw [he ht, hU.mild t ht]
    apply congrArg (fun v : KFun Ω => H.op t f + v)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change H.op (t - s) (nonlinearForcing H P (U s)) =
      H.op (t - s) (nonlinearForcing H P (W s))
    rw [he ⟨hs.1.le, hs.2.trans ht.2⟩]

/-- A bounded reachable set has a strictly positive supremum. -/
theorem finiteReachableHorizon_pos
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (hb : BddAbove (reachableHorizons H P f)) :
    0 < finiteReachableHorizon H P f := by
  obtain ⟨T, hT⟩ := reachableHorizons_nonempty hn hΩ H P f hf
  have hT0 : 0 < T := hT.1
  exact hT0.trans_le (le_csSup hb hT)

/-- Every time strictly below the finite supremum is crossed by a reachable horizon. -/
theorem finiteReachableHorizon_approx
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (_hb : BddAbove (reachableHorizons H P f)) :
    ∀ s < finiteReachableHorizon H P f,
      ∃ T ∈ reachableHorizons H P f, s < T := by
  intro s hs
  exact exists_lt_of_lt_csSup (reachableHorizons_nonempty hn hΩ H P f hf) hs

/-- M02: the coherent union is mild on the entire finite maximal interval. -/
theorem coherentTrajectory_mild_finite
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (hb : BddAbove (reachableHorizons H P f)) :
    IsMildSolution H P (finiteReachableHorizon H P f) f
      (coherentTrajectory H P f) := by
  let L := finiteReachableHorizon H P f
  let W := coherentTrajectory H P f
  have hL : 0 < L := finiteReachableHorizon_pos hn hΩ H P f hf hb
  have hp (a : ℝ) (ha : a < L) :
      ∃ R : ℝ, a < R ∧ IsMildSolution H P R f W := by
    obtain ⟨R, hR, haR⟩ := finiteReachableHorizon_approx hn hΩ H P f hf hb a ha
    exact ⟨R, haR, coherentTrajectory_mild_at_reachable hn hΩ H P hR⟩
  obtain ⟨R₀, _, h₀⟩ := hp 0 hL
  have hnear (t R : ℝ) (htR : t < R) (J : Set ℝ) :
      ∀ᶠ z in 𝓝[J] t, z < R :=
    nhdsWithin_le_nhds (Iio_mem_nhds htR)
  change IsMildSolution H P L f W
  refine
    { initial := h₀.initial
      continuous := ?_
      positive := ?_
      c1 := ?_
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    apply (hR.continuous t ⟨ht.1, htR⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, hnear t R htR (Ico 0 L)] with z hz hzR
    exact ⟨hz.1, hzR⟩
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    exact hR.positive t ⟨ht.1, htR⟩
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    exact hR.c1 t ⟨ht.1, htR⟩
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    apply (hR.c1_continuous t ⟨ht.1, htR⟩).mono_left
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin, hnear t R htR (Ioo 0 L)] with z hz hzR
    exact ⟨hz.1, hzR⟩
  · intro b hb0 hbL
    obtain ⟨R, hbR, hR⟩ := hp b hbL
    exact hR.weighted b hb0 hbR
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    exact hR.mild t ⟨ht.1, htR⟩

/-- The finite supremum cannot be exceeded by another positive mild solution. -/
theorem finiteReachableHorizon_maximal
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hb : BddAbove (reachableHorizons H P f)) :
    ∀ T, 0 < T → finiteReachableHorizon H P f < T →
      ¬ ∃ U : ℝ → KFun Ω, IsMildSolution H P T f U := by
  intro T hT hlt h
  obtain ⟨U, hU⟩ := h
  have hmem : T ∈ reachableHorizons H P f := ⟨hT, U, hU⟩
  exact (not_lt_of_ge (le_csSup hb hmem)) hlt

/-- M02: an unbounded reachable set gives one coherent global mild trajectory. -/
theorem coherentTrajectory_mild_global
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hb : ¬ BddAbove (reachableHorizons H P f)) :
    ∀ T, 0 < T → IsMildSolution H P T f (coherentTrajectory H P f) := by
  intro T hT
  have hex : ∃ R ∈ reachableHorizons H P f, T < R := by
    by_contra h
    apply hb
    refine ⟨T, ?_⟩
    intro R hR
    by_contra hle
    exact h ⟨R, hR, lt_of_not_ge hle⟩
  obtain ⟨R, hR, hTR⟩ := hex
  exact mild_mono H P hT hTR.le
    (coherentTrajectory_mild_at_reachable hn hΩ H P hR)

/-- M03: a common range band gives a common restart lifetime, before the datum is chosen. -/
theorem uniform_restart
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ f : KFun Ω, (∀ x, δ ≤ f x ∧ f x ≤ M) →
        ∃ U : ℝ → KFun Ω, IsMildSolution H P τ f U := by
  obtain ⟨τ, hτ, hτ1, hex⟩ := exists_positive_mild hn hΩ H P hδ hδM
  refine ⟨τ, hτ, hτ1, ?_⟩
  intro f hf
  obtain ⟨U, hU, _⟩ := hex f hf
  exact ⟨U, hU⟩

/-- Uniform restart and overlap uniqueness extend any trajectory from a band-valued slice. -/
theorem extend_from_band
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (T : ℝ) (f : KFun Ω) (U : ℝ → KFun Ω),
        0 < T → IsMildSolution H P T f U →
        ∀ s ∈ Ico 0 T, (∀ x, δ ≤ U s x ∧ U s x ≤ M) →
          ∃ W : ℝ → KFun Ω,
            IsMildSolution H P (s + τ) f W ∧
              ∀ t ∈ Ico 0 (min T (s + τ)), W t = U t := by
  obtain ⟨τ, hτ, _, hex⟩ := uniform_restart hn hΩ H P hδ hδM
  refine ⟨τ, hτ, ?_⟩
  intro T f U hT hU s hs hband
  obtain ⟨V, hV⟩ := hex (U s) hband
  let d := min (T - s) τ
  let r := s + d / 2
  have hd : 0 < d := lt_min (sub_pos.mpr hs.2) hτ
  have hdT : d ≤ T - s := min_le_left _ _
  have hdτ : d ≤ τ := min_le_right _ _
  have hsr : s < r := by
    change s < s + d / 2
    linarith only [hd]
  have hrT : r < T := by
    change s + d / 2 < T
    linarith only [hd, hdT]
  have hrτ : r < s + τ := by
    change s + d / 2 < s + τ
    linarith only [hd, hdτ]
  exact ⟨spliceAt s r U V, mild_splice hn hΩ H P hT hτ hU hs hV hsr hrT hrτ⟩

end ShenWork.HigherDim.Existence
