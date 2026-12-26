-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Radial
public import HubbardFerro.Cert3D.Reduce
public import HubbardFerro.Cert3D.Zones

/-! # Tools for small and for large `|K|`

The integral over the pairs `(A, B)` with `A ≤ B` is one half of `gInt`. It is bounded by iterated integrals of simple
functions, in the variables `|A - 1|` and `B - A` or in `A` and `B - A - |K|²`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- The fundamental theorem of calculus for a nonnegative derivative, as a lower integral. -/
theorem lint_ftc {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (F b - F a) := by
  have hi : IntegrableOn f (Ioc a b) := intervalIntegral.integrableOn_deriv_of_nonneg hc hd h0
  have hi' : IntervalIntegrable f volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hi
  have h1 : ∫ x in a..b, f x = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi'
  rw [← h1, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine (ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Ioc_self) ?_).symm
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall h0)

private theorem phiSide_swap (i j : Bool) (A B k : ℝ) : phiSide i j A B k = phiSide j i B A k := by
  have hn : nSide i j A B k = nSide j i B A k := by
    cases i <;> cases j <;> simp [nSide, sgn2] <;> ring
  have hu : uSide i j A B k = uSide j i B A k := by
    unfold uSide; rw [hn]; ring
  have hb : bSide i j A B k = bSide j i B A k := by
    unfold bSide; rw [hn]
    cases i <;> cases j <;> simp [mSide]
  unfold phiSide
  rw [hu, hb]

/-- `phi` is symmetric. -/
private theorem phi_swap (A B k : ℝ) : phi A B k = phi B A k := phiSide_swap _ _ _ _ _

/-- By symmetry it is enough to integrate over the pairs with `A ≤ B`. -/
theorem gInt_le_half (κ : ℝ) :
    gInt κ ≤ 2 * ∫⁻ z in dSet κ ∩ {z | z.1 ≤ z.2}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2)) := by
  have hsub : dSet κ ⊆ (dSet κ ∩ {z | z.1 ≤ z.2}) ∪ (dSet κ ∩ {z | z.2 ≤ z.1}) := by
    intro z hz
    rcases le_total z.1 z.2 with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
  have hpre : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' (dSet κ ∩ {z | z.1 ≤ z.2}) = dSet κ ∩ {z | z.2 ≤ z.1} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have := swap_mem_dSet h1
      rwa [Prod.swap_swap] at this
    · rintro ⟨h1, h2⟩
      exact ⟨swap_mem_dSet h1, h2⟩
  have hsw : ∫⁻ z in dSet κ ∩ {z | z.2 ≤ z.1}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      = ∫⁻ z in dSet κ ∩ {z | z.1 ≤ z.2}, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2)) := by
    rw [← hmp.setLIntegral_comp_preimage_emb hemb _ (dSet κ ∩ {z | z.1 ≤ z.2}), hpre]
    refine lintegral_congr fun z => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [phi_swap]
  calc gInt κ ≤ ∫⁻ z in (dSet κ ∩ {z | z.1 ≤ z.2}) ∪ (dSet κ ∩ {z | z.2 ≤ z.1}),
        ENNReal.ofReal (phi z.1 z.2 (κ ^ 2)) := lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ = _ := by rw [hsw, two_mul]

/-- The change of variables `x = 1 - A`, `s = B - A`. -/
theorem shear_mixed (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) :
    ∫⁻ z : ℝ × ℝ, F (1 - z.1) (z.2 - z.1) = ∫⁻ s : ℝ, ∫⁻ x : ℝ, F x s := by
  rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  calc ∫⁻ a : ℝ, ∫⁻ b : ℝ, F (1 - a) (b - a) = ∫⁻ a : ℝ, ∫⁻ b : ℝ, F (1 - a) b :=
        lintegral_congr fun a => lintegral_sub_right_eq_self (fun b => F (1 - a) b) a
    _ = ∫⁻ x : ℝ, ∫⁻ b : ℝ, F x b := lintegral_sub_left_eq_self (fun x => ∫⁻ b : ℝ, F x b) 1
    _ = _ := lintegral_lintegral_swap hF.aemeasurable

/-- The change of variables `s = A - 1`, `δ = B - A`. -/
theorem shear_out (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) :
    ∫⁻ z : ℝ × ℝ, F (z.1 - 1) (z.2 - z.1) = ∫⁻ d : ℝ, ∫⁻ s : ℝ, F s d := by
  rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  calc ∫⁻ a : ℝ, ∫⁻ b : ℝ, F (a - 1) (b - a) = ∫⁻ a : ℝ, ∫⁻ b : ℝ, F (a - 1) b :=
        lintegral_congr fun a => lintegral_sub_right_eq_self (fun b => F (a - 1) b) a
    _ = ∫⁻ x : ℝ, ∫⁻ b : ℝ, F x b := lintegral_sub_right_eq_self (fun x => ∫⁻ b : ℝ, F x b) 1
    _ = _ := lintegral_lintegral_swap hF.aemeasurable

/-- The change of variables `s = 1 - B`, `δ = B - A`. -/
theorem shear_in (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) :
    ∫⁻ z : ℝ × ℝ, F (1 - z.2) (z.2 - z.1) = ∫⁻ d : ℝ, ∫⁻ s : ℝ, F s d := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ (by fun_prop)]
  calc ∫⁻ b : ℝ, ∫⁻ a : ℝ, F (1 - b) (b - a) = ∫⁻ b : ℝ, ∫⁻ a : ℝ, F (1 - b) a :=
        lintegral_congr fun b => lintegral_sub_left_eq_self (fun a => F (1 - b) a) b
    _ = ∫⁻ x : ℝ, ∫⁻ b : ℝ, F x b := lintegral_sub_left_eq_self (fun x => ∫⁻ b : ℝ, F x b) 1
    _ = _ := lintegral_lintegral_swap hF.aemeasurable

private theorem to_box {α : Type*} [MeasurableSpace α] {ν : Measure α} {T : Set α} (hT : MeasurableSet T) {f : α → ℝ}
    {g : α → ℝ × ℝ} {W : Set (ℝ × ℝ)} {Q : ℝ → ℝ → ℝ} (h : ∀ z ∈ T, g z ∈ W ∧ f z ≤ Q (g z).1 (g z).2) :
    ∫⁻ z in T, ENNReal.ofReal (f z) ∂ν
      ≤ ∫⁻ z, W.indicator (fun p => ENNReal.ofReal (Q p.1 p.2)) (g z) ∂ν := by
  rw [← lintegral_indicator hT]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ T
  · rw [indicator_of_mem hz, indicator_of_mem (h z hz).1]
    exact ENNReal.ofReal_le_ofReal (h z hz).2
  · rw [indicator_of_notMem hz]
    exact zero_le

private theorem box_iter {Q : ℝ → ℝ → ℝ} {a D : ℝ} :
    ∫⁻ d : ℝ, ∫⁻ s : ℝ, (Icc 0 a ×ˢ Icc 0 D).indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Q p.1 p.2)) (s, d)
      = ∫⁻ d in Ioo 0 D, ∫⁻ s in Ioo 0 a, ENNReal.ofReal (Q s d) := by
  rw [setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := D)), ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun d => ?_
  by_cases hd : d ∈ Icc 0 D
  · rw [indicator_of_mem hd, setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := a)),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Icc 0 a
    · rw [indicator_of_mem hs, indicator_of_mem (mk_mem_prod hs hd)]
    · rw [indicator_of_notMem hs, indicator_of_notMem fun h => hs h.1]
  · rw [indicator_of_notMem hd]
    simp only [lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun s =>
      indicator_of_notMem (s := Icc 0 a ×ˢ Icc 0 D) (a := (s, d)) (fun h => hd h.2)
        (fun p : ℝ × ℝ => ENNReal.ofReal (Q p.1 p.2)))]

/-- One point inside and one outside: `0 ≤ 1 - A ≤ B - A ≤ S`. -/
theorem region_mixed {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) {f : ℝ × ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
    (hQ : Measurable fun p : ℝ × ℝ => Q p.1 p.2) {S : ℝ}
    (h : ∀ z ∈ T, 0 ≤ 1 - z.1 ∧ 1 - z.1 ≤ z.2 - z.1 ∧ z.2 - z.1 ≤ S ∧ f z ≤ Q (1 - z.1) (z.2 - z.1)) :
    ∫⁻ z in T, ENNReal.ofReal (f z) ≤ ∫⁻ s in Ioo 0 S, ∫⁻ x in Ioo 0 s, ENNReal.ofReal (Q x s) := by
  have hW : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ S} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  have hm : Measurable fun p : ℝ × ℝ => {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ S}.indicator
      (fun p => ENNReal.ofReal (Q p.1 p.2)) (p.1, p.2) :=
    (hQ.ennreal_ofReal).indicator hW
  refine (to_box hT (g := fun z => (1 - z.1, z.2 - z.1)) (W := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ S}) (Q := Q)
    fun z hz => ⟨⟨(h z hz).1, (h z hz).2.1, (h z hz).2.2.1⟩, (h z hz).2.2.2⟩).trans ?_
  rw [shear_mixed (fun x s => {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ S}.indicator
    (fun p => ENNReal.ofReal (Q p.1 p.2)) (x, s)) hm]
  refine le_of_eq ?_
  rw [setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := S)), ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Icc 0 S
  · rw [indicator_of_mem hs, setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := s)),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Icc 0 s
    · rw [indicator_of_mem hx, indicator_of_mem]
      exact ⟨hx.1, hx.2, hs.2⟩
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx ⟨h.1, h.2.1⟩]
  · rw [indicator_of_notMem hs]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x => ?_)
    exact indicator_of_notMem (fun h => hs ⟨h.1.trans h.2.1, h.2.2⟩) _

/-- Both points outside: `0 ≤ A - 1 ≤ a` and `0 ≤ B - A ≤ D`. -/
theorem region_out {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) {f : ℝ × ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
    (hQ : Measurable fun p : ℝ × ℝ => Q p.1 p.2) {a D : ℝ}
    (h : ∀ z ∈ T, 0 ≤ z.1 - 1 ∧ z.1 - 1 ≤ a ∧ 0 ≤ z.2 - z.1 ∧ z.2 - z.1 ≤ D ∧ f z ≤ Q (z.1 - 1) (z.2 - z.1)) :
    ∫⁻ z in T, ENNReal.ofReal (f z) ≤ ∫⁻ d in Ioo 0 D, ∫⁻ s in Ioo 0 a, ENNReal.ofReal (Q s d) := by
  have hm : Measurable fun p : ℝ × ℝ => (Icc 0 a ×ˢ Icc 0 D).indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal (Q p.1 p.2)) (p.1, p.2) :=
    (hQ.ennreal_ofReal).indicator (measurableSet_Icc.prod measurableSet_Icc)
  refine (to_box hT (g := fun z => (z.1 - 1, z.2 - z.1)) (W := Icc 0 a ×ˢ Icc 0 D) (Q := Q)
    fun z hz => ⟨⟨⟨(h z hz).1, (h z hz).2.1⟩, (h z hz).2.2.1, (h z hz).2.2.2.1⟩, (h z hz).2.2.2.2⟩).trans ?_
  rw [shear_out (fun s d => (Icc 0 a ×ˢ Icc 0 D).indicator
    (fun p : ℝ × ℝ => ENNReal.ofReal (Q p.1 p.2)) (s, d)) hm, box_iter]

/-- Both points inside: `0 ≤ 1 - B ≤ a` and `0 ≤ B - A ≤ D`. -/
theorem region_in {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) {f : ℝ × ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
    (hQ : Measurable fun p : ℝ × ℝ => Q p.1 p.2) {a D : ℝ}
    (h : ∀ z ∈ T, 0 ≤ 1 - z.2 ∧ 1 - z.2 ≤ a ∧ 0 ≤ z.2 - z.1 ∧ z.2 - z.1 ≤ D ∧ f z ≤ Q (1 - z.2) (z.2 - z.1)) :
    ∫⁻ z in T, ENNReal.ofReal (f z) ≤ ∫⁻ d in Ioo 0 D, ∫⁻ s in Ioo 0 a, ENNReal.ofReal (Q s d) := by
  have hm : Measurable fun p : ℝ × ℝ => (Icc 0 a ×ˢ Icc 0 D).indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal (Q p.1 p.2)) (p.1, p.2) :=
    (hQ.ennreal_ofReal).indicator (measurableSet_Icc.prod measurableSet_Icc)
  refine (to_box hT (g := fun z => (1 - z.2, z.2 - z.1)) (W := Icc 0 a ×ˢ Icc 0 D) (Q := Q)
    fun z hz => ⟨⟨⟨(h z hz).1, (h z hz).2.1⟩, (h z hz).2.2.1, (h z hz).2.2.2.1⟩, (h z hz).2.2.2.2⟩).trans ?_
  rw [shear_in (fun s d => (Icc 0 a ×ˢ Icc 0 D).indicator
    (fun p : ℝ × ℝ => ENNReal.ofReal (Q p.1 p.2)) (s, d)) hm, box_iter]

/-- `∫ (g w² + h) dw = (16/3) g κ³ A^(3/2) + 4 h κ √A` over the interval `w² < 4 κ² A`. -/
theorem band_inner {κ A g h : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    ∫⁻ y in {y : ℝ | (y - A - κ ^ 2) ^ 2 < 4 * κ ^ 2 * A}, ENNReal.ofReal (g * (y - A - κ ^ 2) ^ 2 + h)
      ≤ ENNReal.ofReal (g * (16 / 3 * κ ^ 3 * (A * √A)) + h * (4 * κ * √A)) := by
  have hr0 : 0 ≤ √A := Real.sqrt_nonneg A
  have hr2 : √A ^ 2 = A := Real.sq_sqrt hA
  have hset : {y : ℝ | (y - A - κ ^ 2) ^ 2 < 4 * κ ^ 2 * A}
      ⊆ Ioo (A + κ ^ 2 - 2 * κ * √A) (A + κ ^ 2 + 2 * κ * √A) := by
    intro y hy
    have hy' : (y - A - κ ^ 2) ^ 2 < (2 * κ * √A) ^ 2 := by
      have : (2 * κ * √A) ^ 2 = 4 * κ ^ 2 * A := by rw [mul_pow, mul_pow, hr2]; ring
      rw [this]; exact hy
    have := abs_lt_of_sq_lt_sq' hy' (by positivity)
    constructor <;> linarith [this.1, this.2]
  refine (lintegral_mono_set hset).trans (le_of_eq ?_)
  have hle : A + κ ^ 2 - 2 * κ * √A ≤ A + κ ^ 2 + 2 * κ * √A := by nlinarith [mul_nonneg hκ.le hr0]
  rw [lint_ftc (F := fun y => g * (y - A - κ ^ 2) ^ 3 / 3 + h * y) hle (by fun_prop) (fun y _ => ?_)
    (fun y _ => by positivity)]
  · congr 1
    have h3 : √A ^ 3 = A * √A := by rw [pow_succ, hr2]
    have : (16 / 3 * κ ^ 3 * (A * √A)) = 16 / 3 * κ ^ 3 * √A ^ 3 := by rw [h3]
    rw [this]; ring
  · have h1 : HasDerivAt (fun y : ℝ => y - A - κ ^ 2) 1 y := ((hasDerivAt_id y).sub_const A).sub_const (κ ^ 2)
    have h2 := (((h1.pow 3).const_mul g).div_const 3).add ((hasDerivAt_id y).const_mul h)
    exact HasDerivAt.congr_deriv h2 (by push_cast; ring)

/-- A part of the domain with `a ≤ A ≤ b`, where `f ≤ g(A) (B - A - |K|²)² + h(A)`. -/
theorem region_band {κ : ℝ} (hκ : 0 < κ) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) (hTd : T ⊆ dSet κ) {f : ℝ × ℝ → ℝ}
    {g h : ℝ → ℝ} (hgm : Measurable g) (hhm : Measurable h) {a b : ℝ} (ha : 0 ≤ a) (hg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hh : ∀ x ∈ Icc a b, 0 ≤ h x)
    (H : ∀ z ∈ T, a ≤ z.1 ∧ z.1 ≤ b ∧ f z ≤ g z.1 * (z.2 - z.1 - κ ^ 2) ^ 2 + h z.1) :
    ∫⁻ z in T, ENNReal.ofReal (f z)
      ≤ ∫⁻ x in Ioo a b, ENNReal.ofReal (g x * (16 / 3 * κ ^ 3 * (x * √x)) + h x * (4 * κ * √x)) := by
  let W : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ (p.2 - p.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * p.1}
  have hW : MeasurableSet W :=
    (measurable_fst measurableSet_Icc).inter (measurableSet_lt (f := fun p : ℝ × ℝ => (p.2 - p.1 - κ ^ 2) ^ 2)
      (g := fun p : ℝ × ℝ => 4 * κ ^ 2 * p.1) (by fun_prop) (by fun_prop))
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (g p.1 * (p.2 - p.1 - κ ^ 2) ^ 2 + h p.1) := by fun_prop
  refine (to_box hT (g := fun z => z) (W := W) (Q := fun x y => g x * (y - x - κ ^ 2) ^ 2 + h x)
    fun z hz => ⟨⟨⟨(H z hz).1, (H z hz).2.1⟩, (hTd hz).2⟩, (H z hz).2.2⟩).trans ?_
  rw [Measure.volume_eq_prod, lintegral_prod _ (hm.indicator hW).aemeasurable,
    setLIntegral_congr (Ioo_ae_eq_Icc (a := a) (b := b)), ← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx]
    refine le_trans (le_of_eq ?_) (band_inner hκ (ha.trans hx.1) (hg x hx) (hh x hx))
    rw [← lintegral_indicator (measurableSet_lt (by fun_prop) (by fun_prop))]
    refine lintegral_congr fun y => ?_
    by_cases hy : (y - x - κ ^ 2) ^ 2 < 4 * κ ^ 2 * x
    · rw [indicator_of_mem (show (x, y) ∈ W from ⟨hx, hy⟩), indicator_of_mem (by exact hy)]
    · rw [indicator_of_notMem (fun h' : (x, y) ∈ W => hy h'.2), indicator_of_notMem (by exact hy)]
  · rw [indicator_of_notMem hx]
    refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y => ?_))
    exact indicator_of_notMem (fun h' : (x, y) ∈ W => hx h'.1) _

end HubbardFerro.Cert3D
