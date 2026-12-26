-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Continuum
import Mathlib

/-! # Volume of a neighbourhood of an open set

The volume bound `ball_enlargement` is the Brunn--Minkowski inequality for an open set and a ball. It is derived
from the Prékopa--Leindler inequality, which is proved here first on the line and then, by induction on the
dimension, on `Fin n → ℝ` and on Euclidean space. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FaberKrahn

open MeasureTheory
open scoped NNReal ENNReal

variable {d : ℕ}

/-! ### Sums of sets on the line -/

/-- One-dimensional Brunn--Minkowski inequality for compact sets. -/
private theorem volume_add_le_of_isCompact {A B C : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) (hC : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) :
    volume A + volume B ≤ volume C := by
  have hp : sSup A ∈ A := hA.sSup_mem hA0
  have hq : sInf B ∈ B := hB.sInf_mem hB0
  set p := sSup A
  set q := sInf B
  have hsub : ((fun x => -q + x) ⁻¹' A) ∪ ((fun x => -p + x) ⁻¹' B) ⊆ C := by
    rintro x (hx | hx)
    · have := hC _ hx _ hq
      rwa [neg_add_cancel_comm] at this
    · have := hC _ hp _ hx
      rwa [add_neg_cancel_left] at this
  have hdisj : AEDisjoint volume ((fun x => -q + x) ⁻¹' A) ((fun x => -p + x) ⁻¹' B) := by
    refine measure_mono_null (t := {p + q}) ?_ (by simp)
    rintro x ⟨hx, hy⟩
    have h1 : -q + x ≤ p := le_csSup hA.bddAbove hx
    have h2 : q ≤ -p + x := csInf_le hB.bddBelow hy
    simp only [Set.mem_singleton_iff]
    linarith
  have hm : MeasurableSet ((fun x => -p + x) ⁻¹' B) := (measurable_const_add (-p)) hB.measurableSet
  calc volume A + volume B
      = volume ((fun x => -q + x) ⁻¹' A) + volume ((fun x => -p + x) ⁻¹' B) := by
        rw [measure_preimage_add, measure_preimage_add]
    _ = volume (((fun x => -q + x) ⁻¹' A) ∪ ((fun x => -p + x) ⁻¹' B)) :=
        (measure_union₀ hm.nullMeasurableSet hdisj).symm
    _ ≤ volume C := measure_mono hsub

/-- One-dimensional Brunn--Minkowski inequality for measurable sets. -/
private theorem volume_add_le {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) (hC : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) :
    volume A + volume B ≤ volume C := by
  obtain ⟨p, hp⟩ := hA0
  obtain ⟨q, hq⟩ := hB0
  rw [hA.measure_eq_iSup_isCompact volume, hB.measure_eq_iSup_isCompact volume]
  simp only [iSup_and']
  refine ENNReal.biSup_add_biSup_le' (p := fun K : Set ℝ => K ⊆ A ∧ IsCompact K)
    (q := fun K : Set ℝ => K ⊆ B ∧ IsCompact K) ⟨∅, by simp⟩ ⟨∅, by simp⟩ ?_
  rintro K ⟨hK, hKc⟩ L ⟨hL, hLc⟩
  refine (add_le_add (measure_mono (Set.subset_insert p K)) (measure_mono (Set.subset_insert q L))).trans ?_
  refine volume_add_le_of_isCompact (hKc.insert p) (hLc.insert q) ⟨p, Set.mem_insert _ _⟩
    ⟨q, Set.mem_insert _ _⟩ ?_
  intro x hx y hy
  exact hC x (Set.insert_subset hp hK hx) y (Set.insert_subset hq hL hy)

/-- Weighted form of the one-dimensional Brunn--Minkowski inequality. -/
private theorem weighted_volume_add_le {A B C : Set ℝ} {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hA0 : A.Nonempty) (hB0 : B.Nonempty)
    (hC : ∀ x ∈ A, ∀ y ∈ B, (a : ℝ) * x + b * y ∈ C) :
    (a : ℝ≥0∞) * volume A + b * volume B ≤ volume C := by
  have key : ∀ (c : ℝ≥0) (S : Set ℝ), 0 < c →
      volume ((fun x => (c : ℝ)⁻¹ * x) ⁻¹' S) = (c : ℝ≥0∞) * volume S := by
    intro c S hc
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [Real.volume_preimage_mul_left (inv_ne_zero hc'), inv_inv, abs_of_nonneg c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← key a A ha, ← key b B hb]
  obtain ⟨p, hp⟩ := hA0
  obtain ⟨q, hq⟩ := hB0
  refine volume_add_le (measurable_const_mul _ hA) (measurable_const_mul _ hB) ⟨a * p, ?_⟩ ⟨b * q, ?_⟩ ?_
  · simpa [ha'] using hp
  · simpa [hb'] using hq
  · intro x hx y hy
    have := hC _ hx _ hy
    rwa [mul_inv_cancel_left₀ ha', mul_inv_cancel_left₀ hb'] at this

/-! ### Layer cake formula for functions with values in `[0, ∞]` -/

private theorem volume_Ioi_inter_lt (c : ℝ≥0∞) :
    volume (Set.Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < c}) = c := by
  induction c with
  | top => simp
  | coe r =>
    have : Set.Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < r} = Set.Ioo 0 (r : ℝ) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo]
      refine and_congr_right fun ht => ?_
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    rw [this, Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]

private theorem lintegral_eq_layers {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ t in Set.Ioi (0 : ℝ), volume {x | ENNReal.ofReal t < f x} := by
  have hm : MeasurableSet {p : ℝ × ℝ | ENNReal.ofReal p.2 < f p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
  have h1 : ∀ x, f x = ∫⁻ t in Set.Ioi (0 : ℝ),
      ({p : ℝ × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator 1 (x, t) : ℝ≥0∞) := by
    intro x
    have hmx : MeasurableSet {t : ℝ | ENNReal.ofReal t < f x} :=
      measurableSet_lt ENNReal.measurable_ofReal measurable_const
    have : (fun t : ℝ => ({p : ℝ × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator 1 (x, t) : ℝ≥0∞)) =
        {t : ℝ | ENNReal.ofReal t < f x}.indicator 1 := by
      ext t
      simp [Set.indicator_apply]
    rw [this, lintegral_indicator_one hmx, Measure.restrict_apply hmx, Set.inter_comm, volume_Ioi_inter_lt]
  calc ∫⁻ x, f x = ∫⁻ x, ∫⁻ t in Set.Ioi (0 : ℝ),
        ({p : ℝ × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator 1 (x, t) : ℝ≥0∞) := lintegral_congr h1
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x,
        ({p : ℝ × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator 1 (x, t) : ℝ≥0∞) :=
        lintegral_lintegral_swap ((measurable_one.indicator hm).aemeasurable)
    _ = _ := by
        refine lintegral_congr fun t => ?_
        have hmt : MeasurableSet {x : ℝ | ENNReal.ofReal t < f x} := measurableSet_lt measurable_const hf
        rw [← lintegral_indicator_one hmt]
        refine lintegral_congr fun x => ?_
        simp [Set.indicator_apply]

/-! ### The Prékopa--Leindler inequality -/

private theorem rpow_ne_zero_of_pos {c : ℝ} (hc : 0 < c) {x : ℝ≥0∞} (hx : x ≠ 0) : x ^ c ≠ 0 := by
  simp [ENNReal.rpow_eq_zero_iff, hx, hc.le]

/-- The Prékopa--Leindler inequality on `E` with the weights `a` and `b`. -/
private def PrekopaLeindler (E : Type*) [AddCommGroup E] [Module ℝ E] [MeasureSpace E] (a b : ℝ≥0) : Prop :=
  ∀ f g h : E → ℝ≥0∞, Measurable f → Measurable g → Measurable h →
    (∀ x y, f x ^ (a : ℝ) * g y ^ (b : ℝ) ≤ h ((a : ℝ) • x + (b : ℝ) • y)) →
    (∫⁻ x, f x) ^ (a : ℝ) * (∫⁻ x, g x) ^ (b : ℝ) ≤ ∫⁻ x, h x

/-- The one-dimensional inequality for functions with supremum one, with the arithmetic mean on the left. -/
private theorem line_of_iSup_eq_one {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf1 : ⨆ x, f x = 1) (hg1 : ⨆ x, g x = 1)
    (H : ∀ x y, f x ^ (a : ℝ) * g y ^ (b : ℝ) ≤ h ((a : ℝ) * x + (b : ℝ) * y)) :
    (a : ℝ≥0∞) * (∫⁻ x, f x) + b * (∫⁻ x, g x) ≤ ∫⁻ x, h x := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
  have hmeas : ∀ {k : ℝ → ℝ≥0∞}, Measurable k → Measurable fun t : ℝ => volume {x | ENNReal.ofReal t < k x} := by
    intro k hk
    have : Antitone fun t : ℝ => volume {x | ENNReal.ofReal t < k x} := fun s t hst =>
      measure_mono fun x hx => (ENNReal.ofReal_le_ofReal hst).trans_lt hx
    exact this.measurable
  rw [lintegral_eq_layers hf, lintegral_eq_layers hg, lintegral_eq_layers hh,
    ← lintegral_const_mul _ (hmeas hf), ← lintegral_const_mul _ (hmeas hg),
    ← lintegral_add_left ((hmeas hf).const_mul _)]
  refine lintegral_mono fun t => ?_
  by_cases ht : ENNReal.ofReal t < 1
  · refine weighted_volume_add_le ha hb (measurableSet_lt measurable_const hf)
      (measurableSet_lt measurable_const hg) ?_ ?_ ?_
    · exact lt_iSup_iff.1 (hf1 ▸ ht)
    · exact lt_iSup_iff.1 (hg1 ▸ ht)
    · intro x hx y hy
      refine lt_of_lt_of_le ?_ (H x y)
      calc ENNReal.ofReal t = ENNReal.ofReal t ^ (a : ℝ) * ENNReal.ofReal t ^ (b : ℝ) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ ha'.le hb'.le, hab', ENNReal.rpow_one]
        _ < f x ^ (a : ℝ) * g y ^ (b : ℝ) :=
            ENNReal.mul_lt_mul (ENNReal.rpow_lt_rpow hx ha') (ENNReal.rpow_lt_rpow hy hb')
  · have hf0 : {x | ENNReal.ofReal t < f x} = ∅ := by
      ext x
      simpa using ((le_iSup f x).trans hf1.le).trans (not_lt.1 ht)
    have hg0 : {x | ENNReal.ofReal t < g x} = ∅ := by
      ext x
      simpa using ((le_iSup g x).trans hg1.le).trans (not_lt.1 ht)
    simp [hf0, hg0]

/-- The one-dimensional Prékopa--Leindler inequality for bounded functions. -/
private theorem line_of_bounded {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf1 : ⨆ x, f x ≠ ∞) (hg1 : ⨆ x, g x ≠ ∞)
    (H : ∀ x y, f x ^ (a : ℝ) * g y ^ (b : ℝ) ≤ h ((a : ℝ) * x + (b : ℝ) * y)) :
    (∫⁻ x, f x) ^ (a : ℝ) * (∫⁻ x, g x) ^ (b : ℝ) ≤ ∫⁻ x, h x := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases hf0 : ⨆ x, f x = 0
  · have : ∀ x, f x = 0 := fun x => le_antisymm ((le_iSup f x).trans hf0.le) zero_le
    simp [this, ENNReal.zero_rpow_of_pos ha']
  by_cases hg0 : ⨆ x, g x = 0
  · have : ∀ x, g x = 0 := fun x => le_antisymm ((le_iSup g x).trans hg0.le) zero_le
    simp [this, ENNReal.zero_rpow_of_pos hb']
  set S := ⨆ x, f x
  set T := ⨆ x, g x
  have hsc : ∀ X Y : ℝ≥0∞, (S⁻¹ * X) ^ (a : ℝ) * (T⁻¹ * Y) ^ (b : ℝ) =
      ((S⁻¹) ^ (a : ℝ) * (T⁻¹) ^ (b : ℝ)) * (X ^ (a : ℝ) * Y ^ (b : ℝ)) := by
    intro X Y
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha'.le, ENNReal.mul_rpow_of_nonneg _ _ hb'.le]
    ring
  set c := (S⁻¹) ^ (a : ℝ) * (T⁻¹) ^ (b : ℝ)
  have hc0 : c ≠ 0 := mul_ne_zero (rpow_ne_zero_of_pos ha' (ENNReal.inv_ne_zero.2 hf1))
    (rpow_ne_zero_of_pos hb' (ENNReal.inv_ne_zero.2 hg1))
  have hct : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha'.le (ENNReal.inv_ne_top.2 hf0))
    (ENNReal.rpow_ne_top_of_nonneg hb'.le (ENNReal.inv_ne_top.2 hg0))
  have key := line_of_iSup_eq_one ha hb hab (hf.const_mul S⁻¹) (hg.const_mul T⁻¹) (hh.const_mul c)
    (by rw [← ENNReal.mul_iSup]; exact ENNReal.inv_mul_cancel hf0 hf1)
    (by rw [← ENNReal.mul_iSup]; exact ENNReal.inv_mul_cancel hg0 hg1)
    (fun x y => by rw [hsc]; gcongr; exact H x y)
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg, lintegral_const_mul _ hh] at key
  have h2 := (ENNReal.geom_mean_le_arith_mean2_weighted a b _ _ hab).trans key
  rw [hsc] at h2
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 h2

private theorem tendsto_lintegral_min {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Filter.Tendsto (fun n : ℕ => ∫⁻ x, min (f x) n) Filter.atTop (nhds (∫⁻ x, f x)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (hf.min measurable_const).aemeasurable)
    (.of_forall fun x m n hmn => min_le_min le_rfl (by exact_mod_cast hmn)) (.of_forall fun x => ?_)
  have : Filter.Tendsto (fun n : ℕ => min (f x) (n : ℝ≥0∞)) Filter.atTop (nhds (min (f x) ∞)) :=
    tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
  simpa using this

/-- The Prékopa--Leindler inequality on the line. -/
private theorem prekopaLeindler_line {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    PrekopaLeindler ℝ a b := by
  intro f g h hf hg hh H
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases hf0 : ∫⁻ x, f x = 0
  · simp [hf0, ENNReal.zero_rpow_of_pos ha']
  by_cases hg0 : ∫⁻ x, g x = 0
  · simp [hg0, ENNReal.zero_rpow_of_pos hb']
  have hlim := ENNReal.Tendsto.mul ((tendsto_lintegral_min hf).ennrpow_const (a : ℝ))
    (Or.inl (rpow_ne_zero_of_pos ha' hf0))
    ((tendsto_lintegral_min hg).ennrpow_const (b : ℝ))
    (Or.inl (rpow_ne_zero_of_pos hb' hg0))
  refine le_of_tendsto' hlim fun n => ?_
  have hb1 : ∀ k : ℝ → ℝ≥0∞, ⨆ x, min (k x) (n : ℝ≥0∞) ≠ ∞ := fun k =>
    ((iSup_le fun x => min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
  refine line_of_bounded ha hb hab (hf.min measurable_const) (hg.min measurable_const) hh (hb1 f) (hb1 g) ?_
  intro x y
  refine le_trans ?_ (H x y)
  gcongr <;> exact min_le_left _ _

/-- The Prékopa--Leindler inequality passes to products. -/
private theorem PrekopaLeindler.prod {E F : Type*} [AddCommGroup E] [Module ℝ E] [MeasureSpace E]
    [AddCommGroup F] [Module ℝ F] [MeasureSpace F] [SFinite (volume : Measure F)] {a b : ℝ≥0}
    (hE : PrekopaLeindler E a b) (hF : PrekopaLeindler F a b) : PrekopaLeindler (E × F) a b := by
  intro f g h hf hg hh H
  rw [Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable,
    lintegral_prod _ hh.aemeasurable]
  refine hE _ _ _ hf.lintegral_prod_right' hg.lintegral_prod_right' hh.lintegral_prod_right' fun x y => ?_
  exact hF _ _ _ (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)
    (hh.comp measurable_prodMk_left) fun u v => H (x, u) (y, v)

/-- The Prékopa--Leindler inequality passes through linear volume preserving maps. -/
private theorem PrekopaLeindler.of_measurePreserving {E F : Type*} [AddCommGroup E] [Module ℝ E] [MeasureSpace E]
    [AddCommGroup F] [Module ℝ F] [MeasureSpace F] {a b : ℝ≥0} (hE : PrekopaLeindler E a b) {φ : E → F}
    (hφ : MeasurePreserving φ) (hl : ∀ x y, φ ((a : ℝ) • x + (b : ℝ) • y) = (a : ℝ) • φ x + (b : ℝ) • φ y) :
    PrekopaLeindler F a b := by
  intro f g h hf hg hh H
  rw [← hφ.lintegral_comp hf, ← hφ.lintegral_comp hg, ← hφ.lintegral_comp hh]
  exact hE _ _ _ (hf.comp hφ.measurable) (hg.comp hφ.measurable) (hh.comp hφ.measurable) fun x y => by
    rw [hl]; exact H _ _

/-- The Prékopa--Leindler inequality on `Fin n → ℝ`. -/
private theorem prekopaLeindler_pi {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (n : ℕ) :
    PrekopaLeindler (Fin n → ℝ) a b := by
  induction n with
  | zero =>
    intro f g h hf hg hh H
    simpa [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ), lintegral_dirac' _ hf, lintegral_dirac' _ hg,
      lintegral_dirac' _ hh] using H 0 0
  | succ n ih =>
    refine ((prekopaLeindler_line ha hb hab).prod ih).of_measurePreserving
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm fun x y => ?_
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- The Prékopa--Leindler inequality on Euclidean space. -/
private theorem prekopaLeindler_space {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (d : ℕ) :
    PrekopaLeindler (Space d) a b :=
  (prekopaLeindler_pi ha hb hab d).of_measurePreserving (PiLp.volume_preserving_toLp (Fin d)) fun _ _ => rfl

/-! ### Neighbourhoods of open sets -/

/-- Multiplicative Brunn--Minkowski inequality for two sets with the same volume. -/
private theorem le_volume_of_equal {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {A B C : Set (Space d)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hV : volume A = volume B) (H : ∀ x ∈ A, ∀ y ∈ B, (a : ℝ) • x + (b : ℝ) • y ∈ C) :
    volume B ≤ volume C := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
  have key := prekopaLeindler_space ha hb hab d (A.indicator 1) (B.indicator 1) (C.indicator 1)
    (measurable_one.indicator hA) (measurable_one.indicator hB) (measurable_one.indicator hC) (by
      intro x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · simp [hx, hy, H x hx y hy]
        · simp [hy, ENNReal.zero_rpow_of_pos hb']
      · simp [hx, ENNReal.zero_rpow_of_pos ha'])
  rwa [lintegral_indicator_one hA, lintegral_indicator_one hB, lintegral_indicator_one hC, hV,
    ← ENNReal.rpow_add_of_nonneg _ _ ha'.le hb'.le, hab', ENNReal.rpow_one] at key

set_option linter.unusedVariables false in
/-- Brunn--Minkowski inequality for an open set and a ball: the `s`-neighbourhood of an open set with the volume of
a ball of radius `ρ` has at least the volume of a ball of radius `ρ + s`. -/
theorem ball_enlargement (hd : 1 ≤ d) {A C : Set (Space d)} {ρ s : ℝ} (hA : IsOpen A) (hρ : 0 < ρ) (hs : 0 < s)
    (hV : volume A = volume (Metric.ball (0 : Space d) ρ)) (hC : ∀ a ∈ A, ∀ x, dist x a < s → x ∈ C) :
    volume (Metric.ball (0 : Space d) (ρ + s)) ≤ volume C := by
  have hR : 0 < ρ + s := by positivity
  set U : Set (Space d) := ⋃ a ∈ A, Metric.ball a s with hU
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hUC : U ⊆ C := by
    intro x hx
    simp only [hU, Set.mem_iUnion, Metric.mem_ball] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    exact hC p hp x hxp
  refine le_trans ?_ (measure_mono hUC)
  have hball : ∀ r : ℝ, 0 < r → (r • ·) ⁻¹' Metric.ball (0 : Space d) r = Metric.ball 0 1 := by
    intro r hr
    ext x
    simp [norm_smul, abs_of_pos hr, hr]
  have hsm : ∀ r : ℝ, Continuous (r • · : Space d → Space d) := fun r => continuous_const_smul r
  have key : volume (Metric.ball (0 : Space d) 1) ≤ volume (((ρ + s) • ·) ⁻¹' U) := by
    obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = ρ / (ρ + s) := ⟨⟨_, by positivity⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, (b : ℝ) = s / (ρ + s) := ⟨⟨_, by positivity⟩, rfl⟩
    refine le_volume_of_equal (a := a) (b := b) (A := (ρ • ·) ⁻¹' A) ?_ ?_ ?_
      ((hA.preimage (hsm ρ)).measurableSet) measurableSet_ball
      ((hUo.preimage (hsm _)).measurableSet) ?_ ?_
    · rw [← NNReal.coe_pos, ha]
      positivity
    · rw [← NNReal.coe_pos, hb]
      positivity
    · rw [← NNReal.coe_inj, NNReal.coe_add, NNReal.coe_one, ha, hb]
      field_simp
    · rw [Measure.addHaar_preimage_smul _ hρ.ne', hV, ← Measure.addHaar_preimage_smul _ hρ.ne', hball ρ hρ]
    · intro x hx y hy
      have hy' : ‖y‖ < 1 := by simpa using hy
      simp only [hU, Set.mem_preimage, Set.mem_iUnion, Metric.mem_ball]
      refine ⟨ρ • x, hx, ?_⟩
      have : (ρ + s) • ((ρ / (ρ + s)) • x + (s / (ρ + s)) • y) = ρ • x + s • y := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne']
      rw [ha, hb, this, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith
  rw [← hball (ρ + s) hR, Measure.addHaar_preimage_smul _ hR.ne', Measure.addHaar_preimage_smul _ hR.ne'] at key
  refine (ENNReal.mul_le_mul_iff_right ?_ ENNReal.ofReal_ne_top).1 key
  rw [ENNReal.ofReal_ne_zero_iff]
  positivity

end HubbardCoexistence.Phys.FaberKrahn
