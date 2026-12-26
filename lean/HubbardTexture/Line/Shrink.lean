-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Line.Defs

@[expose] public section

noncomputable section

namespace HubbardTexture

open scoped BigOperators
open HubbardDoping.Line (dif ends)

private def shrinkRadial (a : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ a then 0 else (1 - a / ‖z‖) • z

private lemma shrinkRadial_zero (a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ a) :
    shrinkRadial a z = 0 := by
  simp [shrinkRadial, hz]

private lemma shrinkRadial_norm (a : ℝ) (z : ℂ) (ha : 0 ≤ a) :
    ‖shrinkRadial a z‖ = max 0 (‖z‖ - a) := by
  by_cases hz : ‖z‖ ≤ a
  · simp [shrinkRadial, hz, max_eq_left (sub_nonpos.mpr hz)]
  · have haz : a < ‖z‖ := lt_of_not_ge hz
    have hr : 0 < ‖z‖ := lt_of_le_of_lt ha haz
    have hc : 0 ≤ 1 - a / ‖z‖ := by
      have hd : a / ‖z‖ ≤ 1 := (div_le_one hr).2 haz.le
      linarith
    rw [shrinkRadial, if_neg hz, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc, sub_mul, one_mul,
      div_mul_cancel₀ _ (ne_of_gt hr)]
    exact (max_eq_right (sub_nonneg.mpr haz.le)).symm

private lemma shrinkRadial_norm_le (a : ℝ) (z : ℂ) (ha : 0 ≤ a) :
    ‖shrinkRadial a z‖ ≤ ‖z‖ := by
  rw [shrinkRadial_norm a z ha]
  apply max_le
  · exact norm_nonneg z
  · linarith

private lemma shrinkRadial_sub_le (a : ℝ) (z : ℂ) (ha : 0 ≤ a) :
    ‖z - shrinkRadial a z‖ ≤ a := by
  by_cases hz : ‖z‖ ≤ a
  · simpa [shrinkRadial, hz] using hz
  · have haz : a < ‖z‖ := lt_of_not_ge hz
    have hr : 0 < ‖z‖ := lt_of_le_of_lt ha haz
    have hid :
        z - (1 - a / ‖z‖) • z = (a / ‖z‖) • z := by
      calc
        z - (1 - a / ‖z‖) • z =
            (1 : ℝ) • z - (1 - a / ‖z‖) • z := by rw [one_smul]
        _ = (1 - (1 - a / ‖z‖)) • z := (sub_smul _ _ _).symm
        _ = (a / ‖z‖) • z := by congr 1 <;> ring
    apply le_of_eq
    rw [shrinkRadial, if_neg hz, hid, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ha (norm_nonneg z)),
      div_mul_cancel₀ _ (ne_of_gt hr)]

private lemma shrinkRadial_mul (a : ℝ) (c z : ℂ) (hc : ‖c‖ = 1) :
    shrinkRadial a (c * z) = c * shrinkRadial a z := by
  have hn : ‖c * z‖ = ‖z‖ := by
    rw [norm_mul, hc, one_mul]
  unfold shrinkRadial
  rw [hn]
  by_cases hz : ‖z‖ ≤ a
  · simp [hz]
  · simp only [if_neg hz]
    simpa only [smul_eq_mul] using
      (smul_comm (1 - a / ‖z‖) c z)

private lemma shrinkRadial_contract_ordered (a : ℝ) (z w : ℂ)
    (ha : 0 ≤ a) (horder : ‖w‖ ≤ ‖z‖) :
    ‖shrinkRadial a z - shrinkRadial a w‖ ≤ ‖z - w‖ := by
  by_cases hz : ‖z‖ ≤ a
  · have hw : ‖w‖ ≤ a := horder.trans hz
    simpa [shrinkRadial, hz, hw] using (norm_nonneg (z - w))
  · have haz : a < ‖z‖ := lt_of_not_ge hz
    have hzpos : 0 < ‖z‖ := lt_of_le_of_lt ha haz
    by_cases hw : ‖w‖ ≤ a
    · rw [shrinkRadial_zero a w hw, sub_zero,
        shrinkRadial_norm a z ha,
        max_eq_right (sub_nonneg.mpr haz.le)]
      have ht := norm_sub_norm_le z w
      linarith
    · have haw : a < ‖w‖ := lt_of_not_ge hw
      have hwpos : 0 < ‖w‖ := lt_of_le_of_lt ha haw
      have ht : 0 ≤ 1 - a / ‖z‖ :=
        sub_nonneg.mpr ((div_le_one hzpos).2 haz.le)
      have hdiv : a / ‖z‖ ≤ a / ‖w‖ := by
        apply (div_le_div_iff₀ hzpos hwpos).2
        exact mul_le_mul_of_nonneg_left horder ha
      have hdiff :
          0 ≤ (1 - a / ‖z‖) - (1 - a / ‖w‖) := by
        linarith
      have hid :
          shrinkRadial a z - shrinkRadial a w =
            (1 - a / ‖z‖) • (z - w) +
              ((1 - a / ‖z‖) - (1 - a / ‖w‖)) • w := by
        rw [shrinkRadial, if_neg hz, shrinkRadial, if_neg hw]
        calc
          (1 - a / ‖z‖) • z - (1 - a / ‖w‖) • w =
              ((1 - a / ‖z‖) • z - (1 - a / ‖z‖) • w) +
                ((1 - a / ‖z‖) • w - (1 - a / ‖w‖) • w) := by
                  abel
          _ = _ := by rw [← smul_sub, ← sub_smul]
      have hscalar :
          ((1 - a / ‖z‖) - (1 - a / ‖w‖)) * ‖w‖ =
            (a / ‖z‖) * (‖z‖ - ‖w‖) := by
        field_simp [ne_of_gt hzpos, ne_of_gt hwpos] <;> ring
      calc
        ‖shrinkRadial a z - shrinkRadial a w‖ =
            ‖(1 - a / ‖z‖) • (z - w) +
              ((1 - a / ‖z‖) - (1 - a / ‖w‖)) • w‖ := by
                rw [hid]
        _ ≤ ‖(1 - a / ‖z‖) • (z - w)‖ +
            ‖((1 - a / ‖z‖) - (1 - a / ‖w‖)) • w‖ :=
          norm_add_le _ _
        _ = (1 - a / ‖z‖) * ‖z - w‖ +
            ((1 - a / ‖z‖) - (1 - a / ‖w‖)) * ‖w‖ := by
          simp only [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ht, abs_of_nonneg hdiff]
        _ = (1 - a / ‖z‖) * ‖z - w‖ +
            (a / ‖z‖) * (‖z‖ - ‖w‖) := by rw [hscalar]
        _ ≤ ‖z - w‖ := by
          have hh := mul_le_mul_of_nonneg_left (norm_sub_norm_le z w)
            (div_nonneg ha (norm_nonneg z))
          nlinarith only [hh]

private lemma shrinkRadial_contract (a : ℝ) (z w : ℂ) (ha : 0 ≤ a) :
    ‖shrinkRadial a z - shrinkRadial a w‖ ≤ ‖z - w‖ := by
  rcases le_total ‖w‖ ‖z‖ with horder | horder
  · exact shrinkRadial_contract_ordered a z w ha horder
  · calc
      ‖shrinkRadial a z - shrinkRadial a w‖ =
          ‖shrinkRadial a w - shrinkRadial a z‖ := norm_sub_rev _ _
      _ ≤ ‖w - z‖ := shrinkRadial_contract_ordered a w z ha horder
      _ = ‖z - w‖ := norm_sub_rev _ _

private lemma shrinkRadial_parameter_ordered (a b : ℝ) (z : ℂ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖shrinkRadial a z - shrinkRadial b z‖ ≤ b - a := by
  by_cases hza : ‖z‖ ≤ a
  · have hzb : ‖z‖ ≤ b := hza.trans hab
    simpa [shrinkRadial, hza, hzb] using (sub_nonneg.mpr hab)
  · have haz : a < ‖z‖ := lt_of_not_ge hza
    have hr : 0 < ‖z‖ := lt_of_le_of_lt ha haz
    by_cases hzb : ‖z‖ ≤ b
    · rw [shrinkRadial_zero b z hzb, sub_zero,
        shrinkRadial_norm a z ha,
        max_eq_right (sub_nonneg.mpr haz.le)]
      linarith
    · have hid :
          (1 - a / ‖z‖) - (1 - b / ‖z‖) = (b - a) / ‖z‖ := by
        ring
      apply le_of_eq
      rw [shrinkRadial, if_neg hza, shrinkRadial, if_neg hzb,
        ← sub_smul, hid, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (norm_nonneg z)),
        div_mul_cancel₀ _ (ne_of_gt hr)]

private lemma shrinkRadial_parameter (a b : ℝ) (z : ℂ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖shrinkRadial a z - shrinkRadial b z‖ ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · calc
      ‖shrinkRadial a z - shrinkRadial b z‖ ≤ b - a :=
        shrinkRadial_parameter_ordered a b z ha hab
      _ = |a - b| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
  · calc
      ‖shrinkRadial a z - shrinkRadial b z‖ =
          ‖shrinkRadial b z - shrinkRadial a z‖ := norm_sub_rev _ _
      _ ≤ a - b := shrinkRadial_parameter_ordered b a z hb hba
      _ = |a - b| := (abs_of_nonneg (sub_nonneg.mpr hba)).symm

private lemma shrinkRadial_joint (a b : ℝ) (z w : ℂ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖shrinkRadial a z - shrinkRadial b w‖ ≤ ‖z - w‖ + |a - b| := by
  calc
    ‖shrinkRadial a z - shrinkRadial b w‖ =
        ‖(shrinkRadial a z - shrinkRadial a w) +
          (shrinkRadial a w - shrinkRadial b w)‖ := by
      congr 1
      abel
    _ ≤ ‖shrinkRadial a z - shrinkRadial a w‖ +
        ‖shrinkRadial a w - shrinkRadial b w‖ := norm_add_le _ _
    _ ≤ ‖z - w‖ + |a - b| :=
      add_le_add (shrinkRadial_contract a z w ha)
        (shrinkRadial_parameter a b w ha hb)

private lemma shrink_square_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  have hy : 0 ≤ y := hx.trans hxy
  have hh := mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hy hx)
  nlinarith only [hh]

private lemma shrink_square_estimate (δ x y t : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ht₀ : 0 ≤ t) (ht : t ≤ x + y) :
    t ^ 2 ≤ (1 + δ) * x ^ 2 + (2 / δ) * y ^ 2 := by
  have hc : δ * (2 / δ) = 2 := by
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hδ)]
  have hid :
      δ * ((1 + δ) * x ^ 2 + (2 / δ) * y ^ 2 - (x + y) ^ 2) =
        (δ * x - y) ^ 2 + (1 - δ) * y ^ 2 +
          (δ * (2 / δ) - 2) * y ^ 2 := by
    ring
  have hp :
      0 ≤ δ * ((1 + δ) * x ^ 2 + (2 / δ) * y ^ 2 - (x + y) ^ 2) := by
    rw [hid, hc]
    nlinarith only [sq_nonneg (δ * x - y),
      mul_nonneg (sub_nonneg.mpr hδ₁) (sq_nonneg y)]
  have hbase :
      (x + y) ^ 2 ≤ (1 + δ) * x ^ 2 + (2 / δ) * y ^ 2 := by
    by_contra h
    have hneg :
        (1 + δ) * x ^ 2 + (2 / δ) * y ^ 2 - (x + y) ^ 2 < 0 :=
      sub_neg.mpr (lt_of_not_ge h)
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hδ hneg)
  exact (shrink_square_mono ht₀ ht).trans hbase

private def shrinkCycleDist {L : ℕ} [NeZero L] (n m : ZMod L) : ℝ :=
  min ((n - m).val : ℝ) ((m - n).val : ℝ)

private lemma shrinkCycleDist_nonneg {L : ℕ} [NeZero L] (n m : ZMod L) :
    0 ≤ shrinkCycleDist n m := by
  exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma shrinkCycleDist_ball_card {L : ℕ} [NeZero L]
    (m : ZMod L) (s : ℕ) (hs : 1 ≤ s) :
    ((Finset.univ.filter fun n : ZMod L =>
      shrinkCycleDist n m ≤ (s : ℝ)).card : ℝ) ≤ 4 * (s : ℝ) := by
  classical
  let P : Finset (ZMod L) :=
    (Finset.range (s + 1)).image (fun j : ℕ => m + (j : ZMod L))
  let M : Finset (ZMod L) :=
    (Finset.range (s + 1)).image (fun j : ℕ => m - (j : ZMod L))
  have hsub :
      (Finset.univ.filter fun n : ZMod L =>
        shrinkCycleDist n m ≤ (s : ℝ)) ⊆ P ∪ M := by
    intro n hn
    have hd := (Finset.mem_filter.mp hn).2
    change min ((n - m).val : ℝ) ((m - n).val : ℝ) ≤ (s : ℝ) at hd
    rcases min_le_iff.mp hd with hp | hm
    · apply Finset.mem_union.mpr
      left
      change n ∈ (Finset.range (s + 1)).image
        (fun j : ℕ => m + (j : ZMod L))
      apply Finset.mem_image.mpr
      refine ⟨(n - m).val, ?_, ?_⟩
      · apply Finset.mem_range.mpr
        have hv : (n - m).val ≤ s := by exact_mod_cast hp
        exact Nat.lt_succ_of_le hv
      · simp only [ZMod.natCast_zmod_val]
        abel
    · apply Finset.mem_union.mpr
      right
      change n ∈ (Finset.range (s + 1)).image
        (fun j : ℕ => m - (j : ZMod L))
      apply Finset.mem_image.mpr
      refine ⟨(m - n).val, ?_, ?_⟩
      · apply Finset.mem_range.mpr
        have hv : (m - n).val ≤ s := by exact_mod_cast hm
        exact Nat.lt_succ_of_le hv
      · simp only [ZMod.natCast_zmod_val]
        abel
  have hP : P.card ≤ s + 1 := by
    calc
      P.card ≤ (Finset.range (s + 1)).card := Finset.card_image_le
      _ = s + 1 := Finset.card_range _
  have hM : M.card ≤ s + 1 := by
    calc
      M.card ≤ (Finset.range (s + 1)).card := Finset.card_image_le
      _ = s + 1 := Finset.card_range _
  have hc :
      (Finset.univ.filter fun n : ZMod L =>
        shrinkCycleDist n m ≤ (s : ℝ)).card ≤ 2 * (s + 1) := by
    calc
      _ ≤ (P ∪ M).card := Finset.card_le_card hsub
      _ ≤ P.card + M.card := Finset.card_union_le P M
      _ ≤ (s + 1) + (s + 1) := add_le_add hP hM
      _ = 2 * (s + 1) := by omega
  have hcr :
      ((Finset.univ.filter fun n : ZMod L =>
        shrinkCycleDist n m ≤ (s : ℝ)).card : ℝ) ≤ 2 * ((s : ℝ) + 1) := by
    exact_mod_cast hc
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  nlinarith only [hcr, hsr]

private lemma shrinkCycleDist_step {L : ℕ} [NeZero L] (n m : ZMod L) :
    |shrinkCycleDist (n + 1) m - shrinkCycleDist n m| ≤ 1 := by
  by_cases hL : L = 1
  · subst L
    have hv : ∀ x : ZMod 1, x.val = 0 := by
      intro x
      have hx : x = 0 := Subsingleton.elim _ _
      simp [hx]
    simp [shrinkCycleDist, hv]
  · let x : ZMod L := n - m
    have hnext : n + 1 - m = x + 1 := by
      dsimp [x]
      abel
    have hrev : m - n = -x := by
      dsimp [x]
      abel
    have hnextrev : m - (n + 1) = -(x + 1) := by
      dsimp [x]
      abel
    have hval : (x + 1).val = (x.val + 1) % L := by
      rw [ZMod.val_add, ZMod.val_one'' hL]
    have hxl : x.val < L := ZMod.val_lt x
    have hnat :
        min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
          min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
      by_cases hx : x = 0
      · have hxv : x.val = 0 := by simp [hx]
        have hnxv : (-x).val = 0 := by simp [hx]
        have hyv : (x + 1).val = 1 := by
          rw [hx, zero_add, ZMod.val_one'' hL]
        rw [hxv, hnxv, hyv]
        omega
      · have hxpos : 0 < x.val := ZMod.val_pos.mpr hx
        have hnxv : (-x).val = L - x.val := by
          rw [ZMod.neg_val, if_neg hx]
        by_cases hy : x + 1 = 0
        · have hyv : (x + 1).val = 0 := by simp [hy]
          have hnyv : (-(x + 1)).val = 0 := by simp [hy]
          have hwrap : L ≤ x.val + 1 := by
            by_contra h
            have hlt : x.val + 1 < L := lt_of_not_ge h
            have heq : (x + 1).val = x.val + 1 := by
              rw [hval, Nat.mod_eq_of_lt hlt]
            omega
          rw [hyv, hnyv, hnxv]
          omega
        · have hypos : 0 < (x + 1).val := ZMod.val_pos.mpr hy
          have hnyv : (-(x + 1)).val = L - (x + 1).val := by
            rw [ZMod.neg_val, if_neg hy]
          have hlt : x.val + 1 < L := by
            by_contra h
            have heq : x.val + 1 = L := by omega
            have hzero : (x + 1).val = 0 := by
              rw [hval, heq, Nat.mod_self]
            omega
          have hyv : (x + 1).val = x.val + 1 := by
            rw [hval, Nat.mod_eq_of_lt hlt]
          rw [hnxv, hnyv, hyv]
          omega
    have hup :
        min ((x + 1).val : ℝ) ((-(x + 1)).val : ℝ) ≤
          min (x.val : ℝ) ((-x).val : ℝ) + 1 := by
      exact_mod_cast hnat.1
    have hlo :
        min (x.val : ℝ) ((-x).val : ℝ) ≤
          min ((x + 1).val : ℝ) ((-(x + 1)).val : ℝ) + 1 := by
      exact_mod_cast hnat.2
    unfold shrinkCycleDist
    rw [hnext, hrev, hnextrev]
    change |min ((x + 1).val : ℝ) ((-(x + 1)).val : ℝ) -
      min (x.val : ℝ) ((-x).val : ℝ)| ≤ 1
    apply abs_le.mpr
    constructor <;> linarith

private def shrinkHat {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (s : ℕ) (m n : ZMod L) : ℝ :=
  ‖g m‖ * max 0 (1 - shrinkCycleDist n m / (s : ℝ))

private lemma shrinkHat_nonneg {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (s : ℕ) (m n : ZMod L) :
    0 ≤ shrinkHat g s m n := by
  exact mul_nonneg (norm_nonneg _) (le_max_left _ _)

private lemma shrinkHat_le {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (s : ℕ) (m n : ZMod L) :
    shrinkHat g s m n ≤ ‖g m‖ := by
  have hd : 0 ≤ shrinkCycleDist n m / (s : ℝ) :=
    div_nonneg (shrinkCycleDist_nonneg n m) (Nat.cast_nonneg s)
  have hh : max 0 (1 - shrinkCycleDist n m / (s : ℝ)) ≤ 1 := by
    apply max_le
    · norm_num
    · linarith
  unfold shrinkHat
  calc
    ‖g m‖ * max 0 (1 - shrinkCycleDist n m / (s : ℝ)) ≤ ‖g m‖ * 1 :=
      mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ = ‖g m‖ := mul_one _

private lemma shrinkHat_zero_outside {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (s : ℕ) (m n : ZMod L) (hs : 1 ≤ s)
    (hn : ¬ shrinkCycleDist n m ≤ (s : ℝ)) :
    shrinkHat g s m n = 0 := by
  have hspos : 0 < (s : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs)
  have hd : (s : ℝ) ≤ shrinkCycleDist n m := (lt_of_not_ge hn).le
  have hfrac : 1 ≤ shrinkCycleDist n m / (s : ℝ) := by
    apply (le_div_iff₀ hspos).2
    simpa only [one_mul] using hd
  simp [shrinkHat, max_eq_left (sub_nonpos.mpr hfrac)]

private lemma shrink_max_lipschitz (x y : ℝ) :
    |max 0 x - max 0 y| ≤ |x - y| := by
  have hlo : -|x - y| ≤ x - y := neg_abs_le _
  have hup : x - y ≤ |x - y| := le_abs_self _
  have habs : 0 ≤ |x - y| := abs_nonneg _
  apply abs_le.mpr
  constructor
  · have hx₀ : 0 ≤ max 0 x := le_max_left _ _
    have hx : x ≤ max 0 x := le_max_right _ _
    have hh : max 0 y ≤ max 0 x + |x - y| := by
      apply max_le
      · linarith
      · linarith
    linarith
  · have hy₀ : 0 ≤ max 0 y := le_max_left _ _
    have hy : y ≤ max 0 y := le_max_right _ _
    have hh : max 0 x ≤ max 0 y + |x - y| := by
      apply max_le
      · linarith
      · linarith
    linarith

private lemma shrinkHat_step_bound {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (s : ℕ) (m n : ZMod L) (hs : 1 ≤ s) :
    |shrinkHat g s m (n + 1) - shrinkHat g s m n| ≤ ‖g m‖ / (s : ℝ) := by
  have hspos : 0 < (s : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs)
  have hh := shrink_max_lipschitz
    (1 - shrinkCycleDist (n + 1) m / (s : ℝ))
    (1 - shrinkCycleDist n m / (s : ℝ))
  have hid :
      (1 - shrinkCycleDist (n + 1) m / (s : ℝ)) -
          (1 - shrinkCycleDist n m / (s : ℝ)) =
        -((shrinkCycleDist (n + 1) m - shrinkCycleDist n m) / (s : ℝ)) := by
    ring
  rw [hid, abs_neg, abs_div, abs_of_pos hspos] at hh
  have hfrac :
      |shrinkCycleDist (n + 1) m - shrinkCycleDist n m| / (s : ℝ) ≤
        1 / (s : ℝ) :=
    div_le_div_of_nonneg_right (shrinkCycleDist_step n m) hspos.le
  have hh' := hh.trans hfrac
  unfold shrinkHat
  rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg (g m))]
  calc
    _ ≤ ‖g m‖ * (1 / (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hh' (norm_nonneg _)
    _ = ‖g m‖ / (s : ℝ) := by ring

private lemma shrinkHat_step_zero_outside {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (s : ℕ) (m n : ZMod L) (hs : 1 ≤ s)
    (hn : ¬ shrinkCycleDist n m ≤ (s : ℝ)) :
    shrinkHat g s m (n + 1) - shrinkHat g s m n = 0 := by
  have hspos : 0 < (s : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs)
  have hd : (s : ℝ) < shrinkCycleDist n m := lt_of_not_ge hn
  change (s : ℝ) < min ((n - m).val : ℝ) ((m - n).val : ℝ) at hd
  have hv := lt_min_iff.mp hd
  have hv₁ : s + 1 ≤ (n - m).val := by
    have hh : s < (n - m).val := by exact_mod_cast hv.1
    omega
  have hv₂ : s + 1 ≤ (m - n).val := by
    have hh : s < (m - n).val := by exact_mod_cast hv.2
    omega
  have hdlarge : (s : ℝ) + 1 ≤ shrinkCycleDist n m := by
    apply le_min
    · exact_mod_cast hv₁
    · exact_mod_cast hv₂
  have hstep := (abs_le.mp (shrinkCycleDist_step n m)).1
  have hnext : (s : ℝ) ≤ shrinkCycleDist (n + 1) m := by
    linarith only [hdlarge, hstep]
  have hfrac : 1 ≤ shrinkCycleDist (n + 1) m / (s : ℝ) := by
    apply (le_div_iff₀ hspos).2
    simpa only [one_mul] using hnext
  have hznext : shrinkHat g s m (n + 1) = 0 := by
    simp [shrinkHat, max_eq_left (sub_nonpos.mpr hfrac)]
  rw [hznext, shrinkHat_zero_outside g s m n hs hn, sub_self]

private lemma shrinkHat_mass {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (s : ℕ) (m : ZMod L) (hs : 1 ≤ s) :
    (∑ n, (shrinkHat g s m n) ^ 2) ≤ 4 * (s : ℝ) * ‖g m‖ ^ 2 := by
  classical
  let T : Finset (ZMod L) :=
    Finset.univ.filter fun n => shrinkCycleDist n m ≤ (s : ℝ)
  have hsum :
      (∑ n, (shrinkHat g s m n) ^ 2) =
        ∑ n ∈ T, (shrinkHat g s m n) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro n hn hnot
    have hn' : ¬ shrinkCycleDist n m ≤ (s : ℝ) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hnot
    rw [shrinkHat_zero_outside g s m n hs hn']
    norm_num
  calc
    (∑ n, (shrinkHat g s m n) ^ 2) =
        ∑ n ∈ T, (shrinkHat g s m n) ^ 2 := hsum
    _ ≤ ∑ n ∈ T, ‖g m‖ ^ 2 :=
      Finset.sum_le_sum (fun n hn =>
        shrink_square_mono (shrinkHat_nonneg g s m n) (shrinkHat_le g s m n))
    _ = (T.card : ℝ) * ‖g m‖ ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (s : ℝ) * ‖g m‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (shrinkCycleDist_ball_card m s hs) (sq_nonneg _)

private lemma shrinkHat_gradient {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (s : ℕ) (m : ZMod L) (hs : 1 ≤ s) :
    (∑ n, (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2) ≤
      4 / (s : ℝ) * ‖g m‖ ^ 2 := by
  classical
  have hspos : 0 < (s : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs)
  let T : Finset (ZMod L) :=
    Finset.univ.filter fun n => shrinkCycleDist n m ≤ (s : ℝ)
  have hsum :
      (∑ n, (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2) =
        ∑ n ∈ T, (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro n hn hnot
    have hn' : ¬ shrinkCycleDist n m ≤ (s : ℝ) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hnot
    rw [shrinkHat_step_zero_outside g s m n hs hn']
    norm_num
  have hpoint : ∀ n : ZMod L,
      (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2 ≤
        (‖g m‖ / (s : ℝ)) ^ 2 := by
    intro n
    have hh := shrink_square_mono
      (abs_nonneg (shrinkHat g s m (n + 1) - shrinkHat g s m n))
      (shrinkHat_step_bound g s m n hs)
    simpa only [sq_abs] using hh
  calc
    (∑ n, (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2) =
        ∑ n ∈ T, (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2 := hsum
    _ ≤ ∑ n ∈ T, (‖g m‖ / (s : ℝ)) ^ 2 :=
      Finset.sum_le_sum (fun n hn => hpoint n)
    _ = (T.card : ℝ) * (‖g m‖ / (s : ℝ)) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (s : ℝ) * (‖g m‖ / (s : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right (shrinkCycleDist_ball_card m s hs) (sq_nonneg _)
    _ = 4 / (s : ℝ) * ‖g m‖ ^ 2 := by
      field_simp [ne_of_gt hspos] <;> ring

private def shrinkProfile {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (S : Finset (ZMod L)) (s : ℕ) (n : ZMod L) : ℝ :=
  Real.sqrt (∑ m ∈ S, (shrinkHat g s m n) ^ 2)

private lemma shrinkProfile_nonneg {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (S : Finset (ZMod L)) (s : ℕ) (n : ZMod L) :
    0 ≤ shrinkProfile g S s n :=
  Real.sqrt_nonneg _

private lemma shrinkProfile_covers {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (S : Finset (ZMod L)) (s : ℕ)
    (n : ZMod L) (hn : n ∈ S) :
    ‖g n‖ ≤ shrinkProfile g S s n := by
  classical
  have hh : shrinkHat g s n n = ‖g n‖ := by
    norm_num [shrinkHat, shrinkCycleDist]
  have hsum :
      ‖g n‖ ^ 2 ≤ ∑ m ∈ S, (shrinkHat g s m n) ^ 2 := by
    calc
      ‖g n‖ ^ 2 = (shrinkHat g s n n) ^ 2 := by rw [hh]
      _ ≤ ∑ m ∈ S, (shrinkHat g s m n) ^ 2 :=
        Finset.single_le_sum
          (fun m (_ : m ∈ S) => sq_nonneg (shrinkHat g s m n)) hn
  have hsq :
      (shrinkProfile g S s n) ^ 2 =
        ∑ m ∈ S, (shrinkHat g s m n) ^ 2 := by
    exact Real.sq_sqrt (Finset.sum_nonneg (fun m hm => sq_nonneg _))
  have hp := shrinkProfile_nonneg g S s n
  nlinarith [norm_nonneg (g n)]

private lemma shrinkProfile_mass {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (S : Finset (ZMod L)) (s : ℕ) (hs : 1 ≤ s) :
    (∑ n, (shrinkProfile g S s n) ^ 2) ≤
      4 * (s : ℝ) * ∑ m ∈ S, ‖g m‖ ^ 2 := by
  classical
  calc
    (∑ n, (shrinkProfile g S s n) ^ 2) =
        ∑ n, ∑ m ∈ S, (shrinkHat g s m n) ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact Real.sq_sqrt (Finset.sum_nonneg (fun m hm => sq_nonneg _))
    _ = ∑ m ∈ S, ∑ n, (shrinkHat g s m n) ^ 2 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ m ∈ S, 4 * (s : ℝ) * ‖g m‖ ^ 2 :=
      Finset.sum_le_sum (fun m hm => shrinkHat_mass g s m hs)
    _ = 4 * (s : ℝ) * ∑ m ∈ S, ‖g m‖ ^ 2 := by
      rw [Finset.mul_sum]

private lemma shrink_sum_attach {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S.attach, f i.val) = ∑ i ∈ S, f i := by
  classical
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact i.property
  · intro i hi j hj hij
    exact Subtype.ext hij
  · intro i hi
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    exact Finset.mem_attach _ _
  · intro i hi
    rfl

private lemma shrinkProfile_step_sq {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (S : Finset (ZMod L)) (s : ℕ) (n : ZMod L) :
    (shrinkProfile g S s (n + 1) - shrinkProfile g S s n) ^ 2 ≤
      ∑ m ∈ S, (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2 := by
  classical
  let v : EuclideanSpace ℝ S :=
    WithLp.toLp 2 (fun m : S => shrinkHat g s (m : ZMod L) (n + 1))
  let w : EuclideanSpace ℝ S :=
    WithLp.toLp 2 (fun m : S => shrinkHat g s (m : ZMod L) n)
  have hv : ‖v‖ = shrinkProfile g S s (n + 1) := by
    simp [v, EuclideanSpace.norm_eq, shrinkProfile, Real.norm_eq_abs,
      sq_abs, Finset.sum_coe_sort, Finset.sum_attach]
    congr 1
    exact shrink_sum_attach S (fun m => (shrinkHat g s m (n + 1)) ^ 2)
  have hw : ‖w‖ = shrinkProfile g S s n := by
    simp [w, EuclideanSpace.norm_eq, shrinkProfile, Real.norm_eq_abs,
      sq_abs, Finset.sum_coe_sort, Finset.sum_attach]
    congr 1
    exact shrink_sum_attach S (fun m => (shrinkHat g s m n) ^ 2)
  have hnorm :
      |shrinkProfile g S s (n + 1) - shrinkProfile g S s n| ≤ ‖v - w‖ := by
    rw [← hv, ← hw]
    exact abs_norm_sub_norm_le v w
  calc
    (shrinkProfile g S s (n + 1) - shrinkProfile g S s n) ^ 2 ≤
        ‖v - w‖ ^ 2 := by
      simpa only [sq_abs] using
        shrink_square_mono
          (abs_nonneg (shrinkProfile g S s (n + 1) - shrinkProfile g S s n))
          hnorm
    _ = ∑ m ∈ S,
        (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, w, Real.norm_eq_abs, sq_abs, Finset.sum_coe_sort,
        Finset.sum_attach]
      exact shrink_sum_attach S
        (fun m => (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2)

private lemma shrinkProfile_gradient {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (S : Finset (ZMod L)) (s : ℕ) (hs : 1 ≤ s) :
    (∑ n, (shrinkProfile g S s (n + 1) - shrinkProfile g S s n) ^ 2) ≤
      4 / (s : ℝ) * ∑ m ∈ S, ‖g m‖ ^ 2 := by
  classical
  calc
    (∑ n, (shrinkProfile g S s (n + 1) - shrinkProfile g S s n) ^ 2) ≤
        ∑ n, ∑ m ∈ S,
          (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2 :=
      Finset.sum_le_sum (fun n hn => shrinkProfile_step_sq g S s n)
    _ = ∑ m ∈ S, ∑ n,
        (shrinkHat g s m (n + 1) - shrinkHat g s m n) ^ 2 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ m ∈ S, 4 / (s : ℝ) * ‖g m‖ ^ 2 :=
      Finset.sum_le_sum (fun m hm => shrinkHat_gradient g s m hs)
    _ = 4 / (s : ℝ) * ∑ m ∈ S, ‖g m‖ ^ 2 := by
      rw [Finset.mul_sum]

private lemma shrinkProfile_estimates {L : ℕ} [NeZero L]
    (g : ZMod L → ℂ) (S : Finset (ZMod L)) (s : ℕ) (hs : 1 ≤ s) :
    (∑ n, (shrinkProfile g S s (n + 1) - shrinkProfile g S s n) ^ 2) ≤
        4 / (s : ℝ) * ∑ m ∈ S, ‖g m‖ ^ 2 ∧
      (∑ n, (shrinkProfile g S s n) ^ 2) ≤
        4 * (s : ℝ) * ∑ m ∈ S, ‖g m‖ ^ 2 := by
  exact ⟨shrinkProfile_gradient g S s hs, shrinkProfile_mass g S s hs⟩

/-- The second step in the proof of Lemma A.6: a function `h` that vanishes at the ends of the dropped bonds, with
`|h| ≤ |g|`. -/
theorem shrink_step : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (π : ZMod L → ℂ) (g : ZMod L → ℂ) (D : Finset (ZMod L)) (s : ℕ)
    (δ : ℝ), (∀ n, ‖π n‖ = 1) → 2 ≤ L → 1 ≤ s → 0 < δ → δ ≤ 1 →
    ∃ h : ZMod L → ℂ, (∀ n ∈ ends D, h n = 0) ∧ (∀ n, ‖h n‖ ≤ ‖g n‖) ∧
      ∑ n, ‖dif π h n‖ ^ 2 ≤ (1 + δ) * ∑ n ∈ Dᶜ, ‖dif π g n‖ ^ 2 + C / (δ * s) * ∑ n ∈ ends D, ‖g n‖ ^ 2 ∧
      ∑ n, ‖g n - h n‖ ^ 2 ≤ C * s * ∑ n ∈ ends D, ‖g n‖ ^ 2 := by
  refine ⟨8, by norm_num, ?_⟩
  intro L inst π g D s δ hπ hL hs hδ hδ₁
  classical
  let a : ZMod L → ℝ := shrinkProfile g (ends D) s
  let B : ℝ := ∑ n ∈ ends D, ‖g n‖ ^ 2
  let h : ZMod L → ℂ := fun n => shrinkRadial (a n) (g n)
  have ha : ∀ n, 0 ≤ a n := fun n =>
    shrinkProfile_nonneg g (ends D) s n
  have hB : 0 ≤ B := by
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hspos : 0 < (s : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs)
  have hgrad :
      (∑ n, (a (n + 1) - a n) ^ 2) ≤ 4 / (s : ℝ) * B :=
    (shrinkProfile_estimates g (ends D) s hs).1
  have hmass :
      (∑ n, (a n) ^ 2) ≤ 4 * (s : ℝ) * B :=
    (shrinkProfile_estimates g (ends D) s hs).2
  have hzero : ∀ n ∈ ends D, h n = 0 := by
    intro n hn
    apply shrinkRadial_zero
    exact shrinkProfile_covers g (ends D) s n hn
  refine ⟨h, hzero, ?_, ?_, ?_⟩
  · intro n
    exact shrinkRadial_norm_le (a n) (g n) (ha n)
  · have hDzero : ∀ n ∈ D, dif π h n = 0 := by
      intro n hn
      have hnS : n ∈ ends D := by
        simp [ends, hn]
      have hnextS : n + 1 ∈ ends D := by
        simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and]
        right
        simpa using hn
      simp only [dif, hzero (n + 1) hnextS, hzero n hnS,
        smul_zero, sub_self]
    have hlocal : ∀ n,
        ‖dif π h n‖ ^ 2 ≤
          (1 + δ) * ‖dif π g n‖ ^ 2 +
            (2 / δ) * (a (n + 1) - a n) ^ 2 := by
      intro n
      have hphase :
          π n • h n = shrinkRadial (a n) (π n • g n) := by
        dsimp only [h]
        simpa only [smul_eq_mul] using
          (shrinkRadial_mul (a n) (π n) (g n) (hπ n)).symm
      have hnorm :
          ‖dif π h n‖ ≤ ‖dif π g n‖ + |a (n + 1) - a n| := by
        change ‖shrinkRadial (a (n + 1)) (g (n + 1)) - π n • h n‖ ≤
          ‖g (n + 1) - π n • g n‖ + |a (n + 1) - a n|
        rw [hphase]
        exact shrinkRadial_joint (a (n + 1)) (a n)
          (g (n + 1)) (π n • g n) (ha (n + 1)) (ha n)
      have ht := shrink_square_estimate δ
        ‖dif π g n‖ |a (n + 1) - a n| ‖dif π h n‖
        hδ hδ₁ (norm_nonneg _) hnorm
      simpa only [sq_abs] using ht
    have hsum :
        (∑ n, ‖dif π h n‖ ^ 2) =
          ∑ n ∈ Dᶜ, ‖dif π h n‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro n hn hnot
      have hnD : n ∈ D := by simpa using hnot
      simp [hDzero n hnD]
    have hsubset :
        (∑ n ∈ Dᶜ, (a (n + 1) - a n) ^ 2) ≤
          ∑ n, (a (n + 1) - a n) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro n hn hnot
      exact sq_nonneg _
    have hcoef :
        (2 / δ) * (4 / (s : ℝ) * B) =
          8 / (δ * (s : ℝ)) * B := by
      field_simp [ne_of_gt hδ, ne_of_gt hspos] <;> ring
    have h2δ : (0 : ℝ) ≤ 2 / δ :=
      div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ.le
    calc
      (∑ n, ‖dif π h n‖ ^ 2) =
          ∑ n ∈ Dᶜ, ‖dif π h n‖ ^ 2 := hsum
      _ ≤ ∑ n ∈ Dᶜ,
          ((1 + δ) * ‖dif π g n‖ ^ 2 +
            (2 / δ) * (a (n + 1) - a n) ^ 2) :=
        Finset.sum_le_sum (fun n hn => hlocal n)
      _ = (1 + δ) * (∑ n ∈ Dᶜ, ‖dif π g n‖ ^ 2) +
          (2 / δ) * (∑ n ∈ Dᶜ, (a (n + 1) - a n) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 + δ) * (∑ n ∈ Dᶜ, ‖dif π g n‖ ^ 2) +
          (2 / δ) * (∑ n, (a (n + 1) - a n) ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsubset h2δ)
      _ ≤ (1 + δ) * (∑ n ∈ Dᶜ, ‖dif π g n‖ ^ 2) +
          (2 / δ) * (4 / (s : ℝ) * B) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad h2δ)
      _ = (1 + δ) * (∑ n ∈ Dᶜ, ‖dif π g n‖ ^ 2) +
          8 / (δ * (s : ℝ)) * B := by rw [hcoef]
  · calc
      (∑ n, ‖g n - h n‖ ^ 2) ≤ ∑ n, (a n) ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        change ‖g n - shrinkRadial (a n) (g n)‖ ^ 2 ≤ (a n) ^ 2
        exact shrink_square_mono (norm_nonneg _)
          (shrinkRadial_sub_le (a n) (g n) (ha n))
      _ ≤ 4 * (s : ℝ) * B := hmass
      _ ≤ 8 * (s : ℝ) * B := by
        have hh : 0 ≤ (s : ℝ) * B :=
          mul_nonneg (Nat.cast_nonneg s) hB
        nlinarith only [hh]

end HubbardTexture
