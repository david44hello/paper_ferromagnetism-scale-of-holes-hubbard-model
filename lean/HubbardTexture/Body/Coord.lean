-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Wall.Defs

/-! # Coordinates along a line: the cells, their lengths and the walls between them -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

theorem lenCell_bounds (l L i : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (hi : i < L / l) :
    l ≤ lenCell l L i ∧ lenCell l L i < 2 * l := by
  have h1 : L / l * l ≤ L := Nat.div_mul_le_self L l
  have h2 : L < L / l * l + l := Nat.lt_div_mul_add (by omega)
  have h3 : (L / l - 1) * l + l = L / l * l := by
    have : L / l - 1 + 1 = L / l := by omega
    calc (L / l - 1) * l + l = (L / l - 1 + 1) * l := by ring
      _ = _ := by rw [this]
  unfold lenCell
  split_ifs <;> omega

omit [NeZero L] in
private lemma idx_val (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : T3 L) (a : Fin 3) :
    (cellIdx l v x a).val = min ((x a - v a).val / l) (L / l - 1) := by
  have h1 : 1 ≤ L / l := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h2 : L / l ≤ L := Nat.div_le_self L l
  exact ZMod.val_cast_of_lt (by omega)

theorem cellIdx_val_lt (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : T3 L) (a : Fin 3) : (cellIdx l v x a).val < L / l := by
  have h1 : 1 ≤ L / l := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  rw [idx_val l hl hL]
  omega

theorem cellPos_lt (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v : T3 L) (a : Fin 3) (x : T3 L) :
    cellPos l v a x < lenCell l L (cellIdx l v x a).val := by
  have h1 : 1 ≤ L / l := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hX : (x a - v a).val < L := ZMod.val_lt _
  unfold cellPos lenCell
  rw [idx_val l hl hL]
  generalize (x a - v a).val = X at hX ⊢
  have h2 : X < X / l * l + l := Nat.lt_div_mul_add (by omega)
  have h3 : X / l * l ≤ X := Nat.div_mul_le_self X l
  rcases le_or_gt (L / l - 1) (X / l) with h | h
  · rw [min_eq_right h]
    have h4 : (L / l - 1) * l ≤ X / l * l := Nat.mul_le_mul_right l h
    split_ifs <;> omega
  · rw [min_eq_left h.le]
    split_ifs <;> omega

/-- The step on the numbers of the cells and on the positions, as natural numbers. -/
private lemma nat_step (l L X : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (hX : X < L) :
    (min (X / l) (L / l - 1) = min ((X + 1) % L / l) (L / l - 1) ∧
        (X + 1) % L - min ((X + 1) % L / l) (L / l - 1) * l = X - min (X / l) (L / l - 1) * l + 1) ∨
      (min (X / l) (L / l - 1) ≠ min ((X + 1) % L / l) (L / l - 1) ∧
        X - min (X / l) (L / l - 1) * l + 1 = lenCell l L (min (X / l) (L / l - 1)) ∧
        (X + 1) % L - min ((X + 1) % L / l) (L / l - 1) * l = 0 ∧
        min ((X + 1) % L / l) (L / l - 1) = (if min (X / l) (L / l - 1) + 1 < L / l then min (X / l) (L / l - 1) + 1 else 0) ∧
        min (X / l) (L / l - 1) = (if min ((X + 1) % L / l) (L / l - 1) = 0 then L / l - 1 else
          min ((X + 1) % L / l) (L / l - 1) - 1)) := by
  have hq : 2 ≤ L / l := (Nat.le_div_iff_mul_le (by omega)).2 hL
  have h1 : L / l * l ≤ L := Nat.div_mul_le_self L l
  have h3 : (L / l - 1) * l + l = L / l * l := by
    have : L / l - 1 + 1 = L / l := by omega
    calc (L / l - 1) * l + l = (L / l - 1 + 1) * l := by ring
      _ = _ := by rw [this]
  have h4 : X < X / l * l + l := Nat.lt_div_mul_add (by omega)
  have h5 : X / l * l ≤ X := Nat.div_mul_le_self X l
  rcases Nat.lt_or_ge (X + 1) L with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    rcases le_or_gt (L / l - 1) (X / l) with h | h
    · have h6 : X / l ≤ (X + 1) / l := Nat.div_le_div_right (by omega)
      have h7 : (L / l - 1) * l ≤ X / l * l := Nat.mul_le_mul_right l h
      rw [min_eq_right h, min_eq_right (h.trans h6)]
      left
      omega
    · by_cases hd : l ∣ X + 1
      · have h6 : (X + 1) / l = X / l + 1 := by rw [Nat.succ_div, ite_eq_left hd]
        have h7 : (X / l + 1) * l = X + 1 := by rw [← h6]; exact Nat.div_mul_cancel hd
        have h8 : (X / l + 1) * l = X / l * l + l := by ring
        rw [h6]
        clear h6
        unfold lenCell
        generalize X / l = k at *
        generalize L / l = q at *
        rw [min_eq_left h.le, min_eq_left (by omega : k + 1 ≤ q - 1)]
        right
        rw [ite_eq_right (by omega : ¬k + 1 = q), ite_eq_left (by omega : k + 1 < q), ite_eq_right (by omega : ¬k + 1 = 0)]
        omega
      · have h6 : (X + 1) / l = X / l := by rw [Nat.succ_div, ite_eq_right hd, add_zero]
        rw [h6]
        left
        rw [min_eq_left h.le]
        omega
  · have hXL : X + 1 = L := by omega
    have h6 : L / l - 1 ≤ X / l := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    rw [hXL, Nat.mod_self, Nat.zero_div, min_eq_right h6, min_eq_left (Nat.zero_le _)]
    right
    unfold lenCell
    rw [ite_eq_left (by omega : L / l - 1 + 1 = L / l), ite_eq_right (by omega : ¬L / l - 1 + 1 < L / l), ite_eq_left rfl]
    omega

private lemma natCast_val' (z : ZMod L) (n : ℕ) (h : z.val = n) : z = (n : ZMod L) := by
  rw [← h, ZMod.natCast_zmod_val]

/-- One step in the direction `a`: inside a cell, or across a wall. -/
theorem cell_step (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T3 L) (a : Fin 3) (x : T3 L) :
    (cellIdx l v x = cellIdx l v (x + ee a) ∧ cellPos l v a (x + ee a) = cellPos l v a x + 1) ∨
      (cellIdx l v x ≠ cellIdx l v (x + ee a) ∧ cellPos l v a x + 1 = lenCell l L (cellIdx l v x a).val ∧
        cellPos l v a (x + ee a) = 0 ∧ cellIdx l v (x + ee a) = nxtCell l (cellIdx l v x) a ∧
        cellIdx l v x = prvCell l (cellIdx l v (x + ee a)) a) := by
  have hL1 : l ≤ L := by omega
  have hstep : ((x + ee a : T3 L) a - v a).val = ((x a - v a).val + 1) % L := by
    have h1 : (x + ee a : T3 L) a - v a = (x a - v a) + 1 := by
      simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    rw [h1, ZMod.val_add, ZMod.val_one'' (by omega)]
  have hother : ∀ j, j ≠ a → cellIdx l v (x + ee a) j = cellIdx l v x j := by
    intro j hj
    simp [cellIdx, Pi.single_eq_of_ne hj]
  have h0 := nat_step l L (x a - v a).val hl hL (ZMod.val_lt _)
  have i1 := idx_val l hl hL1 v x a
  have i2 := idx_val l hl hL1 v (x + ee a) a
  rw [hstep] at i2
  unfold cellPos
  rw [hstep]
  rw [← i1, ← i2] at h0
  rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
  · left
    refine ⟨?_, h2⟩
    funext j
    by_cases hj : j = a
    · subst hj
      exact ZMod.val_injective L h1
    · exact (hother j hj).symm
  · right
    refine ⟨fun h => h1 (by rw [h]), h2, h3, ?_, ?_⟩
    · funext j
      unfold nxtCell
      by_cases hj : j = a
      · subst hj
        rw [Function.update_self]
        split_ifs at h4 ⊢ with hc
        · exact natCast_val' _ _ h4
        · simpa using natCast_val' _ _ h4
      · rw [Function.update_of_ne hj, hother j hj]
    · funext j
      unfold prvCell
      by_cases hj : j = a
      · subst hj
        rw [Function.update_self]
        split_ifs at h5 ⊢ with hc
        · exact natCast_val' _ _ h5
        · exact natCast_val' _ _ h5
      · rw [Function.update_of_ne hj, hother j hj]

omit [NeZero L] in
private lemma cast_val_lt (l n : ℕ) (_ : 1 ≤ l) (hn : n < L / l) : ((n : ℕ) : ZMod L).val = n :=
  ZMod.val_cast_of_lt (hn.trans_le (Nat.div_le_self L l))

theorem nxt_prv (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v x : T3 L) (a : Fin 3) :
    nxtCell l (prvCell l (cellIdx l v x) a) a = cellIdx l v x := by
  have hq : 2 ≤ L / l := (Nat.le_div_iff_mul_le (by omega)).2 hL
  have hi := cellIdx_val_lt l hl (by omega) v x a
  funext j
  unfold nxtCell prvCell
  by_cases hj : j = a
  · subst hj
    simp only [Function.update_self]
    by_cases h0 : (cellIdx l v x j).val = 0
    · rw [ite_eq_left h0, cast_val_lt l _ hl (by omega), ite_eq_right (by omega)]
      simpa using (natCast_val' _ _ h0).symm
    · rw [ite_eq_right h0, cast_val_lt l _ hl (by omega), ite_eq_left (by omega)]
      exact (natCast_val' _ _ (by omega)).symm
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

/-- The next and the previous cell have a number less than `L / l`. -/
theorem nxt_prv_val_lt (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T3 L) (a : Fin 3) (hI : (I a).val < L / l) :
    (nxtCell l I a a).val < L / l ∧ (prvCell l I a a).val < L / l := by
  unfold nxtCell prvCell
  simp only [Function.update_self]
  constructor
  · split_ifs with h
    · rw [cast_val_lt l _ hl h]
      exact h
    · rw [ZMod.val_zero]
      omega
  · split_ifs with h
    · rw [cast_val_lt l _ hl (by omega)]
      omega
    · rw [cast_val_lt l _ hl (by omega)]
      omega

/-- The distance of the planes in the middle of two consecutive cells is at least `l`. -/
theorem gapLen_ge (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T3 L) (a : Fin 3) (hI : (I a).val < L / l) : l ≤ gapLen l I a := by
  have h1 := lenCell_bounds l L _ hl hL hI
  have h2 := lenCell_bounds l L _ hl hL (nxt_prv_val_lt l hl hL I a hI).1
  unfold gapLen
  omega

end HubbardTexture
