-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Body.Labels
public import HubbardDoping.Body.Windows
public import HubbardDoping.Body.Pauli

/-! # Cells on the torus and the classes of bonds -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Body

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory Classical HubbardDoping.Spin

variable {d L : ℕ} [NeZero L]

/-- The cell of a site: every coordinate circle is divided into `L / l` intervals of length `l`, the last one longer, with
a length below `2 l`. The partition is translated by `v`. A cell is named by a point of the torus. -/
def cellIdx (l : ℕ) (v x : Tor d L) : Tor d L := fun j => ((min ((x j - v j).val / l) (L / l - 1) : ℕ) : ZMod L)

/-- All sites of the cell `i`. -/
def fullCell (l : ℕ) (v i : Tor d L) : Finset (Tor d L) := Finset.univ.filter fun y => cellIdx l v y = i

/-- `y` lies within distance `r` of `x` in the maximum norm. -/
def Near (r : ℕ) (x y : Tor d L) : Prop := ∃ u : Fin d → ℤ, (∀ j, |u j| ≤ r) ∧ y = x + fun j => (u j : ZMod L)

private lemma cell_quotient_pos (l n : ℕ) (hl : 1 ≤ l) (hn : l ≤ n) :
    1 ≤ n / l := by
  exact (Nat.le_div_iff_mul_le (show 0 < l by omega)).2 (by simpa using hn)

private lemma cellIndex_lt (l n a : ℕ) (hn : 0 < n) :
    min (a / l) (n / l - 1) < n := by
  have hq := Nat.div_le_self n l
  have hm := min_le_right (a / l) (n / l - 1)
  omega

private lemma cellIndex_bounds (l n a : ℕ) (hl : 1 ≤ l) (hn : l ≤ n)
    (ha : a < n) :
    min (a / l) (n / l - 1) * l ≤ a ∧
      a < min (a / l) (n / l - 1) * l + 2 * l := by
  have har := Nat.mod_lt a (show 0 < l by omega)
  have had := Nat.mod_add_div a l
  have hnr := Nat.mod_lt n (show 0 < l by omega)
  have hnd := Nat.mod_add_div n l
  constructor
  · exact le_trans
      (Nat.mul_le_mul_right l (min_le_left (a / l) (n / l - 1)))
      (Nat.div_mul_le_self a l)
  · by_cases hq : a / l ≤ n / l - 1
    · rw [min_eq_left hq]
      nlinarith
    · rw [min_eq_right (show n / l - 1 ≤ a / l by omega)]
      have hpos := cell_quotient_pos l n hl hn
      have hcap : n / l = (n / l - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      rw [hcap] at hnd
      nlinarith

private lemma cellIndex_eq_of_cast_eq (l a b : ℕ)
    (h : ((min (a / l) (L / l - 1) : ℕ) : ZMod L) =
      ((min (b / l) (L / l - 1) : ℕ) : ZMod L)) :
    min (a / l) (L / l - 1) = min (b / l) (L / l - 1) := by
  have ha := cellIndex_lt l L a (NeZero.pos L)
  have hb := cellIndex_lt l L b (NeZero.pos L)
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
    congrArg (fun z : ZMod L => z.val) h

private lemma coordinate_cell_card (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : ZMod L) :
    l ≤ (Finset.univ.filter fun y : ZMod L =>
      ((min ((y - v).val / l) (L / l - 1) : ℕ) : ZMod L) =
        ((min ((x - v).val / l) (L / l - 1) : ℕ) : ZMod L)).card ∧
    (Finset.univ.filter fun y : ZMod L =>
      ((min ((y - v).val / l) (L / l - 1) : ℕ) : ZMod L) =
        ((min ((x - v).val / l) (L / l - 1) : ℕ) : ZMod L)).card ≤ 2 * l := by
  let s : Finset (ZMod L) := Finset.univ.filter fun y =>
    ((min ((y - v).val / l) (L / l - 1) : ℕ) : ZMod L) =
      ((min ((x - v).val / l) (L / l - 1) : ℕ) : ZMod L)
  let k : ℕ := min ((x - v).val / l) (L / l - 1)
  let f : ZMod L → ℕ := fun y => (y - v).val
  have hlpos : 0 < l := by omega
  have hN : 1 ≤ L / l := cell_quotient_pos l L hl hL
  have hk : k ≤ L / l - 1 := min_le_right _ _
  have hkl : k * l + l ≤ L := by
    calc
      k * l + l = (k + 1) * l := by ring
      _ ≤ (L / l - 1 + 1) * l :=
        Nat.mul_le_mul_right l (Nat.add_le_add_right hk 1)
      _ = (L / l) * l := by rw [Nat.sub_add_cancel hN]
      _ ≤ L := Nat.div_mul_le_self L l
  have hf : Function.Injective f := by
    intro y z h
    have hz : y - v = z - v := ZMod.val_injective L h
    have hh := congrArg (fun w : ZMod L => w + v) hz
    simpa using hh
  have hcard : (s.image f).card = s.card :=
    Finset.card_image_of_injective s hf
  have hlo : Finset.Ico (k * l) (k * l + l) ⊆ s.image f := by
    intro b hb
    obtain ⟨hb₀, hb₁⟩ := Finset.mem_Ico.mp hb
    have hbL : b < L := lt_of_lt_of_le hb₁ hkl
    have hq₀ : k ≤ b / l := (Nat.le_div_iff_mul_le hlpos).2 hb₀
    have hq₁ : b / l < k + 1 := by
      apply (Nat.div_lt_iff_lt_mul hlpos).2
      simpa only [Nat.add_mul, one_mul] using hb₁
    have hq : b / l = k := le_antisymm (Nat.le_of_lt_succ hq₁) hq₀
    have hval : (((b : ZMod L) + v) - v).val = b := by
      simp only [add_sub_cancel_right, ZMod.val_natCast, Nat.mod_eq_of_lt hbL]
    have hmem : (b : ZMod L) + v ∈ s := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change ((min ((((b : ZMod L) + v) - v).val / l) (L / l - 1) : ℕ) :
        ZMod L) = (k : ZMod L)
      rw [hval, hq, min_eq_left hk]
    exact Finset.mem_image.mpr ⟨(b : ZMod L) + v, hmem, hval⟩
  have hhi : s.image f ⊆ Finset.Ico (k * l) (k * l + 2 * l) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have heq : min ((y - v).val / l) (L / l - 1) = k :=
      cellIndex_eq_of_cast_eq l ((y - v).val) ((x - v).val)
        (Finset.mem_filter.mp hy).2
    obtain ⟨hy₀, hy₁⟩ := cellIndex_bounds l L ((y - v).val)
      hl hL (ZMod.val_lt _)
    rw [heq] at hy₀ hy₁
    exact Finset.mem_Ico.mpr ⟨hy₀, hy₁⟩
  change l ≤ s.card ∧ s.card ≤ 2 * l
  constructor
  · calc
      l = (Finset.Ico (k * l) (k * l + l)).card := by simp
      _ ≤ (s.image f).card := Finset.card_le_card hlo
      _ = s.card := hcard
  · calc
      s.card = (s.image f).card := hcard.symm
      _ ≤ (Finset.Ico (k * l) (k * l + 2 * l)).card :=
        Finset.card_le_card hhi
      _ = 2 * l := by simp

theorem card_fullCell (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : Tor d L) :
    l ^ d ≤ (fullCell l v (cellIdx l v x)).card ∧ (fullCell l v (cellIdx l v x)).card ≤ (2 * l) ^ d := by
  let s : Fin d → Finset (ZMod L) := fun j =>
    Finset.univ.filter fun y =>
      ((min ((y - v j).val / l) (L / l - 1) : ℕ) : ZMod L) =
        ((min ((x j - v j).val / l) (L / l - 1) : ℕ) : ZMod L)
  have hcell : fullCell l v (cellIdx l v x) = Fintype.piFinset s := by
    ext y
    simp [fullCell, s, cellIdx, funext_iff]
  have hcard : (fullCell l v (cellIdx l v x)).card =
      ∏ j : Fin d, (s j).card := by
    rw [hcell, Fintype.card_piFinset]
  simp only [hcard]
  constructor
  · calc
      l ^ d = ∏ _j : Fin d, l := by simp
      _ ≤ ∏ j : Fin d, (s j).card := by
        apply Finset.prod_le_prod'
        intro j hj
        exact (coordinate_cell_card l hl hL (v j) (x j)).1
  · calc
      (∏ j : Fin d, (s j).card) ≤ ∏ _j : Fin d, 2 * l := by
        apply Finset.prod_le_prod'
        intro j hj
        exact (coordinate_cell_card l hl hL (v j) (x j)).2
      _ = (2 * l) ^ d := by simp

private lemma cellIndex_distance (l n a b : ℕ) (hl : 1 ≤ l) (hn : l ≤ n)
    (ha : a < n) (hb : b < n)
    (h : min (a / l) (n / l - 1) = min (b / l) (n / l - 1)) :
    |(a : ℤ) - (b : ℤ)| ≤ ((2 * l : ℕ) : ℤ) := by
  obtain ⟨ha₀, ha₁⟩ := cellIndex_bounds l n a hl hn ha
  obtain ⟨hb₀, hb₁⟩ := cellIndex_bounds l n b hl hn hb
  rw [← h] at hb₀ hb₁
  have hab : a ≤ b + 2 * l := by omega
  have hba : b ≤ a + 2 * l := by omega
  have hab' : (a : ℤ) ≤ (b : ℤ) + ((2 * l : ℕ) : ℤ) := by
    exact_mod_cast hab
  have hba' : (b : ℤ) ≤ (a : ℤ) + ((2 * l : ℕ) : ℤ) := by
    exact_mod_cast hba
  apply abs_le.mpr
  constructor <;> omega

theorem near_of_same_cell (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x y : Tor d L) (h : cellIdx l v x = cellIdx l v y) :
    Near (2 * l) x y := by
  refine ⟨fun j => ((y j - v j).val : ℤ) - ((x j - v j).val : ℤ), ?_, ?_⟩
  · intro j
    have hij := cellIndex_eq_of_cast_eq l
      ((x j - v j).val) ((y j - v j).val) (congrFun h j)
    exact cellIndex_distance l L ((y j - v j).val) ((x j - v j).val)
      hl hL (ZMod.val_lt _) (ZMod.val_lt _) hij.symm
  · funext j
    change y j = x j +
      ((((y j - v j).val : ℤ) - ((x j - v j).val : ℤ) : ℤ) : ZMod L)
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    abel

private lemma zmod_val_add_nat (z : ZMod L) (n : ℕ) :
    (z + (n : ZMod L)).val = (z.val + n) % L := by
  have hz : z + (n : ZMod L) = ((z.val + n : ℕ) : ZMod L) := by
    simp
  simpa only [ZMod.val_natCast] using congrArg (fun w : ZMod L => w.val) hz

private lemma cell_wall_coordinate (l : ℕ) (v x : Tor d L) (a : Fin d)
    (h : cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)) :
    min ((x a - v a).val / l) (L / l - 1) ≠
      min ((((x a - v a).val + 1) % L) / l) (L / l - 1) := by
  have ha : cellIdx l v x a ≠ cellIdx l v (x + Pi.single a 1) a := by
    intro he
    apply h
    funext j
    by_cases hj : j = a
    · subst j
      exact he
    · simp [cellIdx, Pi.add_apply, hj, Ne.symm hj]
  have hs : (x + Pi.single a 1 : Tor d L) a - v a =
      (x a - v a) + 1 := by
    simp only [Pi.add_apply, Pi.single_eq_same]
    ring
  have hv : ((x a - v a) + (1 : ZMod L)).val =
      ((x a - v a).val + 1) % L := by
    simpa only [Nat.cast_one] using zmod_val_add_nat (x a - v a) 1
  change ((min ((x a - v a).val / l) (L / l - 1) : ℕ) : ZMod L) ≠
    ((min (((x + Pi.single a 1 : Tor d L) a - v a).val / l) (L / l - 1) : ℕ) :
      ZMod L) at ha
  rw [hs, hv] at ha
  intro he
  apply ha
  exact congrArg (fun n : ℕ => (n : ZMod L)) he

private lemma nat_wall_endpoint (l n b : ℕ) (hl : 1 ≤ l) (hn : l ≤ n)
    (hb : b < n)
    (h : min (b / l) (n / l - 1) ≠
      min (((b + 1) % n) / l) (n / l - 1)) :
    l ≤ b + 1 ∧
      (b + 1 = n ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n / l - 1 ∧ b + 1 = k * l) := by
  by_cases hwrap : b + 1 = n
  · exact ⟨by omega, Or.inl hwrap⟩
  · have hnext : b + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hnext] at h
    have hqne : b / l ≠ (b + 1) / l := by
      intro he
      apply h
      rw [he]
    have hmono : b / l ≤ (b + 1) / l :=
      Nat.div_le_div_right (show b ≤ b + 1 by omega)
    have hstrict : b / l + 1 ≤ (b + 1) / l := by omega
    have hm : (b / l + 1) * l ≤ ((b + 1) / l) * l :=
      Nat.mul_le_mul_right l hstrict
    have hr₀ := Nat.mod_lt b (show 0 < l by omega)
    have hd₀ := Nat.mod_add_div b l
    rw [Nat.mul_comm l (b / l)] at hd₀
    have hupper : b + 1 ≤ (b / l) * l + l := by omega
    have heq : b + 1 = ((b + 1) / l) * l := by
      apply le_antisymm
      · calc
          b + 1 ≤ (b / l) * l + l := hupper
          _ = (b / l + 1) * l := by ring
          _ ≤ ((b + 1) / l) * l := hm
      · exact Nat.div_mul_le_self (b + 1) l
    have hstep : (b + 1) / l = b / l + 1 := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < l by omega)
      apply le_antisymm
      · calc
          ((b + 1) / l) * l = b + 1 := heq.symm
          _ ≤ (b / l) * l + l := hupper
          _ = (b / l + 1) * l := by ring
      · exact hm
    have hcap : (b + 1) / l ≤ n / l - 1 := by
      by_contra hh
      have hlt : n / l - 1 < (b + 1) / l := lt_of_not_ge hh
      have hq₀ : n / l - 1 ≤ b / l := by
        rw [hstep] at hlt
        exact Nat.le_of_lt_succ hlt
      have hq₁ : n / l - 1 ≤ (b + 1) / l := le_of_lt hlt
      exact h (by rw [min_eq_right hq₀, min_eq_right hq₁])
    have hk : 1 ≤ (b + 1) / l := by
      rw [hstep]
      exact Nat.succ_le_succ (Nat.zero_le _)
    have hstart : l ≤ b + 1 := by
      calc
        l = 1 * l := by simp
        _ ≤ ((b + 1) / l) * l := Nat.mul_le_mul_right l hk
        _ = b + 1 := heq.symm
    exact ⟨hstart, Or.inr ⟨(b + 1) / l, hk, hcap, heq⟩⟩

private lemma coordinate_wall_card (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (x : ZMod L) :
    (Finset.univ.filter fun t : ZMod L =>
      min ((x - t).val / l) (L / l - 1) ≠
        min ((((x - t).val + 1) % L) / l) (L / l - 1)).card ≤ L / l := by
  let w : Finset (ZMod L) := Finset.univ.filter fun t =>
    min ((x - t).val / l) (L / l - 1) ≠
      min ((((x - t).val + 1) % L) / l) (L / l - 1)
  let f : ZMod L → ℕ := fun t => (x - t).val
  let e : ℕ → ℕ := fun k => if k = 0 then L - 1 else k * l - 1
  let endpoints : Finset ℕ := (Finset.range (L / l)).image e
  have hln : l ≤ L := by omega
  have hN : 1 ≤ L / l := cell_quotient_pos l L hl hln
  have hpred : L / l - 1 < L / l := Nat.sub_lt hN (by decide)
  have hf : Function.Injective f := by
    intro t t' h
    have hz : x - t = x - t' := ZMod.val_injective L h
    linear_combination -hz
  have hsub : w.image f ⊆ endpoints := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
    have ht' : min ((x - t).val / l) (L / l - 1) ≠
        min ((((x - t).val + 1) % L) / l) (L / l - 1) :=
      (Finset.mem_filter.mp ht).2
    obtain ⟨hstart, hends⟩ :=
      nat_wall_endpoint l L ((x - t).val) hl hln (ZMod.val_lt _) ht'
    change (x - t).val ∈ (Finset.range (L / l)).image e
    apply Finset.mem_image.mpr
    rcases hends with htop | ⟨k, hk, hkcap, hkeq⟩
    · refine ⟨0, Finset.mem_range.mpr hN, ?_⟩
      simp only [e, if_pos rfl]
      omega
    · refine ⟨k, Finset.mem_range.mpr (lt_of_le_of_lt hkcap hpred), ?_⟩
      have hk0 : k ≠ 0 := by omega
      simp only [e, if_neg hk0]
      omega
  change w.card ≤ L / l
  calc
    w.card = (w.image f).card := (Finset.card_image_of_injective w hf).symm
    _ ≤ endpoints.card := Finset.card_le_card hsub
    _ ≤ (Finset.range (L / l)).card := Finset.card_image_le
    _ = L / l := Finset.card_range _

private lemma wall_card_le (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (x : Tor d L) (a : Fin d) :
    (Finset.univ.filter fun v : Tor d L =>
      cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card ≤
        (L / l) * L ^ (d - 1) := by
  let w : Finset (ZMod L) := Finset.univ.filter fun t =>
    min ((x a - t).val / l) (L / l - 1) ≠
      min ((((x a - t).val + 1) % L) / l) (L / l - 1)
  let s : Fin d → Finset (ZMod L) := fun j =>
    if j = a then w else Finset.univ
  have hw : w.card ≤ L / l := coordinate_wall_card l hl hL (x a)
  have hsub :
      (Finset.univ.filter fun v : Tor d L =>
        cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)) ⊆
          Fintype.piFinset s := by
    intro v hv
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hj : j = a
    · subst j
      simp only [s, if_pos rfl]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, cell_wall_coordinate l v x a (Finset.mem_filter.mp hv).2⟩
    · simp [s, hj]
  have hrest :
      (∏ j ∈ (Finset.univ : Finset (Fin d)).erase a, (s j).card) =
        L ^ (d - 1) := by
    calc
      (∏ j ∈ (Finset.univ : Finset (Fin d)).erase a, (s j).card) =
          ∏ _j ∈ (Finset.univ : Finset (Fin d)).erase a, L := by
        apply Finset.prod_congr rfl
        intro j hj
        have hja : j ≠ a := by
          intro he
          subst j
          simpa using hj
        simp [s, hja]
      _ = L ^ (d - 1) := by
        simp only [Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
  calc
    (Finset.univ.filter fun v : Tor d L =>
        cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card
        ≤ (Fintype.piFinset s).card := Finset.card_le_card hsub
    _ = ∏ j : Fin d, (s j).card := by rw [Fintype.card_piFinset]
    _ = (s a).card *
        (∏ j ∈ (Finset.univ : Finset (Fin d)).erase a, (s j).card) := by
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ a)).symm
    _ = w.card * L ^ (d - 1) := by
      rw [hrest]
      simp only [s, if_pos rfl]
    _ ≤ (L / l) * L ^ (d - 1) := Nat.mul_le_mul_right _ hw

/-- For a given bond the fraction of the translations for which it is a wall bond is at most `1 / l`. -/
theorem wall_fraction (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (x : Tor d L) (a : Fin d) :
    ((Finset.univ.filter fun v : Tor d L => cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card : ℝ) ≤
      (L : ℝ) ^ d / l := by
  have hc := wall_card_le l hl hL x a
  have hd : d - 1 + 1 = d := by
    have := a.isLt
    omega
  have hpow : L * L ^ (d - 1) = L ^ d := by
    calc
      L * L ^ (d - 1) = L ^ (d - 1) * L := Nat.mul_comm _ _
      _ = L ^ (d - 1 + 1) := (pow_succ L (d - 1)).symm
      _ = L ^ d := by rw [hd]
  have hnat :
      (Finset.univ.filter fun v : Tor d L =>
        cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card * l ≤ L ^ d := by
    calc
      (Finset.univ.filter fun v : Tor d L =>
          cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card * l
          ≤ ((L / l) * L ^ (d - 1)) * l :=
        Nat.mul_le_mul_right l hc
      _ = ((L / l) * l) * L ^ (d - 1) := by ring
      _ ≤ L * L ^ (d - 1) :=
        Nat.mul_le_mul_right (L ^ (d - 1)) (Nat.div_mul_le_self L l)
      _ = L ^ d := hpow
  have hreal :
      ((Finset.univ.filter fun v : Tor d L =>
        cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1)).card : ℝ) * (l : ℝ) ≤
          (L : ℝ) ^ d := by
    exact_mod_cast hnat
  have hlr : (0 : ℝ) < (l : ℝ) := by
    exact_mod_cast (show 0 < l by omega)
  exact (le_div_iff₀ hlr).2 hreal

private lemma nat_wall_separated (l n b i : ℕ) (hl : 1 ≤ l) (hn : 2 * l ≤ n)
    (hb : b < n) (hi : i < l)
    (h : min (b / l) (n / l - 1) ≠
      min (((b + 1) % n) / l) (n / l - 1))
    (h' : min (((b + i) % n) / l) (n / l - 1) ≠
      min (((((b + i) % n) + 1) % n) / l) (n / l - 1)) :
    i = 0 := by
  have hnpos : 0 < n := by omega
  have hln : l ≤ n := by omega
  obtain ⟨hstart, hends⟩ := nat_wall_endpoint l n b hl hln hb h
  obtain ⟨hstart', hends'⟩ := nat_wall_endpoint l n ((b + i) % n)
    hl hln (Nat.mod_lt _ hnpos) h'
  have hnowrap : b + i < n := by
    by_contra hh
    have hge : n ≤ b + i := by omega
    have hsmall : b + i - n < n := by omega
    have hmod : (b + i) % n = b + i - n := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsmall]
    rw [hmod] at hstart'
    omega
  rw [Nat.mod_eq_of_lt hnowrap] at hstart' hends'
  have hqpos := cell_quotient_pos l n hl hln
  have hcap : n / l - 1 + 1 = n / l := Nat.sub_add_cancel hqpos
  have hlast : (n / l - 1) * l + l ≤ n := by
    calc
      (n / l - 1) * l + l = (n / l - 1 + 1) * l := by ring
      _ = (n / l) * l := by rw [hcap]
      _ ≤ n := Nat.div_mul_le_self n l
  rcases hends with htop | ⟨k, hk, hkcap, hkeq⟩
  · omega
  · rcases hends' with htop' | ⟨k', hk', hkcap', hkeq'⟩
    · have hm := Nat.mul_le_mul_right l hkcap
      omega
    · by_cases hkk : k' ≤ k
      · have hm := Nat.mul_le_mul_right l hkk
        omega
      · have hm := Nat.mul_le_mul_right l (show k + 1 ≤ k' by omega)
        nlinarith

/-- On a line the left ends of different wall bonds have distance at least `l`. -/
theorem wall_separated (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v x : Tor d L) (a : Fin d) (i : ℕ) (hi : i < l)
    (h : cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1))
    (h' : cellIdx l v (x + (i : ZMod L) • Pi.single a 1) ≠
      cellIdx l v (x + (i : ZMod L) • Pi.single a 1 + Pi.single a 1)) :
    (i : ZMod L) • (Pi.single a 1 : Tor d L) = 0 := by
  have hw := cell_wall_coordinate l v x a h
  have hw' := cell_wall_coordinate l v (x + (i : ZMod L) • Pi.single a 1) a h'
  have hs : (x + (i : ZMod L) • Pi.single a 1 : Tor d L) a - v a =
      (x a - v a) + (i : ZMod L) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring
  have hv : ((x + (i : ZMod L) • Pi.single a 1 : Tor d L) a - v a).val =
      ((x a - v a).val + i) % L := by
    rw [hs]
    exact zmod_val_add_nat (x a - v a) i
  rw [hv] at hw'
  have hi₀ : i = 0 := nat_wall_separated l L ((x a - v a).val) i
    hl hL (ZMod.val_lt _) hi hw hw'
  subst i
  simp

/-! ### Classes of bonds -/

/-- The bond `(x, x + e_a)` lies in a cell and none of its ends is flipped. -/
def freeBond (l : ℕ) (v : Tor d L) (ω : Tor d L → Label (Tor d L)) (a : Fin d) (x : Tor d L) : Prop :=
  cellIdx l v x = cellIdx l v (x + Pi.single a 1) ∧ x ∉ (ω (cellIdx l v x)).2 ∧
    x + Pi.single a 1 ∉ (ω (cellIdx l v x)).2

/-- A wall bond that is not given up. -/
def weakBond (l : ℕ) (v : Tor d L) (κ : ℝ) (ω : Tor d L → Label (Tor d L)) (Y : Finset (Tor d L)) (a : Fin d)
    (x : Tor d L) : Prop :=
  cellIdx l v x ≠ cellIdx l v (x + Pi.single a 1) ∧ x ∉ (ω (cellIdx l v x)).2 ∧
    x + Pi.single a 1 ∉ (ω (cellIdx l v (x + Pi.single a 1))).2 ∧
    (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x + Pi.single a 1)) ∧
    8 * (ω (cellIdx l v x)).2.card ≤ (fullCell l v (cellIdx l v x)).card ∧
    8 * (ω (cellIdx l v (x + Pi.single a 1))).2.card ≤ (fullCell l v (cellIdx l v (x + Pi.single a 1))).card ∧
    angle (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1) ≤ κ ^ 2

/-- All other bonds. -/
def droppedBond (l : ℕ) (v : Tor d L) (κ : ℝ) (ω : Tor d L → Label (Tor d L)) (Y : Finset (Tor d L)) (a : Fin d)
    (x : Tor d L) : Prop := ¬freeBond l v ω a x ∧ ¬weakBond l v κ ω Y a x

/-- The phase of a bond. It depends on the label only. -/
def bondPhase (l : ℕ) (v : Tor d L) (ω : Tor d L → Label (Tor d L)) (a : Fin d) (x : Tor d L) : ℂ :=
  if cellIdx l v x = cellIdx l v (x + Pi.single a 1) then 1 else
    wallPhase (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1)

/-! ### Estimates for one bond or one site -/

/-- A family of spin vectors for the positions `x` of one hole, the others being at `Y`. -/
def IsHoleFamily (Y : Finset (Tor d L)) (g : Tor d L → Cfg (Tor d L) → ℂ) : Prop :=
  (∀ x ∈ Y, g x = 0) ∧ ∀ x, Dummy (insert x Y) (g x)

/-- The amplitude for the label `ω`. -/
def amplAt (l : ℕ) (v : Tor d L) (Y : Finset (Tor d L)) (g : Tor d L → Cfg (Tor d L) → ℂ)
    (ω : Tor d L → Label (Tor d L)) (x : Tor d L) : ℂ := ampl (cellIdx l v) (insert x Y) ω (g x)

/-- The difference of the spin vectors along a hop from `x` to `x + e_a`. -/
def hopVec (g : Tor d L → Cfg (Tor d L) → ℂ) (a : Fin d) (x : Tor d L) (σ : Cfg (Tor d L)) : ℂ :=
  g (x + Pi.single a 1) σ - g x (swapCfg x (x + Pi.single a 1) σ)

/-- Singlets of the spin at `y` with the spins near `x`. -/
def sitePairs (l : ℕ) (Y : Finset (Tor d L)) (x y : Tor d L) (Ψ : Cfg (Tor d L) → ℂ) : ℝ :=
  ∑ q, if y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then pairE y q Ψ else 0

/-- Singlets of the spins near `x`. -/
def nearPairs (l : ℕ) (Y : Finset (Tor d L)) (x : Tor d L) (Ψ : Cfg (Tor d L) → ℂ) : ℝ :=
  ∑ p, if Near (4 * l) x p then sitePairs l Y x p Ψ else 0

end HubbardDoping.Body
