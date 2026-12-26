-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.Coord
public import HubbardPlane.Body.Defs

/-! # The cells along a line (Appendix F)

`I_j` is the interval between the middle of two consecutive cells. A site has a number `idx` in its interval, and the interval has
`ellv` sites. `fph` are the phases of the directions of the two cells for which their overlap is not negative and the cell of
the site has the phase one. -/

@[expose] public section

noncomputable section

namespace HubbardPlane.Ln

open HubbardDoping.Spin HubbardDoping.Body
open scoped ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- `x + i e_a`. -/
def stp (a : Fin 2) (x : T2 L) (i : ℕ) : T2 L := x + Pi.single a (i : ZMod L)

omit [NeZero L] in
lemma stp_zero (a : Fin 2) (x : T2 L) : stp a x 0 = x := by simp [stp]

omit [NeZero L] in
lemma stp_succ (a : Fin 2) (x : T2 L) (i : ℕ) : stp a x (i + 1) = stp a x i + ee a := by
  simp [stp, Pi.single_add, add_assoc]

omit [NeZero L] in
lemma stp_add (a : Fin 2) (x : T2 L) (i j : ℕ) : stp a (stp a x i) j = stp a x (i + j) := by
  simp [stp, Pi.single_add, add_assoc]

/-- The direction of a cell. -/
def dirc (ω : T2 L → Label (T2 L)) (I : T2 L) : Fin 2 → ℂ := dirVec (ω I).1

/-- The phase of the overlap of the two cells at the wall of `x`. -/
def wph (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) : ℂ :=
  wallPhase (dirc ω (wallCell l v a x false)) (dirc ω (wallCell l v a x true))

open Classical in
/-- The phases of the two cells at the wall of `x`. -/
def fph (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) (e : Bool) : ℂ :=
  if Behind l v a x then (if e then conj (wph l v ω a x) else 1) else (if e then 1 else wph l v ω a x)

/-- The number of sites in the interval of `x`. -/
def ellv (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : ℕ := gapLen l (wallL l v a x) a

open Classical in
/-- The number of `x` in its interval. -/
def idx (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : ℕ :=
  if Behind l v a x then cellPos l v a x - lenCell l L (cellIdx l v x a).val / 2 - 1 else
    lenCell l L (wallL l v a x a).val - 1 - lenCell l L (wallL l v a x a).val / 2 + cellPos l v a x

lemma wallPhase_unit (χ χ' : Fin 2 → ℂ) : ‖wallPhase χ χ'‖ = 1 := by
  unfold wallPhase
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

omit [NeZero L] in
lemma wph_unit (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) : ‖wph l v ω a x‖ = 1 := wallPhase_unit _ _

omit [NeZero L] in
lemma fph_unit (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) (e : Bool) : ‖fph l v ω a x e‖ = 1 := by
  unfold fph
  split_ifs <;> simp [wph_unit]

omit [NeZero L] in
lemma bondPhase_unit (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) : ‖bondPhase l v ω a x‖ = 1 := by
  unfold bondPhase
  split_ifs
  · simp
  · exact wallPhase_unit _ _

omit [NeZero L] in
lemma wallL_behind {l : ℕ} {v : T2 L} {a : Fin 2} {x : T2 L} (h : Behind l v a x) : wallL l v a x = cellIdx l v x := by
  unfold wallL; rw [ite_eq_left h]

omit [NeZero L] in
lemma wallL_front {l : ℕ} {v : T2 L} {a : Fin 2} {x : T2 L} (h : ¬Behind l v a x) :
    wallL l v a x = prvCell l (cellIdx l v x) a := by
  unfold wallL; rw [ite_eq_right h]

omit [NeZero L] in
lemma wallCell_false (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : wallCell l v a x false = wallL l v a x := by simp [wallCell]

omit [NeZero L] in
lemma wallCell_true (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : wallCell l v a x true = nxtCell l (wallL l v a x) a := by
  simp [wallCell]

omit [NeZero L] in
lemma wallCell_congr {l : ℕ} {v : T2 L} {a : Fin 2} {x y : T2 L} (h : wallL l v a x = wallL l v a y) (e : Bool) :
    wallCell l v a x e = wallCell l v a y e := by unfold wallCell; rw [h]

omit [NeZero L] in
lemma ellv_congr {l : ℕ} {v : T2 L} {a : Fin 2} {x y : T2 L} (h : wallL l v a x = wallL l v a y) :
    ellv l v a x = ellv l v a y := by unfold ellv; rw [h]

omit [NeZero L] in
lemma wph_congr {l : ℕ} {v : T2 L} {ω : T2 L → Label (T2 L)} {a : Fin 2} {x y : T2 L} (h : wallL l v a x = wallL l v a y) :
    wph l v ω a x = wph l v ω a y := by unfold wph; rw [wallCell_congr h, wallCell_congr h]

lemma wallL_val_lt {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L) (a : Fin 2) (x : T2 L) : (wallL l v a x a).val < L / l := by
  by_cases h : Behind l v a x
  · rw [wallL_behind h]; exact cellIdx_val_lt l hl hL v x a
  · rw [wallL_front h]; exact (nxt_prv_val_lt l hl hL _ a (cellIdx_val_lt l hl hL v x a)).2

/-- The cell of `x` is the one with the phase one. -/
lemma own_cell {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) :
    ∃ e, wallCell l v a x e = cellIdx l v x ∧ fph l v ω a x e = 1 := by
  by_cases h : Behind l v a x
  · exact ⟨false, by rw [wallCell_false, wallL_behind h], by simp [fph, h]⟩
  · exact ⟨true, by rw [wallCell_true, wallL_front h, nxt_prv l hl hL], by simp [fph, h]⟩

/-- An interval has at least `l` and at most `2 l` sites. -/
lemma ellv_bounds {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L) (a : Fin 2) (x : T2 L) :
    l ≤ ellv l v a x ∧ ellv l v a x ≤ 2 * l := by
  have h := wallL_val_lt hl hL v a x
  have h1 := lenCell_bounds l L _ hl hL h
  have h2 := lenCell_bounds l L _ hl hL (nxt_prv_val_lt l hl hL _ a h).1
  unfold ellv gapLen
  omega

/-- **One step along the line.** Either the site stays in its interval, or a new interval begins. -/
theorem geo_step {l : ℕ} (hl : 5 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) :
    (idx l v a x + 1 < ellv l v a x ∧ idx l v a (x + ee a) = idx l v a x + 1 ∧ wallL l v a (x + ee a) = wallL l v a x ∧
        ∀ e, conj (bondPhase l v ω a x) * fph l v ω a (x + ee a) e = fph l v ω a x e) ∨
      (idx l v a x + 1 = ellv l v a x ∧ idx l v a (x + ee a) = 0 ∧ wallL l v a (x + ee a) = wallCell l v a x true ∧
        conj (bondPhase l v ω a x) * fph l v ω a (x + ee a) false = fph l v ω a x true) := by
  have hl1 : 1 ≤ l := by omega
  have hL1 : l ≤ L := by omega
  have hlen := lenCell_bounds l L _ hl1 hL1 (cellIdx_val_lt l hl1 hL1 v x a)
  have hpos' := cellPos_lt l hl1 hL1 v a (x + ee a)
  rcases cell_step l hl1 hL v a x with ⟨hc, hp⟩ | ⟨hc, hp, hp', hn, hpr⟩
  · have hπ : bondPhase l v ω a x = 1 := by unfold bondPhase; rw [ite_eq_left hc]
    rw [← hc, hp] at hpos'
    by_cases hb : Behind l v a x
    · have hb' : Behind l v a (x + ee a) := by
        unfold Behind at hb ⊢
        rw [← hc, hp]; omega
      have hw : wallL l v a (x + ee a) = wallL l v a x := by rw [wallL_behind hb, wallL_behind hb', hc]
      left
      refine ⟨?_, ?_, hw, ?_⟩
      · unfold idx ellv gapLen
        rw [ite_eq_left hb, wallL_behind hb]
        unfold Behind at hb
        omega
      · unfold idx
        rw [ite_eq_left hb, ite_eq_left hb', ← hc, hp]
        unfold Behind at hb
        omega
      · intro e
        rw [hπ, map_one, one_mul]
        unfold fph
        rw [ite_eq_left hb, ite_eq_left hb', wph_congr hw]
    · by_cases hb' : Behind l v a (x + ee a)
      · right
        have hnp := nxt_prv l hl1 hL v x a
        have hprv := lenCell_bounds l L _ hl1 hL1 (nxt_prv_val_lt l hl1 hL1 _ a (cellIdx_val_lt l hl1 hL1 v x a)).2
        have hb2 := hb'
        have hb1 := hb
        unfold Behind at hb1 hb2
        rw [← hc, hp] at hb2
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold idx ellv gapLen
          rw [ite_eq_right hb, wallL_front hb, hnp]
          omega
        · unfold idx
          rw [ite_eq_left hb', ← hc, hp]
          omega
        · rw [wallL_behind hb', wallCell_true, wallL_front hb, hnp, hc]
        · rw [hπ, map_one, one_mul]
          simp [fph, hb, hb']
      · left
        have hw : wallL l v a (x + ee a) = wallL l v a x := by rw [wallL_front hb, wallL_front hb', hc]
        have hnp := nxt_prv l hl1 hL v x a
        have hprv := lenCell_bounds l L _ hl1 hL1 (nxt_prv_val_lt l hl1 hL1 _ a (cellIdx_val_lt l hl1 hL1 v x a)).2
        have hb2 := hb'
        unfold Behind at hb2
        rw [← hc, hp] at hb2
        refine ⟨?_, ?_, hw, ?_⟩
        · unfold idx ellv gapLen
          rw [ite_eq_right hb, wallL_front hb, hnp]
          omega
        · unfold idx
          rw [ite_eq_right hb, ite_eq_right hb', hw, hp]
          omega
        · intro e
          rw [hπ, map_one, one_mul]
          unfold fph
          rw [ite_eq_right hb, ite_eq_right hb', wph_congr hw]
  · left
    have hb : Behind l v a x := by unfold Behind; omega
    have hb' : ¬Behind l v a (x + ee a) := by unfold Behind; omega
    have hw : wallL l v a (x + ee a) = wallL l v a x := by rw [wallL_behind hb, wallL_front hb', ← hpr]
    have hπ : bondPhase l v ω a x = wph l v ω a x := by
      unfold bondPhase wph dirc
      rw [ite_eq_right hc, wallCell_false, wallCell_true, wallL_behind hb, ← hn]
    have hu : conj (wph l v ω a x) * wph l v ω a x = 1 := by rw [Complex.conj_mul', wph_unit]; norm_num
    refine ⟨?_, ?_, hw, ?_⟩
    · unfold idx ellv gapLen
      rw [ite_eq_left hb, wallL_behind hb]
      omega
    · unfold idx
      rw [ite_eq_left hb, ite_eq_right hb', hw, wallL_behind hb, hp']
      omega
    · intro e
      rw [hπ]
      unfold fph
      rw [ite_eq_left hb, ite_eq_right hb', wph_congr hw]
      cases e
      · simpa using hu
      · simp

lemma idx_lt {l : ℕ} (hl : 5 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) :
    idx l v a x < ellv l v a x := by
  rcases geo_step hl hL v ω a x with h | h <;> omega

/-- The two cells at a bond across a wall. -/
lemma wall_cells {l : ℕ} (hl : 5 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (x : T2 L)
    (h : cellIdx l v x ≠ cellIdx l v (x + ee a)) :
    wallCell l v a x false = cellIdx l v x ∧ wallCell l v a x true = cellIdx l v (x + ee a) := by
  have hl1 : 1 ≤ l := by omega
  have hL1 : l ≤ L := by omega
  have hlen := lenCell_bounds l L _ hl1 hL1 (cellIdx_val_lt l hl1 hL1 v x a)
  rcases cell_step l hl1 hL v a x with ⟨hc, -⟩ | ⟨-, hp, -, hn, -⟩
  · exact absurd hc h
  · have hb : Behind l v a x := by unfold Behind; omega
    rw [wallCell_false, wallCell_true, wallL_behind hb, hn]
    exact ⟨rfl, rfl⟩

private lemma go_right {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) : ∀ (n : ℕ) (x : T2 L),
    cellPos l v a x + n + 1 = lenCell l L (cellIdx l v x a).val →
      cellIdx l v (stp a x n) = cellIdx l v x ∧ cellIdx l v (stp a x n) ≠ cellIdx l v (stp a x n + ee a) ∧
        cellIdx l v (stp a x n + ee a) = nxtCell l (cellIdx l v x) a := by
  intro n
  induction n with
  | zero =>
    intro x h
    rw [stp_zero]
    rcases cell_step l hl hL v a x with ⟨hc, hp⟩ | ⟨hc, -, -, hn, -⟩
    · have := cellPos_lt l hl (by omega) v a (x + ee a)
      rw [← hc, hp] at this
      omega
    · exact ⟨rfl, hc, hn⟩
  | succ n ih =>
    intro x h
    have e : stp a x (n + 1) = stp a (x + ee a) n := by
      have := stp_add a x 1 n
      rw [stp_succ, stp_zero] at this
      rw [this, add_comm]
    rcases cell_step l hl hL v a x with ⟨hc, hp⟩ | ⟨-, hp, -⟩
    · have := ih (x + ee a) (by rw [← hc, hp]; omega)
      rw [e]
      rw [← hc] at this
      exact this
    · omega

private lemma go_left {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) : ∀ (n : ℕ) (x : T2 L),
    cellPos l v a x = n → ∃ y, stp a y (n + 1) = x ∧ cellIdx l v y ≠ cellIdx l v (y + ee a) ∧
      cellIdx l v (y + ee a) = cellIdx l v x ∧ cellIdx l v y = prvCell l (cellIdx l v x) a := by
  intro n
  induction n with
  | zero =>
    intro x h
    have e : x - ee a + ee a = x := sub_add_cancel _ _
    rcases cell_step l hl hL v a (x - ee a) with ⟨-, hp⟩ | ⟨hc, -, -, -, hpr⟩
    · rw [e] at hp; omega
    · refine ⟨x - ee a, by rw [stp_succ, stp_zero, e], hc, by rw [e], ?_⟩
      rw [e] at hpr; exact hpr
  | succ n ih =>
    intro x h
    have e : x - ee a + ee a = x := sub_add_cancel _ _
    rcases cell_step l hl hL v a (x - ee a) with ⟨hc, hp⟩ | ⟨-, -, hp, -⟩
    · rw [e] at hc hp
      obtain ⟨y, h1, h2, h3, h4⟩ := ih (x - ee a) (by omega)
      rw [hc] at h3 h4
      exact ⟨y, by rw [stp_succ, h1, e], h2, h3, h4⟩
    · rw [e] at hp; omega

/-- The bond across the wall of `x` has a distance of at most `2 l` from `x`. -/
theorem wall_near {l : ℕ} (hl : 5 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (x : T2 L) :
    ∃ y, cellIdx l v y ≠ cellIdx l v (y + ee a) ∧ cellIdx l v y = wallCell l v a x false ∧
      cellIdx l v (y + ee a) = wallCell l v a x true ∧ ∃ k ≤ 2 * l, y = stp a x k ∨ stp a y k = x := by
  have hl1 : 1 ≤ l := by omega
  have hL1 : l ≤ L := by omega
  have hlen := lenCell_bounds l L _ hl1 hL1 (cellIdx_val_lt l hl1 hL1 v x a)
  have hpos := cellPos_lt l hl1 hL1 v a x
  by_cases hb : Behind l v a x
  · obtain ⟨h1, h2, h3⟩ := go_right hl1 hL v a (lenCell l L (cellIdx l v x a).val - 1 - cellPos l v a x) x (by omega)
    refine ⟨_, h2, ?_, ?_, _, ?_, Or.inl rfl⟩
    · rw [wallCell_false, wallL_behind hb, h1]
    · rw [wallCell_true, wallL_behind hb, h3]
    · omega
  · obtain ⟨y, h1, h2, h3, h4⟩ := go_left hl1 hL v a _ x rfl
    refine ⟨y, h2, ?_, ?_, _, ?_, Or.inr h1⟩
    · rw [wallCell_false, wallL_front hb, h4]
    · rw [wallCell_true, wallL_front hb, nxt_prv l hl1 hL, h3]
    · omega

open Classical in
/-- The number of the bonds across walls in a window. -/
theorem wall_count {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (x : T2 L) (s : ℕ) :
    l * ((Finset.range s).filter fun i => cellIdx l v (stp a x i) ≠ cellIdx l v (stp a x i + ee a)).card ≤ s + 2 * l := by
  have key : l * ((Finset.range s).filter fun i => cellIdx l v (stp a x i) ≠ cellIdx l v (stp a x i + ee a)).card +
      cellPos l v a (stp a x s) ≤ cellPos l v a x + s := by
    induction s with
    | zero => simp [stp_zero]
    | succ s ih =>
      rw [Finset.range_add_one, Finset.filter_insert, stp_succ]
      have hlen := lenCell_bounds l L _ hl (by omega) (cellIdx_val_lt l hl (by omega) v (stp a x s) a)
      rcases cell_step l hl hL v a (stp a x s) with ⟨hc, hp⟩ | ⟨hc, hp, hp', -⟩
      · rw [ite_eq_right (not_not.2 hc), hp]; omega
      · rw [ite_eq_left hc, Finset.card_insert_of_notMem (by simp), hp', mul_add]; omega
  have hlen := lenCell_bounds l L _ hl (by omega) (cellIdx_val_lt l hl (by omega) v x a)
  have := cellPos_lt l hl (by omega) v a x
  omega

/-- All sites of the interval of `x`: the site with the number `k` has the same wall. -/
theorem interval_sites {l : ℕ} (hl : 5 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) :
    ∀ (k : ℕ) (y : T2 L), idx l v a y = 0 → k < ellv l v a y →
      idx l v a (stp a y k) = k ∧ wallL l v a (stp a y k) = wallL l v a y := by
  intro k y h0 hk
  induction k with
  | zero => rw [stp_zero]; exact ⟨h0, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [stp_succ]
    rcases geo_step hl hL v ω a (stp a y k) with ⟨-, h3, h4, -⟩ | ⟨h3, -⟩
    · exact ⟨by omega, h4.trans h2⟩
    · rw [ellv_congr h2] at h3; omega

/-- The first site of the interval of `x`. -/
theorem interval_first {l : ℕ} (hl : 5 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2) :
    ∀ (k : ℕ) (x : T2 L), idx l v a x = k → ∃ y, stp a y k = x ∧ idx l v a y = 0 ∧ wallL l v a y = wallL l v a x := by
  intro k
  induction k with
  | zero => intro x h; exact ⟨x, stp_zero a x, h, rfl⟩
  | succ k ih =>
    intro x h
    have e : x - ee a + ee a = x := sub_add_cancel _ _
    rcases geo_step hl hL v ω a (x - ee a) with ⟨-, h3, h4, -⟩ | ⟨-, h3, -⟩
    · rw [e] at h3 h4
      obtain ⟨y, h5, h6, h7⟩ := ih (x - ee a) (by omega)
      exact ⟨y, by rw [stp_succ, h5, e], h6, h7.trans h4.symm⟩
    · rw [e] at h3; omega

end HubbardPlane.Ln
