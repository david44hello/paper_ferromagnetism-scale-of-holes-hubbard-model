-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Angle.Defs

/-! # The lines through two neighbouring cells

`I` is a cell and `nxtCell l I a` the next one in the direction `a`. Every line in the direction `a` through the two cells begins at
a site of the cross-section `cross`. The site at the position `i` of the line is `sh a i c`. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

/-- The name `I` belongs to a cell. -/
def ValidCell (l : ℕ) (I : T3 L) : Prop := ∀ j, (I j).val < L / l

open Classical in
/-- The first sites of the lines in the direction `a` through the cell `I`. -/
def cross (l : ℕ) (v I : T3 L) (a : Fin 3) : Finset (T3 L) :=
  Finset.univ.filter fun x => cellIdx l v x = I ∧ cellPos l v a x = 0

/-- The length of the cell `I` in the direction `a`. -/
def lenA (l : ℕ) (I : T3 L) (a : Fin 3) : ℕ := lenCell l L (I a).val

/-- The length of the next cell. -/
def lenB (l : ℕ) (I : T3 L) (a : Fin 3) : ℕ := lenCell l L (nxtCell l I a a).val

private lemma update_at_self {α β : Type*} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    Function.update f a b a = b := by
  simp

private lemma update_at_ne {α β : Type*} [DecidableEq α] (f : α → β) (a j : α) (b : β) (h : j ≠ a) :
    Function.update f a b j = f j := by
  simp [h]

private lemma div_pos_of_le (l n : ℕ) (hl : 1 ≤ l) (hn : l ≤ n) : 1 ≤ n / l :=
  Nat.div_pos hn (by omega)

private lemma two_le_div (l n : ℕ) (hl : 1 ≤ l) (hn : 2 * l ≤ n) : 2 ≤ n / l := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

private lemma lenCell_bounds (l n q : ℕ) (hl : 1 ≤ l) (hn : l ≤ n) :
    l ≤ lenCell l n q ∧ lenCell l n q ≤ 2 * l := by
  have hN : 1 ≤ n / l := div_pos_of_le l n hl hn
  have hdm : l * (n / l) + n % l = n := Nat.div_add_mod n l
  have hml : n % l < l := Nat.mod_lt n (by omega)
  have hmul : (n / l - 1) * l + l = l * (n / l) := by
    have h1 : n / l - 1 + 1 = n / l := Nat.sub_add_cancel hN
    calc (n / l - 1) * l + l = (n / l - 1) * l + 1 * l := by rw [Nat.one_mul]
      _ = (n / l - 1 + 1) * l := (Nat.add_mul (n / l - 1) 1 l).symm
      _ = n / l * l := by rw [h1]
      _ = l * (n / l) := Nat.mul_comm _ _
  unfold lenCell
  split_ifs <;> omega

private lemma cell_end_eq (l n q : ℕ) (hl : 1 ≤ l) (hn : l ≤ n) (hq : q + 1 = n / l) :
    q * l + lenCell l n q = n := by
  have hN : 1 ≤ n / l := div_pos_of_le l n hl hn
  have hdm : l * (n / l) + n % l = n := Nat.div_add_mod n l
  have hmul : (n / l - 1) * l + l = l * (n / l) := by
    have h1 : n / l - 1 + 1 = n / l := Nat.sub_add_cancel hN
    calc (n / l - 1) * l + l = (n / l - 1) * l + 1 * l := by rw [Nat.one_mul]
      _ = (n / l - 1 + 1) * l := (Nat.add_mul (n / l - 1) 1 l).symm
      _ = n / l * l := by rw [h1]
      _ = l * (n / l) := Nat.mul_comm _ _
  have hq' : q = n / l - 1 := by omega
  unfold lenCell
  rw [if_pos hq, hq']
  omega

private lemma cell_end_le (l n q : ℕ) (hl : 1 ≤ l) (hn : l ≤ n) (hq : q < n / l) :
    q * l + lenCell l n q ≤ n := by
  by_cases h : q + 1 = n / l
  · exact le_of_eq (cell_end_eq l n q hl hn h)
  · unfold lenCell
    rw [if_neg h]
    have h1 : (q + 1) * l ≤ (n / l) * l := Nat.mul_le_mul_right l (by omega)
    have h2 : (n / l) * l ≤ n := Nat.div_mul_le_self n l
    rw [Nat.succ_mul] at h1
    omega

private lemma min_div_eq_iff (l n q p : ℕ) (hl : 1 ≤ l) (hn : l ≤ n) (hq : q < n / l) (hp : p < n) :
    min (p / l) (n / l - 1) = q ↔ q * l ≤ p ∧ p < q * l + lenCell l n q := by
  by_cases h : q + 1 = n / l
  · have hq' : n / l - 1 = q := by omega
    have hend := cell_end_eq l n q hl hn h
    rw [hq', hend, min_eq_right_iff, Nat.le_div_iff_mul_le (by omega)]
    exact ⟨fun hle => ⟨hle, hp⟩, fun hle => hle.1⟩
  · have hlen : lenCell l n q = l := by
      unfold lenCell
      rw [if_neg h]
    rw [hlen]
    have hmin : min (p / l) (n / l - 1) = q ↔ p / l = q := by
      rcases le_total (p / l) (n / l - 1) with hle | hle
      · rw [min_eq_left hle]
      · rw [min_eq_right hle]
        constructor <;> omega
    rw [hmin]
    have hdiv : p / l = q ↔ q ≤ p / l ∧ p / l < q + 1 := by omega
    rw [hdiv, Nat.le_div_iff_mul_le (by omega), Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]

private lemma zmod_eq_of_val_eq {x y : ZMod L} (h : x.val = y.val) : x = y := by
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h]

private lemma val_natCast_lt {n : ℕ} (hn : n < L) : ((n : ℕ) : ZMod L).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]

private lemma val_add_nat (z : ZMod L) (n : ℕ) : (z + (n : ZMod L)).val = (z.val + n) % L := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma val_cellIdx (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : T3 L) (j : Fin 3) :
    (cellIdx l v x j).val = min ((x j - v j).val / l) (L / l - 1) := by
  have hN : 1 ≤ L / l := div_pos_of_le l L hl hL
  have hNle : L / l ≤ L := Nat.div_le_self L l
  have hlt : min ((x j - v j).val / l) (L / l - 1) < L := by
    have : min ((x j - v j).val / l) (L / l - 1) ≤ L / l - 1 := min_le_right _ _
    omega
  dsimp only [cellIdx]
  exact val_natCast_lt hlt

private lemma cellIdx_eq_iff (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x I : T3 L) (hI : ValidCell l I) :
    cellIdx l v x = I ↔
      ∀ j, (I j).val * l ≤ (x j - v j).val ∧ (x j - v j).val < (I j).val * l + lenCell l L (I j).val := by
  constructor
  · intro h j
    have hval : min ((x j - v j).val / l) (L / l - 1) = (I j).val := by
      rw [← val_cellIdx l hl hL v x j, h]
    exact (min_div_eq_iff l L (I j).val (x j - v j).val hl hL (hI j) (ZMod.val_lt _)).mp hval
  · intro h
    funext j
    apply zmod_eq_of_val_eq
    rw [val_cellIdx l hl hL v x j]
    exact (min_div_eq_iff l L (I j).val (x j - v j).val hl hL (hI j) (ZMod.val_lt _)).mpr (h j)

private lemma val_nxtCell_self (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T3 L) (a : Fin 3) :
    (nxtCell l I a a).val = if (I a).val + 1 < L / l then (I a).val + 1 else 0 := by
  have hNle : L / l ≤ L := Nat.div_le_self L l
  unfold nxtCell
  rw [update_at_self]
  split_ifs with h
  · exact val_natCast_lt (by omega)
  · simp

private lemma val_prvCell_self (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T3 L) (a : Fin 3) (hI : ValidCell l I) :
    (prvCell l I a a).val = if (I a).val = 0 then L / l - 1 else (I a).val - 1 := by
  have hN : 1 ≤ L / l := div_pos_of_le l L hl hL
  have hNle : L / l ≤ L := Nat.div_le_self L l
  have hIa := hI a
  unfold prvCell
  rw [update_at_self]
  split_ifs with h
  · exact val_natCast_lt (by omega)
  · exact val_natCast_lt (by omega)

private lemma valid_prv (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T3 L) (a : Fin 3) (hI : ValidCell l I) :
    ValidCell l (prvCell l I a) := by
  have hN : 1 ≤ L / l := div_pos_of_le l L hl hL
  intro j
  by_cases hja : j = a
  · subst j
    rw [val_prvCell_self l hl hL I a hI]
    have hIa := hI a
    split_ifs <;> omega
  · unfold prvCell
    rw [update_at_ne _ _ _ _ hja]
    exact hI j

theorem valid_cellIdx (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : T3 L) : ValidCell l (cellIdx l v x) := by
  intro j
  rw [val_cellIdx l hl hL v x j]
  have hN : 1 ≤ L / l := div_pos_of_le l L hl hL
  have : min ((x j - v j).val / l) (L / l - 1) ≤ L / l - 1 := min_le_right _ _
  omega

theorem valid_wallL (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : T3 L) (a : Fin 3) : ValidCell l (wallL l v a x) := by
  unfold wallL
  split_ifs
  · exact valid_cellIdx l hl hL v x
  · exact valid_prv l hl hL (cellIdx l v x) a (valid_cellIdx l hl hL v x)

theorem valid_nxt (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T3 L) (a : Fin 3) (hI : ValidCell l I) :
    ValidCell l (nxtCell l I a) := by
  have hN : 1 ≤ L / l := div_pos_of_le l L hl hL
  intro j
  by_cases hja : j = a
  · subst j
    rw [val_nxtCell_self l hl hL I a]
    split_ifs <;> omega
  · unfold nxtCell
    rw [update_at_ne _ _ _ _ hja]
    exact hI j

private lemma prv_nxt (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T3 L) (a : Fin 3) (hI : ValidCell l I) :
    prvCell l (nxtCell l I a) a = I := by
  have hN : 1 ≤ L / l := div_pos_of_le l L hl hL
  funext j
  by_cases hja : j = a
  · subst j
    apply zmod_eq_of_val_eq
    rw [val_prvCell_self l hl hL (nxtCell l I a) a (valid_nxt l hl hL I a hI),
      val_nxtCell_self l hl hL I a]
    have hIa := hI a
    by_cases h : (I a).val + 1 < L / l
    · rw [if_pos h, if_neg (by omega)]
      omega
    · rw [if_neg h, if_pos rfl]
      omega
  · unfold prvCell nxtCell
    rw [update_at_ne _ _ _ _ hja, update_at_ne _ _ _ _ hja]

private lemma nxt_prv (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T3 L) (a : Fin 3) (hI : ValidCell l I) :
    nxtCell l (prvCell l I a) a = I := by
  have hN : 1 ≤ L / l := div_pos_of_le l L hl hL
  funext j
  by_cases hja : j = a
  · subst j
    apply zmod_eq_of_val_eq
    rw [val_nxtCell_self l hl hL (prvCell l I a) a,
      val_prvCell_self l hl hL I a hI]
    have hIa := hI a
    split_ifs <;> omega
  · unfold nxtCell prvCell
    rw [update_at_ne _ _ _ _ hja, update_at_ne _ _ _ _ hja]

theorem nxt_inj (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I J : T3 L) (a : Fin 3) (hI : ValidCell l I) (hJ : ValidCell l J)
    (h : nxtCell l I a = nxtCell l J a) : I = J := by
  have h1 := congrArg (fun K => prvCell l K a) h
  rwa [prv_nxt l hl hL I a hI, prv_nxt l hl hL J a hJ] at h1

theorem nxt_ne (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (I : T3 L) (a : Fin 3) (hI : ValidCell l I) : nxtCell l I a ≠ I := by
  have h2 : 2 ≤ L / l := two_le_div l L hl hL
  intro h
  have hval : (nxtCell l I a a).val = (I a).val := congrArg (fun K => (K a).val) h
  rw [val_nxtCell_self l hl (by omega) I a] at hval
  have hIa := hI a
  split_ifs at hval <;> omega

private lemma prv_ne (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (I : T3 L) (a : Fin 3) (hI : ValidCell l I) :
    prvCell l I a ≠ I := by
  intro h
  have h1 := congrArg (fun K => nxtCell l K a) h
  rw [nxt_prv l hl (by omega) I a hI] at h1
  exact nxt_ne l hl hL I a hI h1.symm

/-- All cells have lengths between `l` and `2 l`. -/
theorem len_bounds (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (I : T3 L) (a : Fin 3) (hI : ValidCell l I) :
    l ≤ lenA l I a ∧ lenA l I a ≤ 2 * l ∧ l ≤ lenB l I a ∧ lenB l I a ≤ 2 * l := by
  have hA := lenCell_bounds l L (I a).val hl hL
  have hB := lenCell_bounds l L (nxtCell l I a a).val hl hL
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

private lemma sh_apply_self (a : Fin 3) (k : ℕ) (x : T3 L) :
    sh a k x a = x a + (k : ZMod L) := by
  simp [sh]

private lemma sh_apply_ne (a j : Fin 3) (k : ℕ) (x : T3 L) (h : j ≠ a) :
    sh a k x j = x j := by
  simp [sh, h]

private lemma mem_cross_iff (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v I : T3 L) (a : Fin 3) (hI : ValidCell l I) (c : T3 L) :
    c ∈ cross l v I a ↔ cellIdx l v c = I ∧ (c a - v a).val = (I a).val * l := by
  constructor
  · intro hc
    unfold cross at hc
    rcases (Finset.mem_filter.mp hc).2 with ⟨hidx, hpos⟩
    refine ⟨hidx, ?_⟩
    unfold cellPos at hpos
    rw [hidx] at hpos
    have hge := ((cellIdx_eq_iff l hl hL v c I hI).mp hidx a).1
    omega
  · rintro ⟨hidx, hval⟩
    unfold cross
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx, ?_⟩
    unfold cellPos
    rw [hidx, hval]
    omega

/-- The positions in the first cell. -/
theorem pos_first (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T3 L) (a : Fin 3) (hI : ValidCell l I) (c : T3 L)
    (hc : c ∈ cross l v I a) (i : ℕ) (hi : i < lenA l I a) :
    cellIdx l v (sh a i c) = I ∧ cellPos l v a (sh a i c) = i := by
  have ⟨hidx, hva⟩ := (mem_cross_iff l hl (by omega) v I a hI c).mp hc
  have hcoords := (cellIdx_eq_iff l hl (by omega) v c I hI).mp hidx
  have hsh_sub : sh a i c a - v a = (c a - v a) + (i : ZMod L) := by
    rw [sh_apply_self]
    abel
  have hlt : (I a).val * l + i < L := by
    have hend := cell_end_le l L (I a).val hl (by omega) (hI a)
    unfold lenA at hi
    omega
  have hval_a : (sh a i c a - v a).val = (I a).val * l + i := by
    rw [hsh_sub, val_add_nat, hva, Nat.mod_eq_of_lt hlt]
  have hsh : cellIdx l v (sh a i c) = I := by
    rw [cellIdx_eq_iff l hl (by omega) v (sh a i c) I hI]
    intro j
    by_cases hja : j = a
    · subst j
      rw [hval_a]
      unfold lenA at hi
      omega
    · rw [sh_apply_ne a j i c hja]
      exact hcoords j
  refine ⟨hsh, ?_⟩
  unfold cellPos
  rw [hsh, hval_a]
  omega

/-- The positions in the second cell. -/
theorem pos_second (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T3 L) (a : Fin 3) (hI : ValidCell l I) (c : T3 L)
    (hc : c ∈ cross l v I a) (i : ℕ) (hi : i < lenB l I a) :
    cellIdx l v (sh a (lenA l I a + i) c) = nxtCell l I a ∧ cellPos l v a (sh a (lenA l I a + i) c) = i := by
  have hI' : ValidCell l (nxtCell l I a) := valid_nxt l hl (by omega) I a hI
  have ⟨hidx, hva⟩ := (mem_cross_iff l hl (by omega) v I a hI c).mp hc
  have hcoords := (cellIdx_eq_iff l hl (by omega) v c I hI).mp hidx
  have hsh_sub : sh a (lenA l I a + i) c a - v a = (c a - v a) + ((lenA l I a + i : ℕ) : ZMod L) := by
    rw [sh_apply_self]
    abel
  have hval_mod : (sh a (lenA l I a + i) c a - v a).val = ((I a).val * l + (lenA l I a + i)) % L := by
    rw [hsh_sub, val_add_nat, hva]
  have hval_a : (sh a (lenA l I a + i) c a - v a).val = (nxtCell l I a a).val * l + i := by
    rw [hval_mod]
    by_cases hq : (I a).val + 1 < L / l
    · have hnxt : (nxtCell l I a a).val = (I a).val + 1 := by
        rw [val_nxtCell_self l hl (by omega) I a, if_pos hq]
      have hlenA : lenA l I a = l := by
        unfold lenA lenCell
        rw [if_neg (by omega)]
      have hlt : (nxtCell l I a a).val * l + i < L := by
        have hend := cell_end_le l L (nxtCell l I a a).val hl (by omega) (hI' a)
        unfold lenB at hi
        omega
      have heq : (I a).val * l + (lenA l I a + i) = (nxtCell l I a a).val * l + i := by
        rw [hnxt, hlenA, Nat.succ_mul]
        omega
      rw [heq, Nat.mod_eq_of_lt hlt]
    · have hIa := hI a
      have hqeq : (I a).val + 1 = L / l := by omega
      have hnxt : (nxtCell l I a a).val = 0 := by
        rw [val_nxtCell_self l hl (by omega) I a, if_neg hq]
      have hend_A : (I a).val * l + lenA l I a = L :=
        cell_end_eq l L (I a).val hl (by omega) hqeq
      have hlt : i < L := by
        have hend := cell_end_le l L (nxtCell l I a a).val hl (by omega) (hI' a)
        rw [hnxt, Nat.zero_mul, Nat.zero_add] at hend
        unfold lenB at hi
        rw [hnxt] at hi
        omega
      have heq : (I a).val * l + (lenA l I a + i) = L + i := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, hnxt, Nat.zero_mul, Nat.zero_add]
  have hsh : cellIdx l v (sh a (lenA l I a + i) c) = nxtCell l I a := by
    rw [cellIdx_eq_iff l hl (by omega) v (sh a (lenA l I a + i) c) (nxtCell l I a) hI']
    intro j
    by_cases hja : j = a
    · subst j
      rw [hval_a]
      unfold lenB at hi
      omega
    · rw [sh_apply_ne a j _ c hja]
      have hnxt_j : nxtCell l I a j = I j := by
        unfold nxtCell
        exact update_at_ne _ _ _ _ hja
      rw [hnxt_j]
      exact hcoords j
  refine ⟨hsh, ?_⟩
  unfold cellPos
  rw [hsh, hval_a]
  omega

private lemma sum_first_gen {M : Type*} [AddCommMonoid M] (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (v I : T3 L) (a : Fin 3) (hI : ValidCell l I) (F : T3 L → M) :
    ∑ x ∈ fullCell l v I, F x = ∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenA l I a), F (sh a i c) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun x => (x - Pi.single a ((cellPos l v a x : ℕ) : ZMod L), cellPos l v a x))
    (fun p => sh a p.2 p.1)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hidx : cellIdx l v x = I := (Finset.mem_filter.mp hx).2
    have hcoords := (cellIdx_eq_iff l hl (by omega) v x I hI).mp hidx
    have ha_bounds := hcoords a
    have hpos_lt : cellPos l v a x < lenA l I a := by
      unfold cellPos lenA
      rw [hidx]
      omega
    have hxa : (x a - v a).val = (I a).val * l + cellPos l v a x := by
      unfold cellPos
      rw [hidx]
      omega
    set c : T3 L := x - Pi.single a ((cellPos l v a x : ℕ) : ZMod L)
    have hca_eq : c a = x a - ((cellPos l v a x : ℕ) : ZMod L) := by simp [c]
    have hca : c a - v a = (((I a).val * l : ℕ) : ZMod L) := by
      have h1 : c a - v a = (x a - v a) - ((cellPos l v a x : ℕ) : ZMod L) := by
        rw [hca_eq]
        abel
      rw [h1, ← ZMod.natCast_zmod_val (x a - v a), hxa, Nat.cast_add]
      abel
    have hIl_lt : (I a).val * l < L := by
      have h1 := cell_end_le l L (I a).val hl (by omega) (hI a)
      have h2 := (lenCell_bounds l L (I a).val hl (by omega)).1
      omega
    have hca_val : (c a - v a).val = (I a).val * l := by
      rw [hca]
      exact val_natCast_lt hIl_lt
    have hc_idx : cellIdx l v c = I := by
      rw [cellIdx_eq_iff l hl (by omega) v c I hI]
      intro j
      by_cases hja : j = a
      · subst j
        rw [hca_val]
        have hlen := (lenCell_bounds l L (I a).val hl (by omega)).1
        omega
      · have hcj : c j = x j := by simp [c, hja]
        rw [hcj]
        exact hcoords j
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hpos_lt⟩
    exact (mem_cross_iff l hl (by omega) v I a hI c).mpr ⟨hc_idx, hca_val⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (pos_first l hl hL v I a hI p.1 hp1 p.2 (Finset.mem_range.mp hp2)).1⟩
  · intro x _
    dsimp only [sh]
    abel
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hpos := (pos_first l hl hL v I a hI p.1 hp1 p.2 (Finset.mem_range.mp hp2)).2
    rcases p with ⟨c, i⟩
    dsimp only at hpos ⊢
    rw [hpos]
    refine Prod.ext ?_ rfl
    dsimp only [sh]
    abel
  · intro x _
    congr 1
    dsimp only [sh]
    abel

private lemma sum_second_gen {M : Type*} [AddCommMonoid M] (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (v I : T3 L) (a : Fin 3) (hI : ValidCell l I) (F : T3 L → M) :
    ∑ x ∈ fullCell l v (nxtCell l I a), F x =
      ∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenB l I a), F (sh a (lenA l I a + i) c) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun x => (x - Pi.single a (((lenA l I a + cellPos l v a x : ℕ) : ZMod L)), cellPos l v a x))
    (fun p => sh a (lenA l I a + p.2) p.1)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hI' : ValidCell l (nxtCell l I a) := valid_nxt l hl (by omega) I a hI
    have hidx : cellIdx l v x = nxtCell l I a := (Finset.mem_filter.mp hx).2
    have hcoords := (cellIdx_eq_iff l hl (by omega) v x (nxtCell l I a) hI').mp hidx
    have ha_bounds := hcoords a
    have hpos_lt : cellPos l v a x < lenB l I a := by
      unfold cellPos lenB
      rw [hidx]
      omega
    have hxa : (x a - v a).val = (nxtCell l I a a).val * l + cellPos l v a x := by
      unfold cellPos
      rw [hidx]
      omega
    set c : T3 L := x - Pi.single a (((lenA l I a + cellPos l v a x : ℕ) : ZMod L))
    have hca_eq : c a = x a - (((lenA l I a + cellPos l v a x : ℕ) : ZMod L)) := by simp [c]
    have hca : c a - v a = (((I a).val * l : ℕ) : ZMod L) := by
      by_cases hq : (I a).val + 1 < L / l
      · have hnxt : (nxtCell l I a a).val = (I a).val + 1 := by
          rw [val_nxtCell_self l hl (by omega) I a, if_pos hq]
        have hlenA : lenA l I a = l := by
          unfold lenA lenCell
          rw [if_neg (by omega)]
        have hval_eq : (x a - v a).val = (I a).val * l + (lenA l I a + cellPos l v a x) := by
          rw [hxa, hnxt, hlenA, Nat.succ_mul]
          omega
        calc c a - v a
            = (x a - v a) - (((lenA l I a + cellPos l v a x : ℕ) : ZMod L)) := by
              rw [hca_eq]; abel
          _ = (((x a - v a).val : ℕ) : ZMod L) - (((lenA l I a + cellPos l v a x : ℕ) : ZMod L)) := by
              rw [ZMod.natCast_zmod_val]
          _ = (((I a).val * l : ℕ) : ZMod L) + (((lenA l I a + cellPos l v a x : ℕ) : ZMod L)) -
                (((lenA l I a + cellPos l v a x : ℕ) : ZMod L)) := by
              rw [hval_eq, Nat.cast_add]
          _ = (((I a).val * l : ℕ) : ZMod L) := by abel
      · have hIa := hI a
        have hqeq : (I a).val + 1 = L / l := by omega
        have hnxt : (nxtCell l I a a).val = 0 := by
          rw [val_nxtCell_self l hl (by omega) I a, if_neg hq]
        have hval_eq : (x a - v a).val = cellPos l v a x := by
          rw [hxa, hnxt, Nat.zero_mul, Nat.zero_add]
        have hsum : (((I a).val * l : ℕ) : ZMod L) + (lenA l I a : ZMod L) = 0 := by
          unfold lenA
          rw [← Nat.cast_add, cell_end_eq l L (I a).val hl (by omega) hqeq, ZMod.natCast_self]
        calc c a - v a
            = (x a - v a) - (((lenA l I a + cellPos l v a x : ℕ) : ZMod L)) := by
              rw [hca_eq]; abel
          _ = ((cellPos l v a x : ℕ) : ZMod L) - ((lenA l I a : ZMod L) + ((cellPos l v a x : ℕ) : ZMod L)) := by
              rw [← ZMod.natCast_zmod_val (x a - v a), hval_eq, Nat.cast_add]
          _ = -(lenA l I a : ZMod L) + 0 := by abel
          _ = -(lenA l I a : ZMod L) + ((((I a).val * l : ℕ) : ZMod L) + (lenA l I a : ZMod L)) := by
              rw [hsum]
          _ = (((I a).val * l : ℕ) : ZMod L) := by abel
    have hIl_lt : (I a).val * l < L := by
      have h1 := cell_end_le l L (I a).val hl (by omega) (hI a)
      have h2 := (lenCell_bounds l L (I a).val hl (by omega)).1
      omega
    have hca_val : (c a - v a).val = (I a).val * l := by
      rw [hca]
      exact val_natCast_lt hIl_lt
    have hc_idx : cellIdx l v c = I := by
      rw [cellIdx_eq_iff l hl (by omega) v c I hI]
      intro j
      by_cases hja : j = a
      · subst j
        rw [hca_val]
        have hlen := (lenCell_bounds l L (I a).val hl (by omega)).1
        omega
      · have hcj : c j = x j := by simp [c, hja]
        have hnxt_j : nxtCell l I a j = I j := by
          unfold nxtCell
          exact update_at_ne _ _ _ _ hja
        have hj := hcoords j
        rw [hnxt_j] at hj
        rw [hcj]
        exact hj
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hpos_lt⟩
    exact (mem_cross_iff l hl (by omega) v I a hI c).mpr ⟨hc_idx, hca_val⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (pos_second l hl hL v I a hI p.1 hp1 p.2 (Finset.mem_range.mp hp2)).1⟩
  · intro x _
    dsimp only [sh]
    abel
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hpos := (pos_second l hl hL v I a hI p.1 hp1 p.2 (Finset.mem_range.mp hp2)).2
    rcases p with ⟨c, i⟩
    dsimp only at hpos ⊢
    rw [hpos]
    refine Prod.ext ?_ rfl
    dsimp only [sh]
    abel
  · intro x _
    congr 1
    dsimp only [sh]
    abel

open Classical in
/-- A sum over the first cell is a sum over the lines. -/
theorem sum_first (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T3 L) (a : Fin 3) (hI : ValidCell l I) (F : T3 L → ℝ) :
    ∑ x, (if cellIdx l v x = I then F x else 0) = ∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenA l I a), F (sh a i c) := by
  have h : (∑ x, if cellIdx l v x = I then F x else 0) = ∑ x ∈ fullCell l v I, F x := by
    rw [fullCell, Finset.sum_filter]
  rw [h]
  exact sum_first_gen l hl hL v I a hI F

open Classical in
/-- A sum over the second cell is a sum over the same lines. -/
theorem sum_second (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T3 L) (a : Fin 3) (hI : ValidCell l I) (F : T3 L → ℝ) :
    ∑ x, (if cellIdx l v x = nxtCell l I a then F x else 0) =
      ∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenB l I a), F (sh a (lenA l I a + i) c) := by
  have h : (∑ x, if cellIdx l v x = nxtCell l I a then F x else 0) = ∑ x ∈ fullCell l v (nxtCell l I a), F x := by
    rw [fullCell, Finset.sum_filter]
  rw [h]
  exact sum_second_gen l hl hL v I a hI F

private lemma sum_range_gt (n k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.range n, if k < i then (1 : ℕ) else 0) = n - k - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hkm : k < m
    · rw [ih hkm, if_pos hkm]
      omega
    · have hkeq : k = m := by omega
      subst hkeq
      have h0 : (∑ i ∈ Finset.range k, if k < i then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi
          rw [if_neg (by omega)]
      rw [h0, if_neg (by omega)]
      omega

private lemma sum_range_le (n k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.range n, if i ≤ k then (1 : ℕ) else 0) = k + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hkm : k < m
    · rw [ih hkm, if_neg (by omega)]
    · have hkeq : k = m := by omega
      subst hkeq
      have h1 : (∑ i ∈ Finset.range k, if i ≤ k then (1 : ℕ) else 0) = k := by
        calc (∑ i ∈ Finset.range k, if i ≤ k then (1 : ℕ) else 0)
            = ∑ _i ∈ Finset.range k, (1 : ℕ) :=
              Finset.sum_congr rfl fun i hi => by
                rw [Finset.mem_range] at hi
                rw [if_pos (by omega)]
          _ = k := by simp
      rw [h1, if_pos (le_refl k)]

open Classical in
/-- The number of sites between the planes in the middle of the two cells is `ℓ` on every line. -/
theorem card_wall (l : ℕ) (hl : 2 ≤ l) (hL : 2 * l ≤ L) (v I : T3 L) (a : Fin 3) (hI : ValidCell l I) :
    (∀ x, wallL l v a x = I → cellIdx l v x = I ∨ cellIdx l v x = nxtCell l I a) ∧
      (Finset.univ.filter fun x => wallL l v a x = I).card = gapLen l I a * (cross l v I a).card := by
  have hl1 : 1 ≤ l := by omega
  have hL1 : l ≤ L := by omega
  have hpart1 : ∀ x, wallL l v a x = I → cellIdx l v x = I ∨ cellIdx l v x = nxtCell l I a := by
    intro x hx
    unfold wallL at hx
    split_ifs at hx with hb
    · exact Or.inl hx
    · right
      have h1 := congrArg (fun K => nxtCell l K a) hx
      rw [nxt_prv l hl1 hL1 (cellIdx l v x) a (valid_cellIdx l hl1 hL1 v x)] at h1
      exact h1
  refine ⟨hpart1, ?_⟩
  have hne : nxtCell l I a ≠ I := nxt_ne l hl1 hL I a hI
  have hprv_ne : prvCell l I a ≠ I := prv_ne l hl1 hL I a hI
  have hsplit : (Finset.univ.filter fun x => wallL l v a x = I).card =
      (∑ x ∈ fullCell l v I, if wallL l v a x = I then (1 : ℕ) else 0) +
      (∑ x ∈ fullCell l v (nxtCell l I a), if wallL l v a x = I then (1 : ℕ) else 0) := by
    rw [Finset.card_filter, fullCell, fullCell, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hw : wallL l v a x = I
    · rcases hpart1 x hw with h1 | h2
      · simp [hw, h1, hne.symm]
      · simp [hw, h2, hne]
    · simp [hw]
  rw [hsplit,
    sum_first_gen l hl1 hL v I a hI (fun x => if wallL l v a x = I then (1 : ℕ) else 0),
    sum_second_gen l hl1 hL v I a hI (fun x => if wallL l v a x = I then (1 : ℕ) else 0)]
  have hlenA_ge : 2 ≤ lenA l I a := by
    have := (len_bounds l hl1 hL1 I a hI).1
    omega
  have hlenB_ge : 2 ≤ lenB l I a := by
    have := (len_bounds l hl1 hL1 I a hI).2.2.1
    omega
  have hS1 : (∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenA l I a),
      if wallL l v a (sh a i c) = I then (1 : ℕ) else 0) =
      (cross l v I a).card * (lenA l I a - lenA l I a / 2 - 1) := by
    calc (∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenA l I a),
          if wallL l v a (sh a i c) = I then (1 : ℕ) else 0)
        = ∑ _c ∈ cross l v I a, (lenA l I a - lenA l I a / 2 - 1) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            calc (∑ i ∈ Finset.range (lenA l I a), if wallL l v a (sh a i c) = I then (1 : ℕ) else 0)
                = ∑ i ∈ Finset.range (lenA l I a), if lenA l I a / 2 < i then (1 : ℕ) else 0 := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    have ⟨hidx, hpos⟩ := pos_first l hl1 hL v I a hI c hc i (Finset.mem_range.mp hi)
                    have hiff : wallL l v a (sh a i c) = I ↔ lenA l I a / 2 < i := by
                      unfold wallL Behind lenA
                      rw [hidx, hpos]
                      by_cases hb : lenCell l L (I a).val / 2 < i
                      · simp [hb]
                      · simp [hb, hprv_ne]
                    by_cases h : lenA l I a / 2 < i
                    · rw [if_pos (hiff.mpr h), if_pos h]
                    · rw [if_neg (mt hiff.mp h), if_neg h]
              _ = lenA l I a - lenA l I a / 2 - 1 :=
                    sum_range_gt (lenA l I a) (lenA l I a / 2) (by omega)
      _ = (cross l v I a).card * (lenA l I a - lenA l I a / 2 - 1) := by
            simp [Finset.sum_const]
  have hS2 : (∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenB l I a),
      if wallL l v a (sh a (lenA l I a + i) c) = I then (1 : ℕ) else 0) =
      (cross l v I a).card * (lenB l I a / 2 + 1) := by
    calc (∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenB l I a),
          if wallL l v a (sh a (lenA l I a + i) c) = I then (1 : ℕ) else 0)
        = ∑ _c ∈ cross l v I a, (lenB l I a / 2 + 1) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            calc (∑ i ∈ Finset.range (lenB l I a), if wallL l v a (sh a (lenA l I a + i) c) = I then (1 : ℕ) else 0)
                = ∑ i ∈ Finset.range (lenB l I a), if i ≤ lenB l I a / 2 then (1 : ℕ) else 0 := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    have ⟨hidx, hpos⟩ := pos_second l hl1 hL v I a hI c hc i (Finset.mem_range.mp hi)
                    have hiff : wallL l v a (sh a (lenA l I a + i) c) = I ↔ i ≤ lenB l I a / 2 := by
                      unfold wallL Behind lenB
                      rw [hidx, hpos, prv_nxt l hl1 hL1 I a hI]
                      by_cases hb : lenCell l L (nxtCell l I a a).val / 2 < i
                      · simp [hb, hne]
                      · simp [hb]
                        omega
                    by_cases h : i ≤ lenB l I a / 2
                    · rw [if_pos (hiff.mpr h), if_pos h]
                    · rw [if_neg (mt hiff.mp h), if_neg h]
              _ = lenB l I a / 2 + 1 :=
                    sum_range_le (lenB l I a) (lenB l I a / 2) (by omega)
      _ = (cross l v I a).card * (lenB l I a / 2 + 1) := by
            simp [Finset.sum_const]
  rw [hS1, hS2, ← Nat.mul_add, Nat.mul_comm]
  congr 1
  unfold gapLen
  change (lenA l I a - lenA l I a / 2 - 1) + (lenB l I a / 2 + 1) =
    lenA l I a - lenA l I a / 2 + lenB l I a / 2
  omega

private lemma card_coord_interval (v₀ : ZMod L) (b len : ℕ) (hbl : b + len ≤ L) :
    (Finset.univ.filter fun t : ZMod L => b ≤ (t - v₀).val ∧ (t - v₀).val < b + len).card = len := by
  have heq : (Finset.univ.filter fun t : ZMod L => b ≤ (t - v₀).val ∧ (t - v₀).val < b + len) =
      (Finset.range len).image (fun k => v₀ + ((b + k : ℕ) : ZMod L)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(t - v₀).val - b, by omega, ?_⟩
      have hbk : b + ((t - v₀).val - b) = (t - v₀).val := by omega
      rw [hbk, ZMod.natCast_zmod_val]
      abel
    · rintro ⟨k, hk, rfl⟩
      have hsub : v₀ + ((b + k : ℕ) : ZMod L) - v₀ = ((b + k : ℕ) : ZMod L) := by abel
      rw [hsub, val_natCast_lt (by omega)]
      omega
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ h
  have hk₁' : k₁ < len := Finset.mem_range.mp (Finset.mem_coe.mp hk₁)
  have hk₂' : k₂ < len := Finset.mem_range.mp (Finset.mem_coe.mp hk₂)
  have h' : ((b + k₁ : ℕ) : ZMod L) = ((b + k₂ : ℕ) : ZMod L) := add_left_cancel h
  have hv := congrArg ZMod.val h'
  rw [val_natCast_lt (by omega), val_natCast_lt (by omega)] at hv
  omega

private lemma prod_three_bounds (a : Fin 3) (f : Fin 3 → ℕ) (l : ℕ)
    (ha : f a = 1) (hne : ∀ j, j ≠ a → l ≤ f j ∧ f j ≤ 2 * l) :
    l ^ 2 ≤ ∏ j : Fin 3, f j ∧ ∏ j : Fin 3, f j ≤ 4 * l ^ 2 := by
  rw [Fin.prod_univ_three]
  fin_cases a
  · have h0 : f 0 = 1 := ha
    have ⟨h1l, h1u⟩ := hne 1 (by decide)
    have ⟨h2l, h2u⟩ := hne 2 (by decide)
    rw [h0, one_mul]
    exact ⟨by calc l ^ 2 = l * l := by ring
        _ ≤ f 1 * f 2 := Nat.mul_le_mul h1l h2l,
      by calc f 1 * f 2 ≤ (2 * l) * (2 * l) := Nat.mul_le_mul h1u h2u
        _ = 4 * l ^ 2 := by ring⟩
  · have ⟨h0l, h0u⟩ := hne 0 (by decide)
    have h1 : f 1 = 1 := ha
    have ⟨h2l, h2u⟩ := hne 2 (by decide)
    rw [h1, mul_one]
    exact ⟨by calc l ^ 2 = l * l := by ring
        _ ≤ f 0 * f 2 := Nat.mul_le_mul h0l h2l,
      by calc f 0 * f 2 ≤ (2 * l) * (2 * l) := Nat.mul_le_mul h0u h2u
        _ = 4 * l ^ 2 := by ring⟩
  · have ⟨h0l, h0u⟩ := hne 0 (by decide)
    have ⟨h1l, h1u⟩ := hne 1 (by decide)
    have h2 : f 2 = 1 := ha
    rw [h2, mul_one]
    exact ⟨by calc l ^ 2 = l * l := by ring
        _ ≤ f 0 * f 1 := Nat.mul_le_mul h0l h1l,
      by calc f 0 * f 1 ≤ (2 * l) * (2 * l) := Nat.mul_le_mul h0u h1u
        _ = 4 * l ^ 2 := by ring⟩

/-- The number of lines. -/
theorem card_cross (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v I : T3 L) (a : Fin 3) (hI : ValidCell l I) :
    l ^ 2 ≤ (cross l v I a).card ∧ (cross l v I a).card ≤ 4 * l ^ 2 ∧
      (fullCell l v I).card = lenA l I a * (cross l v I a).card ∧
      (fullCell l v (nxtCell l I a)).card = lenB l I a * (cross l v I a).card := by
  have hL1 : l ≤ L := by omega
  have hfc1 : (fullCell l v I).card = lenA l I a * (cross l v I a).card := by
    have h := sum_first_gen l hl hL v I a hI (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h
    rw [h, Nat.mul_comm]
  have hfc2 : (fullCell l v (nxtCell l I a)).card = lenB l I a * (cross l v I a).card := by
    have h := sum_second_gen l hl hL v I a hI (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h
    rw [h, Nat.mul_comm]
  let S : Fin 3 → Finset (ZMod L) := fun j =>
    if j = a then {v a + (((I a).val * l : ℕ) : ZMod L)}
    else Finset.univ.filter fun t : ZMod L =>
      (I j).val * l ≤ (t - v j).val ∧ (t - v j).val < (I j).val * l + lenCell l L (I j).val
  have hIl_lt : (I a).val * l < L := by
    have h1 := cell_end_le l L (I a).val hl hL1 (hI a)
    have h2 := (lenCell_bounds l L (I a).val hl hL1).1
    omega
  have hcross_eq : cross l v I a = Fintype.piFinset S := by
    ext x
    rw [mem_cross_iff l hl hL1 v I a hI x, cellIdx_eq_iff l hl hL1 v x I hI, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hcoords, hva⟩ j
      dsimp only [S]
      split_ifs with hja
      · subst j
        rw [Finset.mem_singleton]
        have h1 : x a - v a = (((I a).val * l : ℕ) : ZMod L) := by
          rw [← ZMod.natCast_zmod_val (x a - v a), hva]
        calc x a = v a + (x a - v a) := by abel
          _ = v a + (((I a).val * l : ℕ) : ZMod L) := by rw [h1]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoords j⟩
    · intro hx
      have hva : (x a - v a).val = (I a).val * l := by
        have ha := hx a
        dsimp only [S] at ha
        rw [if_pos rfl, Finset.mem_singleton] at ha
        have hsub : x a - v a = (((I a).val * l : ℕ) : ZMod L) := by
          rw [ha]
          abel
        rw [hsub]
        exact val_natCast_lt hIl_lt
      refine ⟨?_, hva⟩
      intro j
      by_cases hja : j = a
      · subst j
        rw [hva]
        have hlen := (lenCell_bounds l L (I a).val hl hL1).1
        omega
      · have hj := hx j
        dsimp only [S] at hj
        rw [if_neg hja] at hj
        exact (Finset.mem_filter.mp hj).2
  have hS : ∀ j : Fin 3, (j = a → (S j).card = 1) ∧ (j ≠ a → l ≤ (S j).card ∧ (S j).card ≤ 2 * l) := by
    intro j
    constructor
    · intro hja
      dsimp only [S]
      rw [if_pos hja, Finset.card_singleton]
    · intro hja
      dsimp only [S]
      rw [if_neg hja, card_coord_interval (v j) ((I j).val * l) (lenCell l L (I j).val)
        (cell_end_le l L (I j).val hl hL1 (hI j))]
      exact lenCell_bounds l L (I j).val hl hL1
  have hbounds : l ^ 2 ≤ (cross l v I a).card ∧ (cross l v I a).card ≤ 4 * l ^ 2 := by
    rw [hcross_eq, Fintype.card_piFinset]
    exact prod_three_bounds a (fun j => (S j).card) l ((hS a).1 rfl) (fun j hj => (hS j).2 hj)
  exact ⟨hbounds.1, hbounds.2, hfc1, hfc2⟩

end HubbardTexture
