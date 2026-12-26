-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Crossover.Grid
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Torus bonds inside and between the boxes -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Crossover

open scoped BigOperators InnerProductSpace

/-- The unit step in direction `p.1`, forwards or backwards. -/
def stepBy {d L : ℕ} (p : Fin d × Bool) (x : Site d L) : Site d L :=
  x + Pi.single p.1 (if p.2 then 1 else -1)

section Steps

variable {d L : ℕ}

lemma one_ne_zero_zmod (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero

lemma one_ne_neg_one_zmod (hL : 3 ≤ L) : (1 : ZMod L) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod L) = 0 := by
    push_cast
    calc (2 : ZMod L) = 1 + 1 := by norm_num
      _ = 1 + -1 := by rw [← h]
      _ = 0 := by ring
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)

lemma stepSign_ne_zero (hL : 2 ≤ L) (b : Bool) : (if b then (1 : ZMod L) else -1) ≠ 0 := by
  have := one_ne_zero_zmod hL
  cases b <;> simp [this]

lemma adj_stepBy (hL : 2 ≤ L) (p : Fin d × Bool) (x : Site d L) :
    (torusGraph d L).Adj x (stepBy p x) := by
  refine ⟨fun h => ?_, p.1, ?_⟩
  · have h1 := congrFun h p.1
    simp only [stepBy, Pi.add_apply, Pi.single_eq_same, left_eq_add] at h1
    exact stepSign_ne_zero hL p.2 h1
  · unfold stepBy
    cases p.2
    · right
      funext k
      by_cases hk : k = p.1
      · subst hk; simp
      · simp [hk]
    · left; simp

lemma exists_stepBy {x y : Site d L} (h : (torusGraph d L).Adj x y) : ∃ p, y = stepBy p x := by
  obtain ⟨-, j, h | h⟩ := h
  · exact ⟨(j, true), by simpa [stepBy] using h⟩
  · refine ⟨(j, false), ?_⟩
    subst h
    funext k
    by_cases hk : k = j
    · subst hk; simp [stepBy]
    · simp [stepBy, hk]

lemma stepBy_injective (hL : 3 ≤ L) (x : Site d L) :
    Function.Injective fun p : Fin d × Bool => stepBy p x := by
  rintro ⟨j, b⟩ ⟨k, c⟩ h
  have h1 := congrFun h j
  simp only [stepBy, Pi.add_apply, Pi.single_eq_same, add_right_inj] at h1
  have hjk : j = k := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at h1
    exact stepSign_ne_zero (by omega) b h1
  subst hjk
  rw [Pi.single_eq_same] at h1
  have h2 := one_ne_neg_one_zmod hL
  cases b <;> cases c <;> simp_all

variable [NeZero L]

lemma sum_stepBy_le (hL : 3 ≤ L) (x : Site d L) {g : Site d L → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∑ p, g (stepBy p x) ≤ ∑ y, if (torusGraph d L).Adj x y then g y else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_image (f := g) (s := Finset.univ) (g := fun p => stepBy p x)
    ((stepBy_injective hL x).injOn)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hg y
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
  simpa using adj_stepBy (by omega) p x

lemma sum_adj_le (x : Site d L) {g : Site d L → ℝ} (hg : ∀ y, 0 ≤ g y) :
    (∑ y, if (torusGraph d L).Adj x y then g y else 0) ≤ ∑ p, g (stepBy p x) := by
  classical
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.image fun p => stepBy p x)
    (fun y hy => ?_) fun y _ _ => hg y).trans
    (Finset.sum_image_le_of_nonneg fun p _ => hg _)
  obtain ⟨p, rfl⟩ := exists_stepBy (Finset.mem_filter.mp hy).2
  exact Finset.mem_image_of_mem _ (Finset.mem_univ p)

end Steps

variable {d L : ℕ} [NeZero L] {q : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### The box forms are dominated by the torus form -/

omit [NeZero L] in
lemma boxPt_add (c : Site d L) (v : Fin d → ℕ) (j : Fin d) :
    boxPt c (v + Pi.single j 1) = stepBy (j, true) (boxPt c v) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [boxPt, stepBy, add_assoc]
  · simp [boxPt, stepBy, hk]

omit [NeZero L] in
lemma boxPt_sub (c : Site d L) (v : Fin d → ℕ) (j : Fin d) :
    boxPt c v = stepBy (j, false) (boxPt c (v + Pi.single j 1)) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [boxPt, stepBy]; ring
  · simp [boxPt, stepBy, hk]

lemma ordCost_nonneg {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V) (x y : V)
    (ψ : TJConf V → H) : 0 ≤ ordCost s x y ψ :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma sum_box_eq (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q) (g : Site d L → ℝ) :
    ∑ v ∈ boxIdx (sides L q B), g (boxPt (corner L q B) v) = ∑ x, if cell q x = B then g x else 0 := by
  classical
  rw [← Finset.sum_filter, ← image_pt hq hB, Finset.sum_image (pt_injOn hq hB)]

lemma kinBox_le (hL : 3 ≤ L) (hq : 1 ≤ q) {B : Fin d → ℕ} (hB : B ∈ cells d L q)
    (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → H) :
    kinBox s (corner L q B) (sides L q B) ψ ≤
      ∑ x, if cell q x = B then
        ∑ y, (if (torusGraph d L).Adj x y then ordCost s x y ψ else 0) else 0 := by
  classical
  set c := corner L q B
  set ℓ := sides L q B
  have hn := fun x y => ordCost_nonneg s x y ψ
  have h1 : ∑ v ∈ boxIdx ℓ, ∑ j, (if v j + 1 < ℓ j then
      ordCost s (boxPt c v) (boxPt c (v + Pi.single j 1)) ψ else 0) ≤
      ∑ x, if cell q x = B then ∑ j, ordCost s x (stepBy (j, true) x) ψ else 0 := by
    rw [← sum_box_eq hq hB]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => ?_
    rw [boxPt_add]
    split_ifs
    exacts [le_rfl, hn _ _]
  have h2 : ∑ v ∈ boxIdx ℓ, ∑ j, (if v j + 1 < ℓ j then
      ordCost s (boxPt c (v + Pi.single j 1)) (boxPt c v) ψ else 0) ≤
      ∑ x, if cell q x = B then ∑ j, ordCost s x (stepBy (j, false) x) ψ else 0 := by
    rw [← sum_box_eq hq hB, Finset.sum_comm, Finset.sum_comm (s := boxIdx _)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun v : Fin d → ℕ => v + Pi.single j 1)
        ((boxIdx ℓ).filter fun v => v j + 1 < ℓ j : Set (Fin d → ℕ)) :=
      fun v _ w _ h => add_right_cancel h
    calc ∑ v ∈ (boxIdx ℓ).filter (fun v => v j + 1 < ℓ j),
          ordCost s (boxPt c (v + Pi.single j 1)) (boxPt c v) ψ
        = ∑ v ∈ (boxIdx ℓ).filter (fun v => v j + 1 < ℓ j),
          ordCost s (boxPt c (v + Pi.single j 1))
            (stepBy (j, false) (boxPt c (v + Pi.single j 1))) ψ :=
          Finset.sum_congr rfl fun v _ => by rw [← boxPt_sub]
      _ = ∑ w ∈ ((boxIdx ℓ).filter fun v => v j + 1 < ℓ j).image (fun v => v + Pi.single j 1),
          ordCost s (boxPt c w) (stepBy (j, false) (boxPt c w)) ψ := by
          rw [Finset.sum_image hinj]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => hn _ _
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
          refine mem_boxIdx.mpr fun k => ?_
          by_cases hk : k = j
          · subst hk; simpa using hv2
          · simpa [hk] using mem_boxIdx.mp hv1 k
  have h3 : kinBox s c ℓ ψ = ∑ v ∈ boxIdx ℓ, ∑ j, (if v j + 1 < ℓ j then
      ordCost s (boxPt c v) (boxPt c (v + Pi.single j 1)) ψ else 0) +
      ∑ v ∈ boxIdx ℓ, ∑ j, (if v j + 1 < ℓ j then
      ordCost s (boxPt c (v + Pi.single j 1)) (boxPt c v) ψ else 0) := by
    unfold kinBox
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h3]
  refine (add_le_add h1 h2).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · refine le_trans (le_of_eq ?_) (sum_stepBy_le hL x fun y => hn x y)
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp
  · simp

/-- The box forms add up to at most the torus form. -/
lemma sum_kinBox_le (hL : 3 ≤ L) (hq : 1 ≤ q) (hqL : q ≤ L) (s : SignRule (Site d L))
    (ψ : TJConf (Site d L) → H) :
    ∑ B ∈ cells d L q, kinBox s (corner L q B) (sides L q B) ψ ≤ kin s (torusGraph d L) ψ := by
  refine (Finset.sum_le_sum fun B hB => kinBox_le hL hq hB s ψ).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (cell_mem_cells hq hqL x)]

lemma kin_nonneg {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (ψ : TJConf V → H) : 0 ≤ kin s G ψ :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    exacts [ordCost_nonneg s x y ψ, le_rfl]

/-! ### Boundary bonds and dimers -/

lemma card_leave_boxes (hq : 1 ≤ q) {Y : Finset (Fin d → ℕ)} (hY : Y ⊆ cells d L q) (p : Fin d × Bool) :
    (Finset.univ.filter fun x : Site d L => cell q x ∈ Y ∧ cell q (stepBy p x) ≠ cell q x).card ≤
      Y.card * (2 * q) ^ (d - 1) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := cell q) (t := Y)
    fun x hx => (Finset.mem_filter.mp hx).2.1, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun B hB => ?_
  refine le_trans (Finset.card_le_card fun x hx => ?_) (card_leave_box hq (hY hB) p.1
    (u := if p.2 then 1 else -1) (by cases p.2 <;> simp))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨⟨-, h2⟩, h3⟩ := hx
  exact ⟨h3, h3 ▸ h2⟩

/-- Number of ordered bonds leaving the boxes in `Y`. -/
lemma sum_boundary_le (hq : 1 ≤ q) {Y : Finset (Fin d → ℕ)} (hY : Y ⊆ cells d L q) :
    (∑ x : Site d L, ∑ y : Site d L,
        if (torusGraph d L).Adj x y ∧ cell q x ∈ Y ∧ cell q y ≠ cell q x then (1 : ℝ) else 0) ≤
      Y.card * (2 * d * (2 * q) ^ (d - 1)) := by
  classical
  calc _ ≤ ∑ x : Site d L, ∑ p, if cell q x ∈ Y ∧ cell q (stepBy p x) ≠ cell q x then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine le_trans (le_of_eq ?_) (sum_adj_le x
          (g := fun y => if cell q x ∈ Y ∧ cell q y ≠ cell q x then (1 : ℝ) else 0)
          fun y => by split_ifs <;> norm_num)
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : (torusGraph d L).Adj x y <;> simp [h]
    _ = ∑ p : Fin d × Bool, ((Finset.univ.filter fun x : Site d L =>
          cell q x ∈ Y ∧ cell q (stepBy p x) ≠ cell q x).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_boole]
    _ ≤ ∑ p : Fin d × Bool, ((Y.card * (2 * q) ^ (d - 1) : ℕ) : ℝ) :=
        Finset.sum_le_sum fun p _ => by exact_mod_cast card_leave_boxes hq hY p
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring

/-- Left ends of the dimers along the axis `j` inside the boxes of `Y`. -/
def dimerLeft (L q : ℕ) [NeZero L] (j : Fin d) (Y : Finset (Fin d → ℕ)) : Finset (Site d L) :=
  Finset.univ.filter fun x => cell q x ∈ Y ∧ Even (x j).val ∧ cell q (stepBy (j, true) x) = cell q x

omit [NeZero L] in
lemma stepBy_true_apply (j : Fin d) (x : Site d L) : stepBy (j, true) x j = x j + 1 := by
  simp [stepBy]

omit [NeZero L] in
lemma stepBy_injective_left (p : Fin d × Bool) : Function.Injective (stepBy p : Site d L → Site d L) :=
  fun _ _ h => add_right_cancel h

omit [NeZero L] in
lemma stepBy_true_false (j : Fin d) (x : Site d L) : stepBy (j, true) (stepBy (j, false) x) = x := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [stepBy]
  · simp [stepBy, hk]

lemma stepBy_not_mem_dimerLeft (hL : Even L) (j : Fin d) (Y : Finset (Fin d → ℕ)) :
    ∀ x ∈ dimerLeft L q j Y, stepBy (j, true) x ∉ dimerLeft L q j Y := by
  intro x hx hx'
  simp only [dimerLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
  have h1 := hx.2.1
  have h2 := hx'.2.1
  have hlt : (x j).val < L := ZMod.val_lt _
  rw [stepBy_true_apply, val_add_one' (by
    rcases Nat.lt_or_ge ((x j).val + 1) L with h | h
    · exact h
    · exfalso
      have : (x j).val + 1 = L := by omega
      rw [Nat.even_iff] at h1 hL
      omega)] at h2
  rw [Nat.even_iff] at h1 h2
  omega

/-- The dimers cover the boxes up to the boundary. -/
lemma card_dimerLeft (hq : 1 ≤ q) (j : Fin d) {Y : Finset (Fin d → ℕ)} (hY : Y ⊆ cells d L q) :
    Y.card * q ^ d ≤ 2 * (dimerLeft L q j Y).card + 2 * (Y.card * (2 * q) ^ (d - 1)) := by
  classical
  have h1 : Y.card * q ^ d ≤ (Finset.univ.filter fun x : Site d L => cell q x ∈ Y).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cell q) (t := Y)
      (s := Finset.univ.filter fun x : Site d L => cell q x ∈ Y)
      (fun x hx => by simpa using hx), ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun B hB => (card_cell hq (hY hB)).trans
      (Finset.card_le_card fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx ▸ hB, hx⟩
  let N : Bool → Finset (Site d L) := fun b =>
    Finset.univ.filter fun x => cell q x ∈ Y ∧ cell q (stepBy (j, b) x) ≠ cell q x
  have h2 : (Finset.univ.filter fun x : Site d L => cell q x ∈ Y) ⊆
      (dimerLeft L q j Y ∪ (dimerLeft L q j Y).image (stepBy (j, true))) ∪ (N true ∪ N false) := by
    intro x hx
    have hxY : cell q x ∈ Y := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_union, Finset.mem_image, dimerLeft, N, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases ht : cell q (stepBy (j, true) x) = cell q x
    · by_cases hf : cell q (stepBy (j, false) x) = cell q x
      · left
        rcases Nat.even_or_odd (x j).val with he | ho
        · exact Or.inl ⟨hxY, he, ht⟩
        · refine Or.inr ⟨stepBy (j, false) x, ⟨hf ▸ hxY, ?_, ?_⟩, stepBy_true_false j x⟩
          · have e : stepBy (j, false) x j = x j - 1 := by simp [stepBy, sub_eq_add_neg]
            rw [Nat.odd_iff] at ho
            rw [e, val_sub_one' (by omega), Nat.even_iff]
            omega
          · rw [stepBy_true_false, hf]
      · exact Or.inr (Or.inr ⟨hxY, hf⟩)
    · exact Or.inr (Or.inl ⟨hxY, ht⟩)
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h4 := Finset.card_union_le (dimerLeft L q j Y) ((dimerLeft L q j Y).image (stepBy (j, true)))
  have h5 := Finset.card_union_le (N true) (N false)
  have h6 : ((dimerLeft L q j Y).image (stepBy (j, true))).card ≤ (dimerLeft L q j Y).card :=
    Finset.card_image_le
  have h7 : (N true).card ≤ _ := card_leave_boxes hq hY (j, true)
  have h8 : (N false).card ≤ _ := card_leave_boxes hq hY (j, false)
  omega

end HubbardCoexistence.Phys.Crossover
