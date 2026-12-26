-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.Words
import Mathlib

/-!
# Weights of a set of designated pairs and a set of marks

`wA A Y` sums the weights of all words whose letters are the marks `Y` and the pairs `A`, each once.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Wind

open scoped BigOperators

/-! ### Reindexing -/

/-- Comparison of sums along a map that is injective on the support. -/
lemma sum_le_sum_inj {α β : Type*} {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ}
    (i : α → β) (hi : ∀ a ∈ s, f a ≠ 0 → i a ∈ t)
    (inj : ∀ a ∈ s, f a ≠ 0 → ∀ a' ∈ s, f a' ≠ 0 → i a = i a' → a = a')
    (h : ∀ a ∈ s, f a ≠ 0 → f a ≤ g (i a)) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  calc _ ≤ ∑ a ∈ s.filter (fun a => f a ≠ 0), g (i a) :=
        Finset.sum_le_sum fun a ha => h a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    _ = ∑ b ∈ (s.filter fun a => f a ≠ 0).image i, g b := by
        rw [Finset.sum_image]
        intro a ha a' ha' e
        have h1 := Finset.mem_filter.mp ha
        have h2 := Finset.mem_filter.mp ha'
        exact inj a h1.1 h1.2 a' h2.1 h2.2 e
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b hb _ => hg b hb
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        have h1 := Finset.mem_filter.mp ha
        exact hi a h1.1 h1.2

section Ords

variable {α : Type*} [DecidableEq α]

/-- All orderings of a finite set. -/
def ords (s : Finset α) : Finset (List α) := s.toList.permutations.toFinset

lemma mem_ords {s : Finset α} {l : List α} : l ∈ ords s ↔ l.Nodup ∧ l.toFinset = s := by
  unfold ords
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr s.nodup_toList, by rw [List.toFinset_eq_of_perm _ _ h, Finset.toList_toFinset]⟩
  · rintro ⟨h1, h2⟩
    exact List.perm_of_nodup_nodup_toFinset_eq h1 s.nodup_toList (by rw [h2, Finset.toList_toFinset])

lemma length_ords {s : Finset α} {l : List α} (h : l ∈ ords s) : l.length = s.card := by
  obtain ⟨h1, h2⟩ := mem_ords.mp h
  rw [← h2, List.toFinset_card_of_nodup h1]

lemma insertIdx_length_append (l₁ l₂ : List α) (c : α) :
    (l₁ ++ l₂).insertIdx l₁.length c = l₁ ++ c :: l₂ := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih => simp [ih]

lemma ords_insert_le {s : Finset α} {c : α} (hc : c ∉ s) {f : List α → ℝ} (hf : ∀ l, 0 ≤ f l) :
    ∑ l ∈ ords (insert c s), f l ≤
      ∑ l ∈ ords s, ∑ i ∈ Finset.range (l.length + 1), f (l.insertIdx i c) := by
  classical
  rw [Finset.sum_sigma']
  have key : ∀ l ∈ ords (insert c s), ∃ q : (_ : List α) × ℕ,
      q ∈ (ords s).sigma (fun l => Finset.range (l.length + 1)) ∧ q.1.insertIdx q.2 c = l := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_ords.mp hl
    have hcl : c ∈ l := by rw [← List.mem_toFinset, h2]; simp
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hcl
    refine ⟨⟨l₁ ++ l₂, l₁.length⟩, ?_, insertIdx_length_append _ _ _⟩
    have h3 := List.nodup_middle.mp h1
    rw [List.nodup_cons] at h3
    simp only [Finset.mem_sigma, Finset.mem_range, List.length_append]
    refine ⟨mem_ords.mpr ⟨h3.2, ?_⟩, by omega⟩
    ext x
    have h4 := congrArg (fun t => x ∈ t) h2
    simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
      List.mem_toFinset, eq_iff_iff] at h4
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset]
    have h5 : c ∉ l₁ ∧ c ∉ l₂ := by simpa using h3.1
    constructor
    · intro hx
      have hxc : x ≠ c := by rintro rfl; tauto
      tauto
    · intro hx
      have hxc : x ≠ c := by rintro rfl; exact hc hx
      tauto
  choose! i hi1 hi2 using key
  refine sum_le_sum_inj i (fun l hl _ => hi1 l hl) ?_ ?_ fun q _ => hf _
  · intro l hl _ l' hl' _ e
    rw [← hi2 l hl, ← hi2 l' hl', e]
  · intro l hl _
    rw [hi2 l hl]

lemma ords_image (e : α ≃ α) (s : Finset α) (f : List α → ℝ) :
    ∑ l ∈ ords (s.image e), f l = ∑ l ∈ ords s, f (l.map e) := by
  symm
  refine Finset.sum_nbij' (fun l => l.map e) (fun l => l.map e.symm) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    obtain ⟨h1, h2⟩ := mem_ords.mp hl
    refine mem_ords.mpr ⟨h1.map e.injective, ?_⟩
    rw [← h2]; ext x; simp
  · intro l hl
    obtain ⟨h1, h2⟩ := mem_ords.mp hl
    refine mem_ords.mpr ⟨h1.map e.symm.injective, ?_⟩
    ext x
    have := congrArg (fun t => e x ∈ t) h2
    simp only [List.mem_toFinset, Finset.mem_image, eq_iff_iff] at this
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨a', ha', e'⟩ := this.mp (by simpa using ha)
      rw [Equiv.apply_symm_apply] at e'
      rw [← e', Equiv.symm_apply_apply]; exact ha'
    · intro hx
      exact ⟨e x, this.mpr ⟨x, hx, rfl⟩, by simp⟩
  · intro l _; simp
  · intro l _; simp
  · intro l _; rfl

lemma swap_image {s : Finset α} {c c' : α} (hc : c ∈ s) (hc' : c' ∉ s) :
    s.image (Equiv.swap c c') = insert c' (s.erase c) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases h1 : y = c
    · subst h1; simp
    · have h2 : y ≠ c' := fun h => hc' (h ▸ hy)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact Or.inr ⟨h1, hy⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨c, hc, by simp⟩
    · exact ⟨x, h2, Equiv.swap_apply_of_ne_of_ne h1 fun h => hc' (h ▸ h2)⟩

lemma map_swap_middle {l₁ l₂ : List α} {c c' : α} (h : (l₁ ++ c :: l₂).Nodup)
    (hc' : c' ∉ l₁ ++ c :: l₂) :
    (l₁ ++ c :: l₂).map (Equiv.swap c c') = l₁ ++ c' :: l₂ := by
  have h3 := List.nodup_middle.mp h
  rw [List.nodup_cons] at h3
  have h5 : c ∉ l₁ ∧ c ∉ l₂ := by simpa using h3.1
  have h6 : c' ∉ l₁ ∧ c' ≠ c ∧ c' ∉ l₂ := by simpa using hc'
  have key : ∀ l : List α, c ∉ l → c' ∉ l → l.map (Equiv.swap c c') = l := by
    intro l h7 h8
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun x hx => ?_
    exact Equiv.swap_apply_of_ne_of_ne (fun h => h7 (h ▸ hx)) (fun h => h8 (h ▸ hx))
  rw [List.map_append, List.map_cons, key l₁ h5.1 h6.1, key l₂ h5.2 h6.2.2, Equiv.swap_apply_left]

end Ords

/-! ### The weights -/

variable {V : Type*} [DecidableEq V]

/-- Total weight of all words with marks `Y` and pairs `A`. -/
def wA (K : V → V → ℝ) (A : Finset (V × V)) (Y : Finset V) : ℝ :=
  ∑ l ∈ ords (Y.disjSum A), wt K none l

/-- Part of `wA` with active marks exactly `B`. -/
def wB (K : V → V → ℝ) (A : Finset (V × V)) (Y B : Finset V) : ℝ :=
  ∑ l ∈ ords (Y.disjSum A), if act l = B then wt K none l else 0

/-- Part of `wA` in which the mark `b` is active. -/
def wC (K : V → V → ℝ) (A : Finset (V × V)) (Y : Finset V) (b : V) : ℝ :=
  ∑ l ∈ ords (Y.disjSum A), if b ∈ act l then wt K none l else 0

section Basic

variable {K : V → V → ℝ} (hK : ∀ a b, 0 < K a b)
include hK

lemma wA_nonneg (A : Finset (V × V)) (Y : Finset V) : 0 ≤ wA K A Y :=
  Finset.sum_nonneg fun _ _ => wt_nonneg hK _ _

lemma wB_nonneg (A : Finset (V × V)) (Y B : Finset V) : 0 ≤ wB K A Y B :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [wt_nonneg hK]

lemma wC_nonneg (A : Finset (V × V)) (Y : Finset V) (b : V) : 0 ≤ wC K A Y b :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [wt_nonneg hK]

lemma wA_pos (A : Finset (V × V)) {Y : Finset V} (hY : Y.Nonempty) : 0 < wA K A Y := by
  obtain ⟨y, hy⟩ := hY
  have hmem : (Y.erase y).toList.map Sum.inl ++ A.toList.map Sum.inr ∈
      ords ((Y.erase y).disjSum A) := by
    refine mem_ords.mpr ⟨?_, ?_⟩
    · refine List.Nodup.append ?_ ?_ ?_
      · exact (Finset.nodup_toList _).map Sum.inl_injective
      · exact (Finset.nodup_toList _).map Sum.inr_injective
      · intro x hx hx'
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        simp at hx'
    · ext (x | x) <;> simp
  have hmem2 : Sum.inl y :: ((Y.erase y).toList.map Sum.inl ++ A.toList.map Sum.inr) ∈
      ords (Y.disjSum A) := by
    obtain ⟨h1, h2⟩ := mem_ords.mp hmem
    refine mem_ords.mpr ⟨List.nodup_cons.mpr ⟨?_, h1⟩, ?_⟩
    · simp
    · rw [List.toFinset_cons, h2]
      ext (x | x)
      · by_cases hx : x = y
        · subst hx; simpa using hy
        · simp [hx]
      · simp
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun l _ => wt_nonneg hK l none) hmem2)
  rw [wt_inl]
  exact wt_some_pos hK _ _

end Basic

omit [DecidableEq V] in
lemma countP_ords [DecidableEq V] {A : Finset (V × V)} {Y : Finset V} {l : List (Lett V)}
    (h : l ∈ ords (Y.disjSum A)) : l.countP (Sum.isRight ·) = A.card := by
  obtain ⟨h1, h2⟩ := mem_ords.mp h
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h1.filter _)]
  have : (l.filter (Sum.isRight ·)).toFinset = A.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    have h3 := congrArg (fun t => x ∈ t) h2
    simp only [List.mem_toFinset, eq_iff_iff] at h3
    rcases x with x | x <;> simp [h3]
  rw [this, Finset.card_map]

lemma act_card_ords {A : Finset (V × V)} {Y : Finset V} {l : List (Lett V)}
    (h : l ∈ ords (Y.disjSum A)) : (act l).card ≤ A.card := countP_ords h ▸ act_card l

lemma act_subset_ords {A : Finset (V × V)} {Y : Finset V} {l : List (Lett V)}
    (h : l ∈ ords (Y.disjSum A)) : act l ⊆ Y := by
  intro y hy
  have h1 := act_mem hy
  rw [← List.mem_toFinset, (mem_ords.mp h).2] at h1
  simpa using h1

lemma wB_ne_zero {K : V → V → ℝ} {A : Finset (V × V)} {Y B : Finset V} (h : wB K A Y B ≠ 0) :
    B ⊆ Y ∧ B.card ≤ A.card := by
  obtain ⟨l, hl, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h2 : act l = B := by by_contra h3; simp [h3] at h1
  exact ⟨h2 ▸ act_subset_ords hl, h2 ▸ act_card_ords hl⟩

lemma sum_wB [Fintype V] (K : V → V → ℝ) (A : Finset (V × V)) (Y : Finset V) :
    ∑ B, wB K A Y B = wA K A Y := by
  unfold wB wA
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by simp

lemma sum_wB_mem [Fintype V] (K : V → V → ℝ) (A : Finset (V × V)) (Y : Finset V) (b : V) :
    ∑ B, (if b ∈ B then wB K A Y B else 0) = wC K A Y b := by
  unfold wB wC
  have h : ∀ B : Finset V, (if b ∈ B then ∑ l ∈ ords (Y.disjSum A), (if act l = B then wt K none l else 0)
      else 0) = ∑ l ∈ ords (Y.disjSum A), if b ∈ B then (if act l = B then wt K none l else 0) else 0 := by
    intro B
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (act l)]
  · simp
  · intro B _ hB
    simp [Ne.symm hB]
  · simp

lemma sum_wC [Fintype V] {K : V → V → ℝ} (hK : ∀ a b, 0 < K a b) (A : Finset (V × V)) (Y : Finset V) :
    ∑ b, wC K A Y b ≤ A.card * wA K A Y := by
  unfold wC wA
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg hK _ _)
  exact_mod_cast act_card_ords hl

lemma disjSum_swap {A : Finset (V × V)} {Y : Finset V} {a b : V} (hb : b ∈ Y) (ha : a ∉ Y) :
    (Y.disjSum A).image (Equiv.swap (Sum.inl b) (Sum.inl a)) = (insert a (Y.erase b)).disjSum A := by
  rw [swap_image (by simpa using hb) (by simpa using ha)]
  ext (x | x) <;> simp

lemma swap_inl (a b : V) (l : List (Lett V)) :
    l.map (Equiv.swap (Sum.inl b) (Sum.inl a)) = l.map (Sum.map (Equiv.swap b a) id) := by
  refine List.map_congr_left fun x _ => ?_
  rcases x with x | x
  · by_cases h1 : x = b
    · subst h1; simp
    · by_cases h2 : x = a
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h1) (by simpa using h2)]
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; simp

/-- The weight does not depend on the positions of the inactive marks. -/
lemma wB_move (K : V → V → ℝ) {A : Finset (V × V)} {Y B : Finset V} {a b : V} (hb : b ∈ Y)
    (hbB : b ∉ B) (ha : a ∉ Y) (haB : a ∉ B) :
    wB K A (insert a (Y.erase b)) B = wB K A Y B := by
  unfold wB
  rw [← disjSum_swap hb ha, ords_image]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [swap_inl, act_map]
  by_cases h : act l = B
  · have h1 : ∀ y ∈ act l, Equiv.swap b a y = y := fun y hy =>
      Equiv.swap_apply_of_ne_of_ne (fun h2 => hbB (h ▸ h2 ▸ hy)) (fun h2 => haB (h ▸ h2 ▸ hy))
    have h2 : (act l).image (Equiv.swap b a) = act l := by
      conv_rhs => rw [← Finset.image_id (s := act l)]
      exact Finset.image_congr fun y hy => h1 y hy
    rw [h2, wt_map K _ l none h1]
  · rw [if_neg h, if_neg]
    intro h1
    apply h
    have : ((act l).image (Equiv.swap b a)).image (Equiv.swap b a) = act l := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := act l)]
      exact Finset.image_congr fun y _ => by simp
    rw [← this, h1]
    conv_rhs => rw [← Finset.image_id (s := B)]
    exact Finset.image_congr fun y hy =>
      Equiv.swap_apply_of_ne_of_ne (fun h2 => hbB (h2 ▸ hy)) (fun h2 => haB (h2 ▸ hy))

section Moves

variable [Fintype V] {G : SimpleGraph V} {C : ℝ} {K : V → V → ℝ}

/-- Moving an active mark along a bond. -/
lemma Ker.wC_move (k : Ker G C K) {A : Finset (V × V)} {Y : Finset V} {a b : V} (hab : G.Adj a b)
    (hb : b ∈ Y) (ha : a ∉ Y) : wC K A Y b ≤ C * wC K A (insert a (Y.erase b)) a := by
  unfold wC
  rw [← disjSum_swap hb ha, ords_image, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  by_cases h : b ∈ act l
  · rw [if_pos h, if_pos]
    · obtain ⟨h1, h2⟩ := mem_ords.mp hl
      have h3 : Sum.inl a ∉ l := by rw [← List.mem_toFinset, h2]; simpa using ha
      obtain ⟨l₁, p, l₂, rfl⟩ := act_decomp l b h
      rw [map_swap_middle h1 h3]
      exact wt_append_le k.pos (fun u => k.wt_mark hab _ u) l₁ none
    · rw [swap_inl, act_map]
      exact Finset.mem_image.mpr ⟨b, h, by simp⟩
  · rw [if_neg h]
    split_ifs
    · exact mul_nonneg k.C_pos.le (wt_nonneg k.pos _ _)
    · simp

lemma Ker.replace_le (k : Ker G C K) {s : Finset (Lett V)} {c c' : Lett V} (hc : c ∈ s) (hc' : c' ∉ s)
    {D : ℝ} (h : ∀ l u, wt K u (c :: l) ≤ D * wt K u (c' :: l)) :
    ∑ l ∈ ords s, wt K none l ≤ D * ∑ l ∈ ords (insert c' (s.erase c)), wt K none l := by
  rw [← swap_image hc hc', ords_image, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  obtain ⟨h1, h2⟩ := mem_ords.mp hl
  have h3 : c' ∉ l := by rwa [← List.mem_toFinset, h2]
  have h4 : c ∈ l := by rwa [← List.mem_toFinset, h2]
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h4
  rw [map_swap_middle h1 h3]
  exact wt_append_le k.pos (fun u => h _ u) l₁ none

lemma disjSum_replace (A : Finset (V × V)) (Y : Finset V) (p q : V × V) :
    insert (Sum.inr q) ((Y.disjSum A).erase (Sum.inr p)) = Y.disjSum (insert q (A.erase p)) := by
  ext (x | x) <;> simp

/-- Moving a designated vacancy along a bond. -/
lemma Ker.wA_vac (k : Ker G C K) {A : Finset (V × V)} (Y : Finset V) {z a b : V} (hab : G.Adj a b)
    (hb : (z, b) ∈ A) (ha : (z, a) ∉ A) :
    wA K A Y ≤ C ^ 2 * wA K (insert (z, a) (A.erase (z, b))) Y := by
  unfold wA
  rw [← disjSum_replace]
  exact k.replace_le (by simpa using hb) (by simpa using ha) fun l u => k.wt_vac hab l u

/-- Moving a designated doublon along a bond. -/
lemma Ker.wA_dbl (k : Ker G C K) {A : Finset (V × V)} (Y : Finset V) {x a b : V} (hab : G.Adj a b)
    (ha : (a, x) ∈ A) (hb : (b, x) ∉ A) :
    wA K A Y ≤ C ^ 2 * wA K (insert (b, x) (A.erase (a, x))) Y := by
  unfold wA
  rw [← disjSum_replace]
  exact k.replace_le (by simpa using ha) (by simpa using hb) fun l u => k.wt_dbl hab l u

/-- Creation of a designated pair. -/
lemma Ker.wA_insert (k : Ker G C K) [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    (A : Finset (V × V)) (Y : Finset V) :
    ∑ a, ∑ b, (if G.Adj a b ∧ (a, b) ∉ A then wA K (insert (a, b) A) Y else 0) ≤
      Δ * C ^ 3 * (Y.card + A.card + 1) * wA K A Y := by
  have h1 : ∀ a b, (if G.Adj a b ∧ (a, b) ∉ A then wA K (insert (a, b) A) Y else 0) ≤
      ∑ l ∈ ords (Y.disjSum A), ∑ i ∈ Finset.range (l.length + 1),
        if G.Adj a b then wt K none (l.insertIdx i (Sum.inr (a, b))) else 0 := by
    intro a b
    by_cases hab : G.Adj a b
    · by_cases hA : (a, b) ∈ A
      · simp only [hab, hA, not_true_eq_false, and_false, if_false, if_true]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => wt_nonneg k.pos _ _
      · simp only [hab, hA, not_false_eq_true, and_self, if_true]
        have := ords_insert_le (s := Y.disjSum A) (c := Sum.inr (a, b)) (by simpa using hA)
          (f := fun l => wt K none l) fun l => wt_nonneg k.pos _ _
        unfold wA
        convert this using 3
        ext (x | x) <;> simp
    · simp [hab]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b).trans ?_
  have h2 : ∑ a, ∑ b, ∑ l ∈ ords (Y.disjSum A), ∑ i ∈ Finset.range (l.length + 1),
        (if G.Adj a b then wt K none (l.insertIdx i (Sum.inr (a, b))) else 0) =
      ∑ l ∈ ords (Y.disjSum A), ∑ i ∈ Finset.range (l.length + 1), ∑ a, ∑ b,
        (if G.Adj a b then wt K none (l.insertIdx i (Sum.inr (a, b))) else 0) := by
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := ords (Y.disjSum A))]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (l.length + 1))]
  rw [h2]
  unfold wA
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  calc _ ≤ ∑ i ∈ Finset.range (l.length + 1), Δ * C ^ 3 * wt K none l :=
        Finset.sum_le_sum fun i hi => k.sum_insert hG l i none (by
          have := Finset.mem_range.mp hi; omega)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, length_ords hl, Finset.card_disjSum]
        push_cast; ring

/-! ### Merging consecutive letters -/

/-- Replace the letter `c'` by the two letters `c, q`. -/
def expand (c' c q : Lett V) (l : List (Lett V)) : List (Lett V) :=
  l.flatMap fun e => if e = c' then [c, q] else [e]

omit [Fintype V] in
lemma expand_middle {c' c q : Lett V} {l₁ l₂ : List (Lett V)} (h : (l₁ ++ c' :: l₂).Nodup) :
    expand c' c q (l₁ ++ c' :: l₂) = l₁ ++ c :: q :: l₂ := by
  have h3 := List.nodup_middle.mp h
  rw [List.nodup_cons] at h3
  have h5 : c' ∉ l₁ ∧ c' ∉ l₂ := by simpa using h3.1
  have key : ∀ l : List (Lett V), c' ∉ l →
      (l.flatMap fun e => if e = c' then [c, q] else [e]) = l := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      have h1 : c' ≠ x ∧ c' ∉ l := by simpa using h
      rw [List.flatMap_cons, ih h1.2, if_neg (Ne.symm h1.1)]; rfl
  unfold expand
  rw [List.flatMap_append, List.flatMap_cons, key l₁ h5.1, key l₂ h5.2]
  simp

lemma Ker.merge_le (k : Ker G C K) {s' : Finset (Lett V)} {c c' q : Lett V} (hc' : c' ∈ s')
    (hc : c ∉ s') (hq : q ∉ s') (hcq : c ≠ q) {r : ℝ}
    (h : ∀ l u, wt K u (c' :: l) * r = wt K u (c :: q :: l)) :
    (∑ l ∈ ords s', wt K none l) * r ≤
      ∑ l ∈ ords (insert c (insert q (s'.erase c'))),
        open Classical in if [c, q] <:+: l then wt K none l else 0 := by
  classical
  rw [Finset.sum_mul]
  have key : ∀ l ∈ ords s', ∃ l₁ l₂, l = l₁ ++ c' :: l₂ ∧ expand c' c q l = l₁ ++ c :: q :: l₂ ∧
      c ∉ l₁ ∧ c ∉ l₂ ∧ q ∉ l₁ ∧ q ∉ l₂ ∧ c' ∉ l₁ ∧ c' ∉ l₂ ∧ (l₁ ++ l₂).Nodup := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_ords.mp hl
    have h4 : c' ∈ l := by rwa [← List.mem_toFinset, h2]
    have h5 : c ∉ l := by rwa [← List.mem_toFinset, h2]
    have h6 : q ∉ l := by rwa [← List.mem_toFinset, h2]
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h4
    have h3 := List.nodup_middle.mp h1
    rw [List.nodup_cons] at h3
    simp only [List.mem_append, List.mem_cons, not_or] at h5 h6 h3
    exact ⟨l₁, l₂, rfl, expand_middle h1, h5.1, h5.2.2, h6.1, h6.2.2, h3.1.1, h3.1.2, h3.2⟩
  refine sum_le_sum_inj (expand c' c q) ?_ ?_ ?_ ?_
  · intro l hl _
    obtain ⟨h1, h2⟩ := mem_ords.mp hl
    obtain ⟨l₁, l₂, rfl, e, a1, a2, a3, a4, a5, a6, a7⟩ := key l hl
    rw [e]
    refine mem_ords.mpr ⟨?_, ?_⟩
    · rw [List.nodup_middle, List.nodup_cons, List.nodup_middle, List.nodup_cons]
      simp [a1, a2, a3, a4, a7, hcq]
    · rw [← h2]
      ext x
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
        List.mem_toFinset, Finset.mem_erase]
      constructor
      · rintro (hx | hx | hx | hx)
        · exact Or.inr (Or.inr ⟨fun e => a5 (e ▸ hx), Or.inl hx⟩)
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr ⟨fun e => a6 (e ▸ hx), Or.inr (Or.inr hx)⟩)
      · tauto
  · intro l hl _ m hm _ e
    obtain ⟨l₁, l₂, rfl, e1, a1, a2, a3, a4, a5, a6, a7⟩ := key l hl
    obtain ⟨m₁, m₂, rfl, e2, b1, b2, b3, b4, b5, b6, b7⟩ := key m hm
    rw [e1, e2] at e
    have h1 : c ∉ q :: l₂ := by simp [hcq, a2]
    have h2 : c ∉ q :: m₂ := by simp [hcq, b2]
    obtain ⟨f1, -, f2⟩ := (List.append_cons_inj_of_notMem a1 h1).mp e
    rw [f1, (List.cons_injective.eq_iff.mp f2)]
  · intro l hl _
    obtain ⟨l₁, l₂, rfl, e1, -⟩ := key l hl
    rw [e1, if_pos ⟨l₁, l₂, by simp⟩]
    have := wt_append_eq K (D := r) (t := c :: q :: l₂) (t' := c' :: l₂)
      (fun u => by rw [← h, mul_comm]) l₁ none
    rw [this, mul_comm]
  · intro l _
    split_ifs
    · exact wt_nonneg k.pos _ _
    · exact le_rfl

omit [Fintype V] in
lemma infix_unique {l : List (Lett V)} (hl : l.Nodup) {c d q : Lett V} (h1 : [c, q] <:+: l)
    (h2 : [d, q] <:+: l) : c = d := by
  obtain ⟨l₁, l₂, e1⟩ := h1
  obtain ⟨m₁, m₂, e2⟩ := h2
  have e1' : l = (l₁ ++ [c]) ++ q :: l₂ := by rw [← e1]; simp
  have e2' : l = (m₁ ++ [d]) ++ q :: m₂ := by rw [← e2]; simp
  have h3 := hl
  rw [e1', List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at h3
  obtain ⟨f1, -, -⟩ := (List.append_cons_inj_of_notMem h3.1.1 h3.1.2).mp (e1'.symm.trans e2')
  simpa using (List.append_inj' f1 rfl).2

omit [Fintype V] in
lemma infix_count {A : Finset (V × V)} {l : List (Lett V)} (hl : l.Nodup) {w : ℝ} (hw : 0 ≤ w)
    (T : Finset (Lett V × (V × V))) (hT : ∀ t ∈ T, t.2 ∈ A) :
    ∑ t ∈ T, (open Classical in if [t.1, Sum.inr t.2] <:+: l then w else 0) ≤ A.card * w := by
  classical
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine sum_le_sum_inj Prod.snd (fun t ht _ => hT t ht) ?_ ?_ fun _ _ => hw
  · rintro ⟨c, p⟩ _ h1 ⟨d, q⟩ _ h2 e
    simp only at e
    subst e
    have h3 : [c, Sum.inr p] <:+: l := by by_contra h; simp [h] at h1
    have h4 : [d, Sum.inr p] <:+: l := by by_contra h; simp [h] at h2
    rw [infix_unique hl h3 h4]
  · intro t _ _
    split_ifs
    · exact le_rfl
    · exact hw

/-- Common form of the two annihilation estimates. -/
lemma Ker.merge_sum (k : Ker G C K) (A : Finset (V × V)) (Y : Finset V)
    (T : Finset (Lett V × (V × V))) (hT : ∀ t ∈ T, t.2 ∈ A) (F : Lett V × (V × V) → ℝ)
    (hF : ∀ t ∈ T, F t ≤ ∑ l ∈ ords (Y.disjSum A),
      open Classical in if [t.1, Sum.inr t.2] <:+: l then wt K none l else 0) :
    ∑ t ∈ T, F t ≤ A.card * wA K A Y := by
  classical
  refine (Finset.sum_le_sum hF).trans ?_
  rw [Finset.sum_comm]
  unfold wA
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l hl => infix_count (mem_ords.mp hl).1 (wt_nonneg k.pos _ _) T hT

/-- Joining of two designated pairs, summed over the sources. -/
lemma Ker.wA_join (k : Ker G C K) {A : Finset (V × V)} (Y : Finset V)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 ∨ p.2 = q.2 → p = q) :
    ∑ p ∈ A, ∑ q ∈ A, (if p ≠ q then wA K (insert (p.1, q.2) ((A.erase p).erase q)) Y *
        (K p.1 q.2 * K p.2 q.1 / (K p.1 p.2 * K q.1 q.2)) else 0) ≤ A.card * wA K A Y := by
  classical
  have h1 := k.merge_sum A Y (((A ×ˢ A).filter fun t => t.1 ≠ t.2).image
    fun t => (Sum.inr t.1, t.2)) ?_ (fun t => match t.1 with
      | Sum.inl _ => 0
      | Sum.inr p => wA K (insert (p.1, t.2.2) ((A.erase p).erase t.2)) Y *
        (K p.1 t.2.2 * K p.2 t.2.1 / (K p.1 p.2 * K t.2.1 t.2.2))) ?_
  · rw [Finset.sum_image] at h1
    · rw [Finset.sum_filter, Finset.sum_product] at h1
      exact h1
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
      simpa using e
  · intro t ht
    obtain ⟨⟨p, q⟩, h2, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
  · intro t ht
    obtain ⟨⟨p, q⟩, h2, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h2
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp h3
    simp only at hp hq h4 ⊢
    have n1 : p.1 ≠ q.1 := fun e => h4 (hA p hp q hq (Or.inl e))
    have n2 : p.2 ≠ q.2 := fun e => h4 (hA p hp q hq (Or.inr e))
    have n3 : (p.1, q.2) ∉ A := fun h => by
      have := hA _ h p hp (Or.inl rfl)
      exact n2 (by rw [← this])
    have h5 := k.merge_le (s' := Y.disjSum (insert (p.1, q.2) ((A.erase p).erase q)))
      (c := Sum.inr p) (c' := Sum.inr (p.1, q.2)) (q := Sum.inr q) (by simp) ?_ ?_ (by simpa using h4)
      (fun l u => k.wt_merge_pair p.1 p.2 q.1 q.2 l u)
    · unfold wA
      refine h5.trans (le_of_eq (Finset.sum_congr (congrArg ords ?_) fun _ _ => rfl))
      ext (x | x)
      · simp
      · simp only [Finset.mem_insert, Finset.mem_erase, Finset.inr_mem_disjSum, Sum.inr.injEq, ne_eq]
        constructor
        · rintro (rfl | rfl | ⟨h6, h7 | h7⟩)
          · exact hp
          · exact hq
          · exact absurd h7 h6
          · exact h7.2.2
        · intro hx
          by_cases h6 : x = p
          · exact Or.inl h6
          · by_cases h7 : x = q
            · exact Or.inr (Or.inl h7)
            · exact Or.inr (Or.inr ⟨fun e => n3 (e ▸ hx), Or.inr ⟨h7, h6, hx⟩⟩)
    · simp only [Finset.inr_mem_disjSum, Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun e => n2 (congrArg Prod.snd e :), by simp⟩
    · simp only [Finset.inr_mem_disjSum, Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun e => n1 (congrArg Prod.fst e).symm, by simp⟩

/-- Replacement of a mark, summed over the sources. -/
lemma Ker.wA_repl (k : Ker G C K) (A : Finset (V × V)) (Y : Finset V) :
    ∑ a ∈ Y, ∑ p ∈ A, (if p.2 ∉ Y then wA K (A.erase p) (insert p.2 (Y.erase a)) *
        (K a p.1 / K p.1 p.2) else 0) ≤ A.card * wA K A Y := by
  classical
  have h1 := k.merge_sum A Y (((Y ×ˢ A).filter fun t => t.2.2 ∉ Y).image
    fun t => (Sum.inl t.1, t.2)) ?_ (fun t => match t.1 with
      | Sum.inr _ => 0
      | Sum.inl a => wA K (A.erase t.2) (insert t.2.2 (Y.erase a)) *
        (K a t.2.1 / K t.2.1 t.2.2)) ?_
  · rw [Finset.sum_image] at h1
    · rw [Finset.sum_filter, Finset.sum_product] at h1
      exact h1
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
      simpa using e
  · intro t ht
    obtain ⟨⟨a, p⟩, h2, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
  · intro t ht
    obtain ⟨⟨a, p⟩, h2, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h2
    obtain ⟨ha, hp⟩ := Finset.mem_product.mp h3
    simp only at ha hp h4 ⊢
    have h5 := k.merge_le (s' := (insert p.2 (Y.erase a)).disjSum (A.erase p))
      (c := Sum.inl a) (c' := Sum.inl p.2) (q := Sum.inr p) (by simp) ?_ (by simp) (by simp)
      (fun l u => k.wt_merge_mark a p.1 p.2 l u)
    · unfold wA
      refine h5.trans (le_of_eq (Finset.sum_congr (congrArg ords ?_) fun _ _ => rfl))
      ext (x | x)
      · simp only [Finset.mem_insert, Finset.mem_erase, Finset.inl_mem_disjSum, Sum.inl.injEq, ne_eq,
          reduceCtorEq, false_or]
        constructor
        · rintro (rfl | ⟨h6, h7 | h7⟩)
          · exact ha
          · exact absurd h7 h6
          · exact h7.2
        · intro hx
          by_cases h6 : x = a
          · exact Or.inl h6
          · exact Or.inr ⟨fun e => h4 (e ▸ hx), Or.inr ⟨h6, hx⟩⟩
      · by_cases h6 : x = p
        · subst h6; simpa using hp
        · simp [h6]
    · simp only [Finset.inl_mem_disjSum, Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun e => h4 (e ▸ ha), by simp⟩

end Moves

end HubbardCoexistence.Phys.Wind
