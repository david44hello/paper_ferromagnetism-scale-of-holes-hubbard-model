-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Winding.Weights
import Mathlib

/-!
# The background estimate

With the active marks and all designated pairs held fixed, the on-site term, the hops of the
unmarked background and the moves of the inactive marks form a tagged Hamiltonian on the other sites.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

namespace Wind

/-! ### One-electron moves on occupation sets -/

section Hop

variable {ι : Type*} [DecidableEq ι]

lemma mem_hopTo {a b q : ι} {S : Finset ι} : q ∈ hopTo a b S ↔ q = a ∨ (q ≠ b ∧ q ∈ S) := by
  simp [hopTo]

lemma hopTo_back {a b : ι} {S : Finset ι} (ha : a ∈ S) (hb : b ∉ S) :
    hopTo a b (hopTo b a S) = S := by
  ext q
  rw [mem_hopTo, mem_hopTo]
  constructor
  · rintro (rfl | ⟨h1, h2 | h2⟩)
    · exact ha
    · exact absurd h2 h1
    · exact h2.2
  · intro hq
    by_cases h : q = a
    · exact Or.inl h
    · exact Or.inr ⟨fun e => hb (e ▸ hq), Or.inr ⟨h, hq⟩⟩

lemma hopTo_eq_iff {a b : ι} {S S' : Finset ι} (hab : a ≠ b) :
    (b ∈ S ∧ a ∉ S ∧ S' = hopTo a b S) ↔ (a ∈ S' ∧ b ∉ S' ∧ S = hopTo b a S') := by
  constructor
  · rintro ⟨h1, h2, rfl⟩
    exact ⟨by simp [mem_hopTo], by simp [mem_hopTo, hab.symm], (hopTo_back h1 h2).symm⟩
  · rintro ⟨h1, h2, rfl⟩
    exact ⟨by simp [mem_hopTo], by simp [mem_hopTo, hab], (hopTo_back h1 h2).symm⟩

end Hop

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma two_spins (P : Fin 2 → Prop) (σ : Fin 2) : (P 0 ∧ P 1) ↔ (P σ ∧ P (1 - σ)) := by
  fin_cases σ
  · simp
  · simp [and_comm]

omit [Fintype V] in
lemma emp_iff {S : Conf V} {x : V} (σ : Fin 2) : Emp S x ↔ (x, σ) ∉ S ∧ (x, 1 - σ) ∉ S :=
  two_spins (fun σ => (x, σ) ∉ S) σ

omit [Fintype V] in
lemma dbl_iff {S : Conf V} {x : V} (σ : Fin 2) : Dbl S x ↔ (x, σ) ∈ S ∧ (x, 1 - σ) ∈ S :=
  two_spins (fun σ => (x, σ) ∈ S) σ

omit [Fintype V] in
lemma sgl_iff {S : Conf V} {x : V} {σ : Fin 2} (h : (x, σ) ∈ S) : Sgl S x ↔ (x, 1 - σ) ∉ S := by
  unfold Sgl IsDefect
  fin_cases σ
  · simp at h ⊢; simp [h]
  · simp at h ⊢; simp [h]

omit [Fintype V] in
lemma sgl_iff' {S : Conf V} {x : V} {σ : Fin 2} (h : (x, σ) ∉ S) : Sgl S x ↔ (x, 1 - σ) ∈ S := by
  unfold Sgl IsDefect
  fin_cases σ
  · simp at h ⊢; simp [h]
  · simp at h ⊢; simp [h]

end Wind

section Compat

open Wind

variable {V : Type*} [DecidableEq V] {h : ℕ} {A : Finset (V × V)} {Y : Finset V} {S : Conf V}

lemma Compat.card (c : Compat h A Y S) : Y.card = h := c.1.1
lemma Compat.mark (c : Compat h A Y S) {x : V} (hx : x ∈ Y) (σ : Fin 2) : (x, σ) ∉ S := c.1.2 x hx σ
lemma Compat.fst (c : Compat h A Y S) {p : V × V} (hp : p ∈ A) (σ : Fin 2) : (p.1, σ) ∈ S :=
  ((dbl_iff σ).mp (c.2.1 p hp).1).1
lemma Compat.snd (c : Compat h A Y S) {p : V × V} (hp : p ∈ A) (σ : Fin 2) : (p.2, σ) ∉ S :=
  ((emp_iff σ).mp (c.2.1 p hp).2.1).1
lemma Compat.snd_mark (c : Compat h A Y S) {p : V × V} (hp : p ∈ A) : p.2 ∉ Y := (c.2.1 p hp).2.2
lemma Compat.match (c : Compat h A Y S) : ∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 ∨ p.2 = q.2 → p = q := c.2.2

lemma mem_pairSites {x : V} : x ∈ pairSites A ↔ (∃ p ∈ A, p.1 = x) ∨ ∃ p ∈ A, p.2 = x := by
  simp [pairSites]

/-- A site that is occupied by exactly one electron is in no pair and carries no mark. -/
lemma Compat.sgl_free (c : Compat h A Y S) {x : V} (hx : Sgl S x) : x ∉ pairSites A ∧ x ∉ Y := by
  constructor
  · rw [mem_pairSites]
    rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (sgl_iff (c.fst hp 0)).mp hx (c.fst hp _)
    · exact c.snd hp _ ((sgl_iff' (c.snd hp 0)).mp hx)
  · intro hy
    exact c.mark hy _ ((sgl_iff' (c.mark hy 0)).mp hx)

lemma Compat.mark_free (c : Compat h A Y S) {x : V} (hx : x ∈ Y) : x ∉ pairSites A := by
  rw [mem_pairSites]
  rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact c.mark hx 0 (c.fst hp 0)
  · exact c.snd_mark hp hx

lemma Compat.card_sites (c : Compat h A Y S) {B : Finset V} (hB : B ⊆ Y) :
    (B ∪ pairSites A).card = B.card + 2 * A.card := by
  have h1 : (A.image Prod.fst).card = A.card :=
    Finset.card_image_of_injOn fun p hp q hq e => c.match p hp q hq (Or.inl e)
  have h2 : (A.image Prod.snd).card = A.card :=
    Finset.card_image_of_injOn fun p hp q hq e => c.match p hp q hq (Or.inr e)
  have h3 : Disjoint (A.image Prod.fst) (A.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, e⟩ := Finset.mem_image.mp hx'
    exact c.snd hq 0 (e ▸ c.fst hp 0)
  have h4 : Disjoint B (pairSites A) := by
    rw [Finset.disjoint_left]
    exact fun x hx => c.mark_free (hB hx)
  rw [Finset.card_union_of_disjoint h4, pairSites, Finset.card_union_of_disjoint h3, h1, h2]
  ring

end Compat

namespace Wind

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The form at fixed active marks and pairs -/

/-- Electron configuration before a hop from `(b, σ)` to `(a, σ)` that ends in `S'`. -/
def pre (S' : Conf V) (a b : V) (σ : Fin 2) : Conf V := hopTo (b, σ) (a, σ) S'

/-- The hop from `(b, σ)` to `(a, σ)` can end in `S'`. -/
def HopOK (G : SimpleGraph V) (S' : Conf V) (a b : V) (σ : Fin 2) : Prop :=
  G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S'

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S' : Conf V) (a b : V) (σ : Fin 2) :
    Decidable (HopOK G S' a b σ) := by unfold HopOK; infer_instance

/-- Amplitude of that hop. -/
def amp (s : SignRule (V × Fin 2)) (S' : Conf V) (a b : V) (σ : Fin 2) : ℝ :=
  hopAmp s (a, σ) (b, σ) (pre S' a b σ)

/-- Background hops and moves of the marks outside `B`. -/
def bgTerm (g : Finset V → Conf V → ℝ) (A : Finset (V × V)) (B Y : Finset V) (S' : Conf V)
    (a b : V) (σ : Fin 2) : ℝ :=
  (if a ∉ pairSites A ∧ b ∉ pairSites A ∧ b ∉ Y then g Y (pre S' a b σ) else 0) +
    if b ∈ Y ∧ b ∉ B ∧ Sgl S' a then g (insert a (Y.erase b)) (pre S' a b σ) else 0

/-- The configuration without the fixed marks. -/
def strip (g : Finset V → Conf V → ℝ) (B : Finset V) (c : TagConf V) : ℝ :=
  if Disjoint B c.1 then g (B ∪ c.1) c.2 else 0

lemma sum_strip {F : Finset V → ℝ} {B : Finset V} (hF : ∀ Y, F Y ≠ 0 → B ⊆ Y) :
    ∑ Z, (if Disjoint B Z then F (B ∪ Z) else 0) = ∑ Y, F Y := by
  rw [← Finset.sum_filter, ← Finset.sum_filter_ne_zero (s := Finset.univ) (f := F),
    ← Finset.sum_filter_ne_zero]
  refine Finset.sum_nbij' (fun Z => B ∪ Z) (fun Y => Y \ B) ?_ ?_ ?_ ?_ ?_
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
    exact hZ.2
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
    rw [Finset.union_sdiff_of_subset (hF Y hY)]
    exact ⟨Finset.disjoint_sdiff, hY⟩
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ
    exact Finset.union_sdiff_cancel_left hZ.1
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
    exact Finset.union_sdiff_of_subset (hF Y hY)
  · intro Z _; rfl

section Form

variable (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) {h : ℕ}
  {A : Finset (V × V)} {B : Finset V} {g : Finset V → Conf V → ℝ}
  (hg : ∀ Y S, g Y S ≠ 0 → Compat h A Y S ∧ B ⊆ Y)
include hg

omit [Fintype V] in
lemma strip_supp {c : TagConf V} (hc : strip g B c ≠ 0) :
    TagValid (h - B.card) c ∧ ∀ x ∈ B ∪ pairSites A, x ∉ c.1 ∧
      ∀ σ : Fin 2, ((x, σ) ∈ c.2 ↔ x ∈ A.image Prod.fst) := by
  unfold strip at hc
  have hd : Disjoint B c.1 := by by_contra h1; simp [h1] at hc
  rw [if_pos hd] at hc
  obtain ⟨hco, -⟩ := hg _ _ hc
  refine ⟨⟨?_, fun x hx σ => hco.mark (Finset.mem_union_right _ hx) σ⟩, ?_⟩
  · have := hco.card
    rw [Finset.card_union_of_disjoint hd] at this
    omega
  · have hD : ∀ x, (x, (0 : Fin 2)) ∉ c.2 → x ∉ A.image Prod.fst := by
      intro x hx h1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
      exact hx (hco.fst hp 0)
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hm := hco.mark (Finset.mem_union_left c.1 hx)
      exact ⟨Finset.disjoint_left.mp hd hx, fun σ => iff_of_false (hm σ) (hD x (hm 0))⟩
    · rcases mem_pairSites.mp hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact ⟨fun h1 => hco.mark (Finset.mem_union_right _ h1) 0 (hco.fst hp 0),
          fun σ => iff_of_true (hco.fst hp σ) (Finset.mem_image_of_mem _ hp)⟩
      · exact ⟨fun h1 => hco.snd_mark hp (Finset.mem_union_right _ h1),
          fun σ => iff_of_false (hco.snd hp σ) (hD _ (hco.snd hp 0))⟩

/-- Sum over the sources of one hop. -/
lemma strip_hop {Z : Finset V} {S' : Conf V} (hd : Disjoint B Z) (hne : g (B ∪ Z) S' ≠ 0)
    (a b : V) (σ : Fin 2) :
    ∑ c : TagConf V, (if (offGraph G (B ∪ pairSites A)).Adj a b ∧ (b, σ) ∈ c.2 ∧ (a, σ) ∉ c.2 ∧
        S' = hopTo (a, σ) (b, σ) c.2 ∧ TagMove a b σ Z c.1 c.2
      then hopAmp s (a, σ) (b, σ) c.2 else 0) * strip g B c =
    if HopOK G S' a b σ then amp s S' a b σ * bgTerm g A B (B ∪ Z) S' a b σ else 0 := by
  obtain ⟨hco, -⟩ := hg _ _ hne
  by_cases hab : G.Adj a b
  swap
  · rw [if_neg fun h1 => hab h1.1]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg fun h1 => hab h1.1.1, zero_mul]
  have hne' : (a, σ) ≠ (b, σ) := fun e => hab.ne (congrArg Prod.fst e)
  by_cases hS : (a, σ) ∈ S' ∧ (b, σ) ∉ S'
  swap
  · rw [if_neg fun h1 => hS h1.2]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨-, h1, h2, h3, -⟩
    obtain ⟨h4, h5, -⟩ := (hopTo_eq_iff hne').mp ⟨h1, h2, h3⟩
    exact hS ⟨h4, h5⟩
  rw [if_pos ⟨hab, hS⟩, Fintype.sum_prod_type]
  have haY : a ∉ B ∪ Z := fun h1 => hco.mark h1 σ hS.1
  have haB : a ∉ B := fun h1 => haY (Finset.mem_union_left _ h1)
  have haZ : a ∉ Z := fun h1 => haY (Finset.mem_union_right _ h1)
  set S := pre S' a b σ with hSdef
  have hbS : (b, σ) ∈ S := by simp [hSdef, pre, mem_hopTo]
  -- only the configuration before the hop contributes
  have h1 : ∀ Z₁ : Finset V, ∑ S₁ : Conf V, (if (offGraph G (B ∪ pairSites A)).Adj a b ∧ (b, σ) ∈ S₁ ∧
        (a, σ) ∉ S₁ ∧ S' = hopTo (a, σ) (b, σ) S₁ ∧ TagMove a b σ Z Z₁ S₁
      then hopAmp s (a, σ) (b, σ) S₁ else 0) * strip g B (Z₁, S₁) =
      (if (a ∉ B ∪ pairSites A ∧ b ∉ B ∪ pairSites A) ∧ TagMove a b σ Z Z₁ S
        then amp s S' a b σ * strip g B (Z₁, S) else 0) := by
    intro Z₁
    rw [Finset.sum_eq_single S]
    · have h2 := (hopTo_eq_iff hne').mpr ⟨hS.1, hS.2, hSdef⟩
      by_cases h3 : (a ∉ B ∪ pairSites A ∧ b ∉ B ∪ pairSites A) ∧ TagMove a b σ Z Z₁ S
      · rw [if_pos h3, if_pos ⟨⟨hab, h3.1⟩, h2.1, h2.2.1, h2.2.2, h3.2⟩]; rfl
      · rw [if_neg h3, if_neg fun h4 => h3 ⟨h4.1.2, h4.2.2.2.2⟩, zero_mul]
    · intro S₁ _ h2
      rw [if_neg, zero_mul]
      rintro ⟨-, h3, h4, h5, -⟩
      exact h2 ((hopTo_eq_iff hne').mp ⟨h3, h4, h5⟩).2.2
    · simp
  simp only [h1]
  -- the two possible mark sets before the hop
  have h2 : ∀ Z₁ : Finset V, (if (a ∉ B ∪ pairSites A ∧ b ∉ B ∪ pairSites A) ∧ TagMove a b σ Z Z₁ S
        then amp s S' a b σ * strip g B (Z₁, S) else 0) =
      (if Z₁ = Z then amp s S' a b σ *
        (if a ∉ pairSites A ∧ b ∉ pairSites A ∧ b ∉ B ∪ Z then g (B ∪ Z) S else 0) else 0) +
      (if Z₁ = insert a (Z.erase b) then amp s S' a b σ *
        (if b ∈ B ∪ Z ∧ b ∉ B ∧ Sgl S' a then g (insert a ((B ∪ Z).erase b)) S else 0) else 0) := by
    intro Z₁
    have hsS : ∀ x τ, (x, τ) ≠ (a, σ) → (x, τ) ∈ S' → (x, τ) ∈ S := fun x τ h3 h4 => by
      rw [hSdef, pre, mem_hopTo]; exact Or.inr ⟨h3, h4⟩
    have hsS' : ∀ x τ, (x, τ) ≠ (b, σ) → (x, τ) ∈ S → (x, τ) ∈ S' := fun x τ h3 h4 => by
      rw [hSdef, pre, mem_hopTo] at h4
      exact (h4.resolve_left h3).2
    have hflip : ∀ x : V, (x, 1 - σ) ≠ (x, σ) := fun x e => by
      have := congrArg Prod.snd e
      revert this; fin_cases σ <;> simp
    by_cases e1 : Z₁ = Z
    · subst e1
      have e2 : Z₁ ≠ insert a (Z₁.erase b) := fun e => haZ (e ▸ Finset.mem_insert_self a _)
      have e3 : strip g B (Z₁, S) = g (B ∪ Z₁) S := by simp [strip, hd]
      rw [if_pos rfl, if_neg e2, add_zero, e3]
      by_cases hz : g (B ∪ Z₁) S = 0
      · simp [hz]
      have hcS := (hg _ _ hz).1
      have hbY : b ∉ B ∪ Z₁ := fun h3 => hcS.mark h3 σ hbS
      rw [mul_ite, mul_zero]
      refine if_congr ?_ rfl rfl
      rw [Finset.mem_union, Finset.mem_union, not_or, not_or]
      have hbB : b ∉ B := fun h3 => hbY (Finset.mem_union_left _ h3)
      constructor
      · rintro ⟨⟨h3, h4⟩, -⟩
        exact ⟨h3.2, h4.2, hbY⟩
      · rintro ⟨h3, h4, -⟩
        exact ⟨⟨⟨haB, h3⟩, ⟨hbB, h4⟩⟩, Or.inl ⟨haZ, rfl⟩⟩
    rw [if_neg e1, zero_add]
    by_cases e2 : Z₁ = insert a (Z.erase b)
    · rw [if_pos e2]
      by_cases hbB : b ∈ B
      · rw [if_neg fun h3 => h3.1.2 (Finset.mem_union_left _ hbB), if_neg fun h3 => h3.2.1 hbB,
          mul_zero]
      have haZ₁ : a ∈ Z₁ := e2 ▸ Finset.mem_insert_self a _
      have hd₁ : Disjoint B Z₁ := by
        rw [e2, Finset.disjoint_insert_right]
        exact ⟨haB, hd.mono_right (Finset.erase_subset _ _)⟩
      have e4 : B ∪ Z₁ = insert a ((B ∪ Z).erase b) := by
        rw [e2, Finset.union_insert, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hbB]
      have e3 : strip g B (Z₁, S) = g (insert a ((B ∪ Z).erase b)) S := by
        rw [← e4]; simp [strip, hd₁]
      rw [e3]
      by_cases hz : g (insert a ((B ∪ Z).erase b)) S = 0
      · simp [hz]
      have hcS := (hg _ _ hz).1
      rw [mul_ite, mul_zero]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨-, h3 | h3⟩
        · exact absurd haZ₁ h3.1
        · refine ⟨Finset.mem_union_right _ (h3.2.2 ▸ Finset.mem_insert_self b _), hbB, ?_⟩
          rw [sgl_iff hS.1]
          exact fun h4 => hcS.mark (Finset.mem_insert_self a _) _ (hsS _ _ (hflip a) h4)
      · rintro ⟨h3, -, h4⟩
        have hbZ : b ∈ Z := (Finset.mem_union.mp h3).resolve_left hbB
        refine ⟨⟨?_, ?_⟩, Or.inr ⟨haZ₁, ?_, ?_⟩⟩
        · rw [Finset.mem_union, not_or]; exact ⟨haB, (hco.sgl_free h4).1⟩
        · rw [Finset.mem_union, not_or]; exact ⟨hbB, hco.mark_free h3⟩
        · exact fun h5 => hco.mark h3 _ (hsS' _ _ (hflip b) h5)
        · rw [e2, Finset.erase_insert (fun h5 => haZ (Finset.mem_of_mem_erase h5)),
            Finset.insert_erase hbZ]
    · rw [if_neg e2]
      by_cases hT : TagMove a b σ Z Z₁ S
      swap
      · rw [if_neg fun h3 => hT h3.2]
      have hz : strip g B (Z₁, S) = 0 := by
        rcases hT with h3 | ⟨h3, -, h4⟩
        · exact absurd h3.2.symm e1
        · by_cases hbZ₁ : b ∈ Z₁
          · by_contra hz
            unfold strip at hz
            have hd₁ : Disjoint B Z₁ := by by_contra h5; simp [h5] at hz
            rw [if_pos hd₁] at hz
            exact (hg _ _ hz).1.mark (Finset.mem_union_right _ hbZ₁) σ hbS
          · exact absurd (by rw [h4, Finset.erase_insert (fun h5 => hbZ₁ (Finset.mem_of_mem_erase h5)),
              Finset.insert_erase h3]) e2
      simp [hz]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [bgTerm, mul_add]

theorem bg_form :
    (eTag G U (h - B.card) + U / 2 * (B.card + 2 * A.card)) * ∑ Y, ∑ S, g Y S ^ 2 ≤
      ∑ Y, ∑ S', (U / 2 * defects S' * g Y S' ^ 2 - ∑ a, ∑ b, ∑ σ : Fin 2,
        if HopOK G S' a b σ then amp s S' a b σ * (g Y S' * bgTerm g A B Y S' a b σ) else 0) := by
  by_cases h0 : ∀ Y S, g Y S = 0
  · simp [h0]
  push_neg at h0
  obtain ⟨Y₀, S₀, h0⟩ := h0
  have hcard := (hg _ _ h0).1.card_sites (hg _ _ h0).2
  have key := prescribed_lower s G U (h - B.card) (B ∪ pairSites A) (A.image Prod.fst)
    (φ := strip g B) (fun c hc => by
      by_contra h1
      exact hc (strip_supp hg h1))
  rw [hcard] at key
  have hn : nsq (strip g B) = ∑ Y, ∑ S, g Y S ^ 2 := by
    unfold nsq
    rw [Fintype.sum_prod_type, ← sum_strip (B := B) (F := fun Y => ∑ S, g Y S ^ 2)]
    · refine Finset.sum_congr rfl fun Z _ => ?_
      unfold strip
      split_ifs <;> simp
    · intro Y hY
      obtain ⟨S, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hY
      exact (hg Y S (by intro h2; simp [h2] at h1)).2
  have hrow : ∀ (Z : Finset V) (S' : Conf V), Disjoint B Z → g (B ∪ Z) S' ≠ 0 →
      ∑ c : TagConf V, tagMat s (offGraph G (B ∪ pairSites A)) U (Z, S') c * strip g B c =
        U / 2 * defects S' * g (B ∪ Z) S' - ∑ a, ∑ b, ∑ σ : Fin 2,
          if HopOK G S' a b σ then amp s S' a b σ * bgTerm g A B (B ∪ Z) S' a b σ else 0 := by
    intro Z S' hd hne
    unfold tagMat
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single (Z, S')]
      · simp [strip, hd]
      · intro c _ hc
        rw [if_neg (Ne.symm hc), zero_mul]
      · simp
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact strip_hop s G hg hd hne a b σ
  have hq : qf (tagMat s (offGraph G (B ∪ pairSites A)) U) (strip g B) =
      ∑ Y, ∑ S', (U / 2 * defects S' * g Y S' ^ 2 - ∑ a, ∑ b, ∑ σ : Fin 2,
        if HopOK G S' a b σ then amp s S' a b σ * (g Y S' * bgTerm g A B Y S' a b σ) else 0) := by
    unfold qf
    rw [Fintype.sum_prod_type, ← sum_strip (B := B) (F := fun Y => ∑ S',
      (U / 2 * defects S' * g Y S' ^ 2 - ∑ a, ∑ b, ∑ σ : Fin 2,
        if HopOK G S' a b σ then amp s S' a b σ * (g Y S' * bgTerm g A B Y S' a b σ) else 0))]
    · refine Finset.sum_congr rfl fun Z _ => ?_
      by_cases hd : Disjoint B Z
      · rw [if_pos hd]
        refine Finset.sum_congr rfl fun S' _ => ?_
        have e1 : ∀ c, tagMat s (offGraph G (B ∪ pairSites A)) U (Z, S') c *
            ⟪strip g B (Z, S'), strip g B c⟫_ℝ = g (B ∪ Z) S' *
              (tagMat s (offGraph G (B ∪ pairSites A)) U (Z, S') c * strip g B c) := by
          intro c
          have : strip g B (Z, S') = g (B ∪ Z) S' := by simp [strip, hd]
          rw [this]; simp; ring
        simp_rw [e1, ← Finset.mul_sum]
        by_cases hne : g (B ∪ Z) S' = 0
        · simp [hne]
        · rw [hrow Z S' hd hne, mul_sub]
          congr 1
          · ring
          · simp_rw [Finset.mul_sum, mul_ite, mul_zero]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun σ _ => ?_
            split_ifs <;> ring
      · rw [if_neg hd]
        simp [strip, hd]
    · intro Y hY
      obtain ⟨S, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hY
      exact (hg Y S (by intro h2; simp [h2] at h1)).2
  rw [hn, hq] at key
  push_cast at key
  exact key

end Form

end Wind

end HubbardCoexistence.Phys
