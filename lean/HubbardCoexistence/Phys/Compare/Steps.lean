-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Compare.Pull
import Mathlib

/-! # The defect-preserving hopping: mark moves and motion of unmarked defects -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Compare

open scoped BigOperators InnerProductSpace

variable {V : Type*} [DecidableEq V]

/-! ### One hop, site by site -/

omit [DecidableEq V] in
lemma isDefect_iff (S : Conf V) (z : V) (σ : Fin 2) :
    IsDefect S z ↔ ((z, σ) ∈ S ↔ (z, 1 - σ) ∈ S) := by
  unfold IsDefect
  fin_cases σ
  · simp
  · simp [iff_comm]

lemma mem_hopTo_of_ne {x y z : V} {σ ρ : Fin 2} {S : Conf V} (hx : z ≠ x) (hy : z ≠ y) :
    (z, ρ) ∈ hopTo (x, σ) (y, σ) S ↔ (z, ρ) ∈ S := by
  simp [hopTo, hx, hy]

lemma mem_hopTo_left {x y : V} (hxy : x ≠ y) {σ : Fin 2} {S : Conf V} :
    (x, σ) ∈ hopTo (x, σ) (y, σ) S ∧ ((x, 1 - σ) ∈ hopTo (x, σ) (y, σ) S ↔ (x, 1 - σ) ∈ S) := by
  simp [hopTo, hxy, fin2_ne]

lemma mem_hopTo_right {x y : V} (hxy : x ≠ y) {σ : Fin 2} {S : Conf V} :
    (y, σ) ∉ hopTo (x, σ) (y, σ) S ∧ ((y, 1 - σ) ∈ hopTo (x, σ) (y, σ) S ↔ (y, 1 - σ) ∈ S) := by
  simp [hopTo, hxy.symm, fin2_ne]

lemma hopTo_hopTo {ι : Type*} [DecidableEq ι] {a b : ι} {S : Finset ι} (hb : b ∈ S) (ha : a ∉ S) :
    hopTo b a (hopTo a b S) = S := by
  unfold hopTo
  rw [Finset.erase_insert (fun h => ha (Finset.mem_of_mem_erase h)), Finset.insert_erase hb]

lemma isDefect_hop {x y : V} (hxy : x ≠ y) {σ : Fin 2} {S : Conf V} (hy : (y, σ) ∈ S) (hx : (x, σ) ∉ S) :
    (IsDefect (hopTo (x, σ) (y, σ) S) x ↔ ¬IsDefect S x) ∧
      (IsDefect (hopTo (x, σ) (y, σ) S) y ↔ ¬IsDefect S y) ∧
      ∀ z, z ≠ x → z ≠ y → (IsDefect (hopTo (x, σ) (y, σ) S) z ↔ IsDefect S z) := by
  refine ⟨?_, ?_, fun z hzx hzy => ?_⟩
  · rw [isDefect_iff _ x σ, isDefect_iff _ x σ, (mem_hopTo_left hxy).2]
    simp [(mem_hopTo_left (S := S) (σ := σ) hxy).1, hx]
  · rw [isDefect_iff _ y σ, isDefect_iff _ y σ, (mem_hopTo_right hxy).2]
    simp [(mem_hopTo_right (S := S) (σ := σ) hxy).1, hy]
  · unfold IsDefect
    rw [mem_hopTo_of_ne hzx hzy, mem_hopTo_of_ne hzx hzy]

lemma abs_hopAmp {ι : Type*} [DecidableEq ι] (s : SignRule ι) (a b : ι) (S : Finset ι) :
    |hopAmp s a b S| ≤ 1 := by
  unfold hopAmp
  rw [Finset.abs_prod]
  refine (Finset.prod_eq_one fun z _ => ?_).le
  have h : ∀ k i, |s.sgn k i| = 1 := fun k i => by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, s.sq_one, one_pow]
  rw [abs_mul, h, h, one_mul]

variable [Fintype V]

omit [DecidableEq V] in
/-- Two counts that flip at `x` and `y` and agree elsewhere are equal when exactly one flips up. -/
lemma card_filter_flip {p q : V → Prop} [DecidablePred p] [DecidablePred q] {x y : V} (hxy : x ≠ y)
    (hx : q x ↔ ¬p x) (hy : q y ↔ ¬p y) (hz : ∀ z, z ≠ x → z ≠ y → (q z ↔ p z)) :
    (Finset.univ.filter q).card = (Finset.univ.filter p).card ↔ ¬(p x ↔ p y) := by
  have h1 : ((Finset.univ.filter q).card : ℤ) - (Finset.univ.filter p).card =
      ((if q x then 1 else 0) - (if p x then 1 else 0)) +
        ((if q y then 1 else 0) - (if p y then 1 else 0)) := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Fintype.sum_eq_add x y hxy fun z hz' => ?_
    simp [hz z hz'.1 hz'.2]
  rw [← Int.natCast_inj, ← sub_eq_zero, h1]
  by_cases h2 : p x <;> by_cases h3 : p y <;> simp [hx, hy, h2, h3]

/-- Motion of an unmarked defect. -/
def RestStep (x y : V) (σ : Fin 2) (c' c : TagConf V) : Prop :=
  (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧ c'.1 = c.1 ∧ x ∉ c.1 ∧ y ∉ c.1 ∧
    ¬(IsDefect c.2 x ↔ IsDefect c.2 y)

instance (x y : V) (σ : Fin 2) (c' c : TagConf V) : Decidable (RestStep x y σ c' c) := by
  unfold RestStep; infer_instance

/-- Motion of a doublon. -/
def DoubStep (x y : V) (σ : Fin 2) (c' c : TagConf V) : Prop :=
  (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧ c'.1 = c.1 ∧ (y, 1 - σ) ∈ c.2 ∧
    (x, 1 - σ) ∈ c.2

instance (x y : V) (σ : Fin 2) (c' c : TagConf V) : Decidable (DoubStep x y σ c' c) := by
  unfold DoubStep; infer_instance

lemma markStep_udef {x y : V} (hxy : x ≠ y) {σ : Fin 2} {c' c : TagConf V} (hc : MarksOK c)
    (h : MarkStep x y σ c' c) : udef c' = udef c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold udef
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h3, h6]
  by_cases hzx : z = x
  · subst hzx
    have : ¬IsDefect (hopTo (z, σ) (y, σ) c.2) z := by
      rw [isDefect_iff _ z σ, (mem_hopTo_left hxy).2]
      simp [(mem_hopTo_left (S := c.2) (σ := σ) hxy).1, hc z h4 (1 - σ)]
    simp [this, h4]
  · by_cases hzy : z = y
    · subst hzy
      have : ¬IsDefect c.2 z := by
        rw [isDefect_iff _ z σ]; simp [h1, h5]
      simp [this]
    · rw [(isDefect_hop hxy h1 h2).2.2 z hzx hzy]
      simp [hzx, hzy]

lemma hop_udef {x y : V} (hxy : x ≠ y) {σ : Fin 2} {c' c : TagConf V} (h1 : (y, σ) ∈ c.2)
    (h2 : (x, σ) ∉ c.2) (h3 : c'.2 = hopTo (x, σ) (y, σ) c.2) (h4 : c'.1 = c.1) (hx : x ∉ c.1)
    (hy : y ∉ c.1) : udef c' = udef c ↔ ¬(IsDefect c.2 x ↔ IsDefect c.2 y) := by
  obtain ⟨e1, e2, e3⟩ := isDefect_hop hxy h1 h2
  have := card_filter_flip (p := fun z => z ∉ c.1 ∧ IsDefect c.2 z)
    (q := fun z => z ∉ c'.1 ∧ IsDefect c'.2 z) hxy (by simp only [h3, h4, hx, e1]; simp)
    (by simp only [h3, h4, hy, e2]; simp) (fun z hzx hzy => by rw [h3, h4, e3 z hzx hzy])
  unfold udef
  rw [this]
  simp [hx, hy]

/-! ### Splitting `tagV0` -/

/-- Sum of the hops selected by a step relation. -/
def stepMat (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : V → V → Fin 2 → TagConf V → TagConf V → Prop) [∀ x y σ c' c, Decidable (R x y σ c' c)]
    (c' c : TagConf V) : ℝ :=
  -∑ x : V, ∑ y : V, ∑ σ : Fin 2,
    if G.Adj x y ∧ R x y σ c' c then hopAmp s (x, σ) (y, σ) c.2 else 0

lemma tagV0_eq_sum (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (c' c : TagConf V) : tagV0 s G c' c = -∑ x : V, ∑ y : V, ∑ σ : Fin 2,
      if (G.Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧
        TagMove x y σ c'.1 c.1 c.2) ∧ udef c' = udef c then hopAmp s (x, σ) (y, σ) c.2 else 0 := by
  unfold tagV0 tagHop
  by_cases h : udef c' = udef c <;> simp [h]

omit [DecidableEq V] in
lemma neg_sum_add_neg_sum (f h k : V → V → Fin 2 → ℝ) (e : ∀ x y σ, f x y σ = h x y σ + k x y σ) :
    -∑ x, ∑ y, ∑ σ, f x y σ = -∑ x, ∑ y, ∑ σ, h x y σ + -∑ x, ∑ y, ∑ σ, k x y σ := by
  simp_rw [e, Finset.sum_add_distrib]
  ring

lemma ite_or_add {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (a : ℝ)
    (h : p ↔ q ∨ r) (hn : ¬(q ∧ r)) :
    (if p then a else 0) = (if q then a else 0) + if r then a else 0 := by
  by_cases hq : q
  · have hr : ¬r := fun hr => hn ⟨hq, hr⟩
    simp [h, hq, hr]
  · by_cases hr : r <;> simp [h, hq, hr]

/-- Tagged model: mark moves plus motion of unmarked defects. -/
lemma tagV0_tag (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    {c' c : TagConf V} (hc : MarksOK c) :
    tagV0 s G c' c = tagMark s G c' c + stepMat s G RestStep c' c := by
  rw [tagV0_eq_sum]
  unfold tagMark stepMat
  refine neg_sum_add_neg_sum _ _ _ fun x y σ => ite_or_add _ ?_ ?_
  swap
  · rintro ⟨⟨_, h1⟩, _, h2⟩; exact h2.2.2.2.2.1 h1.2.2.2.1
  constructor
  · rintro ⟨⟨hxy, h1, h2, h3, h4⟩, h5⟩
    rcases h4 with ⟨h4, h6⟩ | ⟨h4, h6, h7⟩
    · right
      have hy : y ∉ c.1 := fun hy => hc y hy σ h1
      exact ⟨hxy, h1, h2, h3, h6, h4, hy, (hop_udef (G.ne_of_adj hxy) h1 h2 h3 h6 h4 hy).mp h5⟩
    · exact Or.inl ⟨hxy, h1, h2, h3, h4, h6, h7⟩
  · rintro (⟨hxy, h⟩ | ⟨hxy, h1, h2, h3, h4, h5, h6, h7⟩)
    · have hu := markStep_udef (G.ne_of_adj hxy) hc h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨⟨hxy, h1, h2, h3, Or.inr ⟨h4, h5, h6⟩⟩, hu⟩
    · exact ⟨⟨hxy, h1, h2, h3, Or.inl ⟨h5, h4⟩⟩,
        (hop_udef (G.ne_of_adj hxy) h1 h2 h3 h4 h5 h6).mpr h7⟩

/-! ### Physical configurations: mark every vacancy -/

/-- Empty sites. -/
def empties (S : Conf V) : Finset V := Finset.univ.filter fun x => (x, 0) ∉ S ∧ (x, 1) ∉ S

lemma mem_empties {S : Conf V} {z : V} (σ : Fin 2) :
    z ∈ empties S ↔ (z, σ) ∉ S ∧ (z, 1 - σ) ∉ S := by
  unfold empties
  fin_cases σ
  · simp
  · simp [and_comm]

/-- Mark every empty site. -/
def markAll (c : TagConf V) : TagConf V := (empties c.2, c.2)

lemma marksOK_markAll (c : TagConf V) : MarksOK (markAll c) := fun _ hx σ => ((mem_empties σ).mp hx).1

lemma empties_hop {x y : V} (hxy : x ≠ y) {σ : Fin 2} {S : Conf V} (hy : (y, 1 - σ) ∉ S) :
    empties (hopTo (x, σ) (y, σ) S) = insert y ((empties S).erase x) := by
  ext z
  rw [mem_empties σ]
  by_cases hzx : z = x
  · subst hzx; simp [(mem_hopTo_left (S := S) (σ := σ) hxy).1, hxy]
  · by_cases hzy : z = y
    · subst hzy
      simp [(mem_hopTo_right (S := S) (σ := σ) hxy).1, (mem_hopTo_right (S := S) (σ := σ) hxy).2, hy]
    · rw [mem_hopTo_of_ne hzx hzy, mem_hopTo_of_ne hzx hzy]
      simp [hzx, hzy, mem_empties σ]

/-- Physical model: vacancy moves plus motion of doublons. -/
lemma tagV0_hub (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    {c' c : TagConf V} (hc : c.1 = ∅) (hc' : c'.1 = ∅) :
    tagV0 s G c' c = tagMark s G (markAll c') (markAll c) + stepMat s G DoubStep c' c := by
  rw [tagV0_eq_sum]
  unfold tagMark stepMat
  refine neg_sum_add_neg_sum _ _ _ fun x y σ => ite_or_add _ ?_ ?_
  swap
  · rintro ⟨⟨_, h1⟩, _, h2⟩; exact h1.2.2.2.2.1 h2.2.2.2.2.1
  have key : G.Adj x y → (y, σ) ∈ c.2 → (x, σ) ∉ c.2 → c'.2 = hopTo (x, σ) (y, σ) c.2 →
      (udef c' = udef c ↔ ((x, 1 - σ) ∈ c.2 ↔ (y, 1 - σ) ∈ c.2)) := by
    intro hxy h1 h2 h3
    rw [hop_udef (G.ne_of_adj hxy) h1 h2 h3 (hc'.trans hc.symm) (by simp [hc]) (by simp [hc]),
      isDefect_iff _ x σ, isDefect_iff _ y σ]
    simp only [h1, h2, true_iff, false_iff]
    tauto
  constructor
  · rintro ⟨⟨hxy, h1, h2, h3, _⟩, h5⟩
    rw [key hxy h1 h2 h3] at h5
    by_cases hx : (x, 1 - σ) ∈ c.2
    · exact Or.inr ⟨hxy, h1, h2, h3, hc'.trans hc.symm, h5.mp hx, hx⟩
    · have hy : (y, 1 - σ) ∉ c.2 := fun h => hx (h5.mpr h)
      refine Or.inl ⟨hxy, h1, h2, h3, (mem_empties σ).mpr ⟨h2, hx⟩, hy, ?_⟩
      change empties c'.2 = insert y ((empties c.2).erase x)
      rw [h3, empties_hop (G.ne_of_adj hxy) hy]
  · have hm : TagMove x y σ c'.1 c.1 c.2 := Or.inl ⟨by simp [hc], hc'.trans hc.symm⟩
    rintro (⟨hxy, h1, h2, h3, h4, h5, _⟩ | ⟨hxy, h1, h2, h3, _, h5, h6⟩)
    · refine ⟨⟨hxy, h1, h2, h3, hm⟩, (key hxy h1 h2 h3).mpr ?_⟩
      have hx : (x, 1 - σ) ∉ c.2 := ((mem_empties σ).mp h4).2
      exact iff_of_false hx h5
    · exact ⟨⟨hxy, h1, h2, h3, hm⟩, (key hxy h1 h2 h3).mpr (iff_of_true h6 h5)⟩

lemma empties_exch {x y : V} (hxy : x ≠ y) {σ : Fin 2} {S : Conf V} (h1 : (y, σ) ∈ S)
    (h2 : (x, 1 - σ) ∈ S) :
    empties (hopTo (y, 1 - σ) (x, 1 - σ) (hopTo (x, σ) (y, σ) S)) = empties S := by
  ext z
  rw [mem_empties σ, mem_empties σ]
  have hn := fin2_ne σ
  by_cases hzx : z = x
  · subst hzx; simp [hopTo, hxy, h2, hn.symm]
  · by_cases hzy : z = y
    · subst hzy; simp [hopTo, h1]
    · simp [hopTo, hzx, hzy]

lemma fockExchange_markAll (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    {c' c : TagConf V} (hc : c.1 = ∅) (hc' : c'.1 = ∅) :
    fockExchange s G (markAll c') (markAll c) = fockExchange s G c' c := by
  unfold fockExchange
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : G.Adj x y
  swap
  · simp [hxy]
  rw [ite_eq_left hxy, ite_eq_left hxy]
  have hne := G.ne_of_adj hxy
  unfold fockSinglet
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : (y, σ) ∈ c.2 ∧ (y, 1 - σ) ∉ c.2 ∧ (x, 1 - σ) ∈ c.2 ∧ (x, σ) ∉ c.2
  swap
  · rw [ite_eq_right (fun h' => h h'.2.2.2), ite_eq_right (fun h' => h h'.2.2.2)]
  have h0 : x ∉ c.1 ∧ y ∉ c.1 ∧ c'.1 = c.1 ∧ (y, σ) ∈ c.2 ∧ (y, 1 - σ) ∉ c.2 ∧ (x, 1 - σ) ∈ c.2 ∧
      (x, σ) ∉ c.2 := ⟨by simp [hc], by simp [hc], hc'.trans hc.symm, h⟩
  rw [ite_eq_left h0]
  have hx : x ∉ empties c.2 := fun h' => ((mem_empties σ).mp h').2 h.2.2.1
  have hy : y ∉ empties c.2 := fun h' => ((mem_empties σ).mp h').1 h.1
  by_cases he : empties c'.2 = empties c.2
  · have h1 : x ∉ (markAll c).1 ∧ y ∉ (markAll c).1 ∧ (markAll c').1 = (markAll c).1 ∧
        (y, σ) ∈ (markAll c).2 ∧ (y, 1 - σ) ∉ (markAll c).2 ∧ (x, 1 - σ) ∈ (markAll c).2 ∧
        (x, σ) ∉ (markAll c).2 := ⟨hx, hy, he, h⟩
    rw [ite_eq_left h1]
    rfl
  · rw [ite_eq_right (fun h' => he h'.2.2.1)]
    have n1 : c'.2 ≠ c.2 := fun h' => he (by rw [h'])
    have n2 : c'.2 ≠ hopTo (y, 1 - σ) (x, 1 - σ) (hopTo (x, σ) (y, σ) c.2) := fun h' =>
      he (by rw [h', empties_exch hne h.1 h.2.2.1])
    rw [ite_eq_right n1, ite_eq_right n2]
    ring

/-! ### Row sums -/

lemma stepMat_eq (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : V → V → Fin 2 → TagConf V → TagConf V → Prop) [∀ x y σ c' c, Decidable (R x y σ c' c)] :
    stepMat s G R = fun c' c => -∑ b : (V × V) × Fin 2,
      if G.Adj b.1.1 b.1.2 ∧ R b.1.1 b.1.2 b.2 c' c
        then hopAmp s (b.1.1, b.2) (b.1.2, b.2) c.2 else 0 := by
  funext c' c
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

lemma card_triples_le {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ) (A : Finset V) :
    (Finset.univ.filter fun b : (V × V) × Fin 2 => b.1.1 ∈ A ∧ G.Adj b.1.1 b.1.2).card ≤
      2 * (Δ * A.card) := by
  have : (Finset.univ.filter fun b : (V × V) × Fin 2 => b.1.1 ∈ A ∧ G.Adj b.1.1 b.1.2) =
      (Finset.univ.filter fun b : V × V => b.1 ∈ A ∧ G.Adj b.1 b.2) ×ˢ Finset.univ := by
    ext ⟨b, σ⟩; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left 2 (card_pairs_le hG A)

lemma card_triples_le' {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ) (A : Finset V) :
    (Finset.univ.filter fun b : (V × V) × Fin 2 => b.1.2 ∈ A ∧ G.Adj b.1.1 b.1.2).card ≤
      2 * (Δ * A.card) := by
  have : (Finset.univ.filter fun b : (V × V) × Fin 2 => b.1.2 ∈ A ∧ G.Adj b.1.1 b.1.2) =
      (Finset.univ.filter fun b : V × V => b.2 ∈ A ∧ G.Adj b.1 b.2) ×ˢ Finset.univ := by
    ext ⟨b, σ⟩; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left 2 (card_pairs_le' hG A)

/-- Unmarked defects. -/
def udefSet (c : TagConf V) : Finset V := Finset.univ.filter fun x => x ∉ c.1 ∧ IsDefect c.2 x

/-- Doubly occupied sites. -/
def doubSet (S : Conf V) : Finset V := Finset.univ.filter fun x => (x, 0) ∈ S ∧ (x, 1) ∈ S

lemma mem_doubSet {S : Conf V} {z : V} (σ : Fin 2) : z ∈ doubSet S ↔ (z, σ) ∈ S ∧ (z, 1 - σ) ∈ S := by
  unfold doubSet
  fin_cases σ
  · simp
  · simp [and_comm]

lemma card_touch_le {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ) (c : TagConf V) :
    ((Finset.univ.filter fun b : (V × V) × Fin 2 =>
      (b.1.1 ∈ udefSet c ∨ b.1.2 ∈ udefSet c) ∧ G.Adj b.1.1 b.1.2).card : ℝ) ≤ 4 * Δ * udef c := by
  have h1 : (Finset.univ.filter fun b : (V × V) × Fin 2 =>
      (b.1.1 ∈ udefSet c ∨ b.1.2 ∈ udefSet c) ∧ G.Adj b.1.1 b.1.2) =
      (Finset.univ.filter fun b : (V × V) × Fin 2 => b.1.1 ∈ udefSet c ∧ G.Adj b.1.1 b.1.2) ∪
      (Finset.univ.filter fun b : (V × V) × Fin 2 => b.1.2 ∈ udefSet c ∧ G.Adj b.1.1 b.1.2) := by
    ext b; simp [or_and_right]
  have h2 : (Finset.univ.filter fun b : (V × V) × Fin 2 =>
      (b.1.1 ∈ udefSet c ∨ b.1.2 ∈ udefSet c) ∧ G.Adj b.1.1 b.1.2).card ≤ 4 * Δ * udef c := by
    rw [h1]
    refine (Finset.card_union_le _ _).trans ?_
    calc _ ≤ 2 * (Δ * udef c) + 2 * (Δ * udef c) :=
          add_le_add (card_triples_le hG (udefSet c)) (card_triples_le' hG (udefSet c))
      _ = _ := by ring
  exact_mod_cast h2

lemma abs_qf_rest_le (s : SignRule (V × Fin 2)) {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : DegLe G Δ) (ψ : TagConf V → ℝ) :
    |qf (stepMat s G RestStep) ψ| ≤ ∑ c, (4 * Δ * udef c : ℝ) * ‖ψ c‖ ^ 2 := by
  rw [stepMat_eq, qf_neg_mat, abs_neg]
  have key := abs_qf_family_le
    (p := fun (b : (V × V) × Fin 2) c' c => G.Adj b.1.1 b.1.2 ∧ RestStep b.1.1 b.1.2 b.2 c' c)
    (a := fun b c => hopAmp s (b.1.1, b.2) (b.1.2, b.2) c.2) (fun b c => abs_hopAmp s _ _ _)
    (F := fun b c => (c.1, hopTo (b.1.1, b.2) (b.1.2, b.2) c.2))
    (F' := fun b c => (c.1, hopTo (b.1.2, b.2) (b.1.1, b.2) c.2))
    (q := fun b c => (b.1.1 ∈ udefSet c ∨ b.1.2 ∈ udefSet c) ∧ G.Adj b.1.1 b.1.2)
    (q' := fun b c => (b.1.1 ∈ udefSet c ∨ b.1.2 ∈ udefSet c) ∧ G.Adj b.1.1 b.1.2)
    (by
      rintro ⟨⟨x, y⟩, σ⟩ c' c ⟨hxy, h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨Prod.ext h4 h3, ?_, hxy⟩
      simp only [udefSet, Finset.mem_filter, Finset.mem_univ, true_and, h5, h6, not_false_eq_true]
      tauto)
    (by
      rintro ⟨⟨x, y⟩, σ⟩ c' c ⟨hxy, h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨Prod.ext h4.symm ?_, ?_, hxy⟩
      · simp only [h3]; exact (hopTo_hopTo h1 h2).symm
      · obtain ⟨e1, e2, _⟩ := isDefect_hop (G.ne_of_adj hxy) h1 h2
        simp only [udefSet, Finset.mem_filter, Finset.mem_univ, true_and, h3, h4, h5, h6,
          not_false_eq_true, e1, e2]
        tauto)
    (fun c => (4 * Δ * udef c : ℝ)) (fun c => card_touch_le hG c) (fun c => card_touch_le hG c) ψ
  exact key

lemma abs_qf_doub_le (s : SignRule (V × Fin 2)) {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : DegLe G Δ) (ψ : TagConf V → ℝ) :
    |qf (stepMat s G DoubStep) ψ| ≤ ∑ c, (2 * Δ * doublons c.2 : ℝ) * ‖ψ c‖ ^ 2 := by
  rw [stepMat_eq, qf_neg_mat, abs_neg]
  have key := abs_qf_family_le
    (p := fun (b : (V × V) × Fin 2) c' c => G.Adj b.1.1 b.1.2 ∧ DoubStep b.1.1 b.1.2 b.2 c' c)
    (a := fun b c => hopAmp s (b.1.1, b.2) (b.1.2, b.2) c.2) (fun b c => abs_hopAmp s _ _ _)
    (F := fun b c => (c.1, hopTo (b.1.1, b.2) (b.1.2, b.2) c.2))
    (F' := fun b c => (c.1, hopTo (b.1.2, b.2) (b.1.1, b.2) c.2))
    (q := fun b c => b.1.2 ∈ doubSet c.2 ∧ G.Adj b.1.1 b.1.2)
    (q' := fun b c => b.1.1 ∈ doubSet c.2 ∧ G.Adj b.1.1 b.1.2)
    (by
      rintro ⟨⟨x, y⟩, σ⟩ c' c ⟨hxy, h1, h2, h3, h4, h5, h6⟩
      exact ⟨Prod.ext h4 h3, (mem_doubSet σ).mpr ⟨h1, h5⟩, hxy⟩)
    (by
      rintro ⟨⟨x, y⟩, σ⟩ c' c ⟨hxy, h1, h2, h3, h4, h5, h6⟩
      refine ⟨Prod.ext h4.symm ?_, (mem_doubSet σ).mpr ?_, hxy⟩
      · simp only [h3]; exact (hopTo_hopTo h1 h2).symm
      · have := mem_hopTo_left (S := c.2) (σ := σ) (G.ne_of_adj hxy)
        rw [h3]; exact ⟨this.1, this.2.mpr h6⟩)
    (fun c => (2 * Δ * doublons c.2 : ℝ))
    (fun c => by
      have := card_triples_le' hG (doubSet c.2)
      have e : (doubSet c.2).card = doublons c.2 := rfl
      rw [e, ← mul_assoc] at this
      exact_mod_cast this)
    (fun c => by
      have := card_triples_le hG (doubSet c.2)
      have e : (doubSet c.2).card = doublons c.2 := rfl
      rw [e, ← mul_assoc] at this
      exact_mod_cast this) ψ
  exact key

end HubbardCoexistence.Phys.Compare
