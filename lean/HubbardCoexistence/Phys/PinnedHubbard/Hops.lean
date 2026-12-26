-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Compare.Density
public import HubbardCoexistence.Phys.Reset
import Mathlib

/-!
# Hops of the Hubbard matrix and a weighted Schur test

A directed hop is a triple `((x, y), σ)`: an electron of spin `σ` moves from `y` to `x`. The defects inside
a region `p` are counted by `dp p`. Every hop with an end in `p` changes the defect status of this end.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Compare

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Directed hops. -/
abbrev Bd (V : Type*) : Type _ := (V × V) × Fin 2

/-- The hop is allowed on `S`. -/
def Ok (b : Bd V) (S : Conf V) : Prop := (b.1.2, b.2) ∈ S ∧ (b.1.1, b.2) ∉ S

instance (b : Bd V) : DecidablePred (Ok b) := fun S => by unfold Ok; infer_instance

/-- Result of the hop. -/
def mv (b : Bd V) (S : Conf V) : Conf V := hopTo (b.1.1, b.2) (b.1.2, b.2) S

/-- The reversed hop. -/
def rev (b : Bd V) : Bd V := ((b.1.2, b.1.1), b.2)

/-- Amplitude of the hop. -/
def amp (s : SignRule (V × Fin 2)) (b : Bd V) (S : Conf V) : ℝ := hopAmp s (b.1.1, b.2) (b.1.2, b.2) S

omit [Fintype V] in
lemma ok_rev {b : Bd V} (hb : b.1.1 ≠ b.1.2) {S : Conf V} (_h : Ok b S) : Ok (rev b) (mv b S) := by
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  simp only [rev, mv, hopTo, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, not_or]
  exact ⟨fun h => hb h.1.symm, fun h => h.1 rfl⟩

omit [Fintype V] in
lemma mv_rev {b : Bd V} {S : Conf V} (h : Ok b S) : mv (rev b) (mv b S) = S :=
  Compare.hopTo_hopTo h.1 h.2

omit [Fintype V] in
lemma abs_amp (s : SignRule (V × Fin 2)) (b : Bd V) (S : Conf V) : |amp s b S| ≤ 1 := abs_hopAmp s _ _ _

/-- Sum of a function over all hops of the Hubbard matrix. -/
lemma sum_hubMat (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (F : Conf V → Conf V → ℝ) :
    ∑ S', ∑ S, hubMat s G U S' S * F S' S = ∑ S, U / 2 * defects S * F S S -
      ∑ b : Bd V, ∑ S, if G.Adj b.1.1 b.1.2 ∧ Ok b S then amp s b S * F (mv b S) S else 0 := by
  have h1 : ∀ S' S, hubMat s G U S' S * F S' S = (if S' = S then U / 2 * defects S * F S S else 0) -
      ∑ b : Bd V, if S' = mv b S then
        (if G.Adj b.1.1 b.1.2 ∧ Ok b S then amp s b S * F (mv b S) S else 0) else 0 := by
    intro S' S
    unfold hubMat
    rw [sub_mul]
    congr 1
    · split_ifs with h
      · rw [h]
      · rw [zero_mul]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h2 : S' = mv ((x, y), σ) S
      · subst h2
        rw [ite_eq_left (rfl : mv ((x, y), σ) S = mv ((x, y), σ) S)]
        by_cases hc : G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S
        · rw [ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, rfl⟩,
            ite_eq_left (show G.Adj ((x, y), σ).1.1 ((x, y), σ).1.2 ∧ Ok ((x, y), σ) S from ⟨hc.1, hc.2⟩)]
          rfl
        · rw [ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩, ite_eq_right fun h => hc ⟨h.1, h.2⟩, zero_mul]
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2.2.2, zero_mul]
  simp_rw [h1, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun S' _ => by simp
  · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Conf V))) (t := (Finset.univ : Finset (Bd V)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => by simp

/-- The hopping form over a family `E` of directed hops. -/
def hopE (s : SignRule (V × Fin 2)) (E : Bd V → Prop) [DecidablePred E] (φ : Conf V → H) : ℝ :=
  ∑ b, ∑ S, if E b ∧ Ok b S then amp s b S * ⟪φ (mv b S), φ S⟫_ℝ else 0

lemma qf_hubMat (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (φ : Conf V → H) : qf (hubMat s G U) φ = ∑ S, U / 2 * defects S * ‖φ S‖ ^ 2 -
      hopE s (fun b => G.Adj b.1.1 b.1.2) φ := by
  unfold qf hopE
  rw [sum_hubMat s G U fun S' S => ⟪φ S', φ S⟫_ℝ]
  simp only [real_inner_self_eq_norm_sq]

/-- Splitting the hopping form into three classes of hops. -/
lemma hopE_split (s : SignRule (V × Fin 2)) (E E₁ E₂ E₃ : Bd V → Prop) [DecidablePred E]
    [DecidablePred E₁] [DecidablePred E₂] [DecidablePred E₃]
    (h : ∀ b, (if E b then (1 : ℝ) else 0) = (if E₁ b then 1 else 0) + (if E₂ b then 1 else 0) +
      if E₃ b then 1 else 0) (φ : Conf V → H) :
    hopE s E φ = hopE s E₁ φ + hopE s E₂ φ + hopE s E₃ φ := by
  unfold hopE
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e : ∀ (P : Prop) [Decidable P] (r : ℝ), (if P ∧ Ok b S then r else 0) =
      (if P then 1 else 0) * (if Ok b S then r else 0) := by
    intro P _ r
    by_cases h1 : P <;> by_cases h2 : Ok b S <;> simp [h1, h2]
  rw [e (E b), e (E₁ b), e (E₂ b), e (E₃ b), h b]
  ring

/-! ### The weighted Schur test -/

lemma sum_hops_rev (E : Bd V → Prop) [DecidablePred E] (hE : ∀ b, E b → E (rev b))
    (hne : ∀ b, E b → b.1.1 ≠ b.1.2) (f : Bd V → Conf V → ℝ) :
    ∑ b, ∑ S, (if E b ∧ Ok b S then f (rev b) (mv b S) else 0) =
      ∑ b, ∑ S, if E b ∧ Ok b S then f b S else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => (rev q.1, mv q.1 q.2)) (fun q => (rev q.1, mv q.1 q.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, S⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
    exact ⟨hE b h.1, ok_rev (hne b h.1) h.2⟩
  · rintro ⟨b, S⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
    exact ⟨hE b h.1, ok_rev (hne b h.1) h.2⟩
  · rintro ⟨b, S⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
    exact Prod.ext rfl (mv_rev h.2)
  · rintro ⟨b, S⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
    exact Prod.ext rfl (mv_rev h.2)
  · rintro ⟨b, S⟩ _; rfl

/-- Weighted Schur test over a symmetric family of hops. -/
lemma sum_hops_le (E : Bd V → Prop) [DecidablePred E] (hE : ∀ b, E b → E (rev b))
    (hne : ∀ b, E b → b.1.1 ≠ b.1.2) (a : Conf V → ℝ) (T w : Bd V → Conf V → ℝ)
    (h : ∀ b S, E b → Ok b S →
      T b S ≤ w b S * a S ^ 2 + w (rev b) (mv b S) * a (mv b S) ^ 2) :
    ∑ b, ∑ S, (if E b ∧ Ok b S then T b S else 0) ≤
      2 * ∑ S, (∑ b, if E b ∧ Ok b S then w b S else 0) * a S ^ 2 := by
  have h1 : ∑ b, ∑ S, (if E b ∧ Ok b S then T b S else 0) ≤
      ∑ b, ∑ S, (if E b ∧ Ok b S then w b S * a S ^ 2 else 0) +
        ∑ b, ∑ S, (if E b ∧ Ok b S then w (rev b) (mv b S) * a (mv b S) ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    split_ifs with hc
    · exact h b S hc.1 hc.2
    · simp
  rw [sum_hops_rev E hE hne fun b S => w b S * a S ^ 2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← two_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp

/-! ### Defects in a region -/

section Region

variable (p : V → Prop) [DecidablePred p]

/-- Number of defects in the region. -/
def dp (S : Conf V) : ℕ := (Finset.univ.filter fun z => p z ∧ IsDefect S z).card

/-- One end of the hop is a defect in the region. -/
def Heavy (b : Bd V) (S : Conf V) : Prop :=
  (p b.1.1 ∧ IsDefect S b.1.1) ∨ (p b.1.2 ∧ IsDefect S b.1.2)

instance (b : Bd V) : DecidablePred (Heavy p b) := fun S => by unfold Heavy; infer_instance

/-- One end of the hop is in the region. -/
def Touches (b : Bd V) : Prop := p b.1.1 ∨ p b.1.2

instance : DecidablePred (Touches p) := fun b => by unfold Touches; infer_instance

variable {p}

lemma dp_congr {S S' : Conf V} (h : ∀ z, p z → (IsDefect S' z ↔ IsDefect S z)) : dp p S' = dp p S := by
  unfold dp
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (h z h1).mp h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (h z h1).mpr h2⟩

omit [Fintype V] in
lemma defect_flip {b : Bd V} (hb : b.1.1 ≠ b.1.2) {S : Conf V} (h : Ok b S) :
    (IsDefect (mv b S) b.1.1 ↔ ¬IsDefect S b.1.1) ∧ (IsDefect (mv b S) b.1.2 ↔ ¬IsDefect S b.1.2) ∧
      ∀ z, z ≠ b.1.1 → z ≠ b.1.2 → (IsDefect (mv b S) z ↔ IsDefect S z) :=
  isDefect_hop hb h.1 h.2

lemma dp_outside {b : Bd V} (hb : b.1.1 ≠ b.1.2) {S : Conf V} (h : Ok b S) (ht : ¬Touches p b) :
    dp p (mv b S) = dp p S := by
  refine dp_congr fun z hz => (defect_flip hb h).2.2 z ?_ ?_
  · rintro rfl; exact ht (Or.inl hz)
  · rintro rfl; exact ht (Or.inr hz)

omit [Fintype V] [DecidablePred p] in
lemma heavy_or {b : Bd V} (hb : b.1.1 ≠ b.1.2) {S : Conf V} (h : Ok b S) (ht : Touches p b) :
    Heavy p b S ∨ Heavy p (rev b) (mv b S) := by
  obtain ⟨h1, h2, -⟩ := defect_flip hb h
  unfold Heavy rev
  simp only
  rw [h1, h2]
  rcases ht with ht | ht
  · by_cases hd : IsDefect S b.1.1
    · exact Or.inl (Or.inl ⟨ht, hd⟩)
    · exact Or.inr (Or.inr ⟨ht, hd⟩)
  · by_cases hd : IsDefect S b.1.2
    · exact Or.inl (Or.inr ⟨ht, hd⟩)
    · exact Or.inr (Or.inl ⟨ht, hd⟩)

/-- Creating a defect in the region without destroying one raises the count. -/
lemma dp_lt {b : Bd V} (hb : b.1.1 ≠ b.1.2) {S : Conf V} (h : Ok b S) (h1 : ¬Heavy p b S)
    (h2 : Heavy p (rev b) (mv b S)) : dp p S < dp p (mv b S) := by
  obtain ⟨f1, f2, f3⟩ := defect_flip hb h
  unfold dp
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun he => ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    refine ⟨hz.1, (f3 z ?_ ?_).mpr hz.2⟩
    · rintro rfl; exact h1 (Or.inl hz)
    · rintro rfl; exact h1 (Or.inr hz)
  · rcases h2 with h2 | h2
    · have : b.1.2 ∈ Finset.univ.filter fun z => p z ∧ IsDefect S z := by
        rw [he]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      exact h1 (Or.inr (Finset.mem_filter.mp this).2)
    · have : b.1.1 ∈ Finset.univ.filter fun z => p z ∧ IsDefect S z := by
        rw [he]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      exact h1 (Or.inl (Finset.mem_filter.mp this).2)

omit [Fintype V] [DecidablePred p] in
/-- If a defect of the region is destroyed and one is created, both ends lie in the region and one defect
moves. -/
lemma heavy_both {b : Bd V} (hb : b.1.1 ≠ b.1.2) {S : Conf V} (h : Ok b S) (h1 : Heavy p b S)
    (h2 : Heavy p (rev b) (mv b S)) :
    p b.1.1 ∧ p b.1.2 ∧ (IsDefect S b.1.1 ↔ ¬IsDefect S b.1.2) := by
  obtain ⟨f1, f2, -⟩ := defect_flip hb h
  unfold Heavy rev at *
  simp only at h1 h2
  rw [f1, f2] at h2
  tauto

lemma dp_move {b : Bd V} (hb : b.1.1 ≠ b.1.2) {S : Conf V} (h : Ok b S) (h1 : Heavy p b S)
    (h2 : Heavy p (rev b) (mv b S)) : dp p (mv b S) = dp p S := by
  obtain ⟨p1, p2, hx⟩ := heavy_both hb h h1 h2
  obtain ⟨f1, f2, f3⟩ := defect_flip hb h
  unfold dp
  refine (card_filter_flip (p := fun z => p z ∧ IsDefect S z) (q := fun z => p z ∧ IsDefect (mv b S) z)
    hb ?_ ?_ ?_).mpr ?_
  · simp [p1, f1]
  · simp [p2, f2]
  · intro z hz1 hz2; rw [f3 z hz1 hz2]
  · simp only [p1, p2, true_and]
    tauto

variable {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}

lemma card_heavy_le (hG : DegLe G Δ) (S : Conf V) :
    ((Finset.univ.filter fun b : Bd V => G.Adj b.1.1 b.1.2 ∧ Heavy p b S).card : ℝ) ≤
      4 * Δ * dp p S := by
  set A : Finset V := Finset.univ.filter fun z => p z ∧ IsDefect S z with hA
  have h1 : (Finset.univ.filter fun b : Bd V => G.Adj b.1.1 b.1.2 ∧ Heavy p b S) ⊆
      (Finset.univ.filter fun b : Bd V => b.1.1 ∈ A ∧ G.Adj b.1.1 b.1.2) ∪
      (Finset.univ.filter fun b : Bd V => b.1.2 ∈ A ∧ G.Adj b.1.1 b.1.2) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hA] at hb ⊢
    rcases hb.2 with h | h
    · exact Or.inl ⟨h, hb.1⟩
    · exact Or.inr ⟨h, hb.1⟩
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (add_le_add (card_triples_le hG A) (card_triples_le' hG A)))
  have h3 : A.card = dp p S := rfl
  rw [h3] at h2
  calc ((Finset.univ.filter fun b : Bd V => G.Adj b.1.1 b.1.2 ∧ Heavy p b S).card : ℝ)
      ≤ ((2 * (Δ * dp p S) + 2 * (Δ * dp p S) : ℕ) : ℝ) := by exact_mod_cast h2
    _ = 4 * Δ * dp p S := by push_cast; ring

lemma card_touches_le (hG : DegLe G Δ) :
    ((Finset.univ.filter fun b : Bd V => G.Adj b.1.1 b.1.2 ∧ Touches p b).card : ℝ) ≤
      4 * Δ * (Finset.univ.filter p).card := by
  set A : Finset V := Finset.univ.filter p with hA
  have h1 : (Finset.univ.filter fun b : Bd V => G.Adj b.1.1 b.1.2 ∧ Touches p b) ⊆
      (Finset.univ.filter fun b : Bd V => b.1.1 ∈ A ∧ G.Adj b.1.1 b.1.2) ∪
      (Finset.univ.filter fun b : Bd V => b.1.2 ∈ A ∧ G.Adj b.1.1 b.1.2) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hA] at hb ⊢
    rcases hb.2 with h | h
    · exact Or.inl ⟨h, hb.1⟩
    · exact Or.inr ⟨h, hb.1⟩
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (add_le_add (card_triples_le hG A) (card_triples_le' hG A)))
  calc ((Finset.univ.filter fun b : Bd V => G.Adj b.1.1 b.1.2 ∧ Touches p b).card : ℝ)
      ≤ ((2 * (Δ * A.card) + 2 * (Δ * A.card) : ℕ) : ℝ) := by exact_mod_cast h2
    _ = 4 * Δ * A.card := by push_cast; ring

omit [DecidableEq V] in
lemma card_cross_le :
    ((Finset.univ.filter fun b : Bd V => G.Adj b.1.1 b.1.2 ∧ ¬(p b.1.1 ↔ p b.1.2)).card : ℝ) ≤
      2 * cutSize G p := by
  have h : (Finset.univ.filter fun b : Bd V => G.Adj b.1.1 b.1.2 ∧ ¬(p b.1.1 ↔ p b.1.2)) =
      (Finset.univ.filter fun b : V × V => G.Adj b.1 b.2 ∧ ¬(p b.1 ↔ p b.2)) ×ˢ Finset.univ := by
    ext ⟨b, σ⟩; simp
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  unfold cutSize
  push_cast
  linarith

/-! ### The weight that charges pairs of defects -/

variable (p) in
/-- Weight `κ` for every hop and `K` more at a defect of a configuration with at least two defects in the
region. -/
def wt (κ K : ℝ) (b : Bd V) (S : Conf V) : ℝ := κ + if Heavy p b S ∧ 2 ≤ dp p S then K else 0

lemma amgm {κ K : ℝ} (hκ : 0 < κ) (h : 1 ≤ 4 * κ * K) (a b : ℝ) : a * b ≤ κ * a ^ 2 + K * b ^ 2 := by
  have h1 : 0 ≤ 4 * κ * (κ * a ^ 2 + K * b ^ 2 - a * b) := by
    have e : 4 * κ * (κ * a ^ 2 + K * b ^ 2 - a * b) = (2 * κ * a - b) ^ 2 + (4 * κ * K - 1) * b ^ 2 := by
      ring
    rw [e]
    have := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg b)
    linarith [sq_nonneg (2 * κ * a - b)]
  have h2 := (mul_nonneg_iff_of_pos_left (by positivity : 0 < 4 * κ)).mp h1
  linarith

/-- A hop with an end in the region between configurations not both of which have at most one defect. -/
lemma pair_le_wt {κ K : ℝ} (hκ : 0 < κ) (hK : 1 / 2 ≤ K) (h4 : 1 ≤ 4 * κ * K) {b : Bd V}
    (hb : b.1.1 ≠ b.1.2) {S : Conf V} (h : Ok b S) (ht : Touches p b)
    (h2 : 2 ≤ dp p S ∨ 2 ≤ dp p (mv b S)) (a : Conf V → ℝ) :
    a (mv b S) * a S ≤ wt p κ K b S * a S ^ 2 + wt p κ K (rev b) (mv b S) * a (mv b S) ^ 2 := by
  have hK0 : 0 ≤ K := by linarith
  have s1 := sq_nonneg (a S)
  have s2 := sq_nonneg (a (mv b S))
  unfold wt
  by_cases c1 : Heavy p b S
  · by_cases c2 : Heavy p (rev b) (mv b S)
    · have hd := dp_move hb h c1 c2
      have h2' : 2 ≤ dp p S := by omega
      rw [ite_eq_left ⟨c1, h2'⟩, ite_eq_left ⟨c2, by omega⟩]
      have := sq_nonneg (a (mv b S) - a S)
      nlinarith [mul_nonneg hκ.le s1, mul_nonneg hκ.le s2,
        mul_nonneg (sub_nonneg.mpr hK) s1, mul_nonneg (sub_nonneg.mpr hK) s2]
    · have hr : mv (rev b) (mv b S) = S := mv_rev h
      have hd : dp p (mv b S) < dp p S := by
        have := dp_lt (p := p) (b := rev b) (S := mv b S) (fun e => hb e.symm) (ok_rev hb h) c2
          (by rw [hr]; exact c1)
        rwa [hr] at this
      rw [ite_eq_left ⟨c1, by omega⟩]
      have h5 := amgm hκ h4 (a (mv b S)) (a S)
      have h6 : 0 ≤ (if Heavy p (rev b) (mv b S) ∧ 2 ≤ dp p (mv b S) then K else 0) * a (mv b S) ^ 2 := by
        split_ifs
        · positivity
        · simp
      nlinarith [mul_nonneg hκ.le s1]
  · have c2 : Heavy p (rev b) (mv b S) := (heavy_or hb h ht).resolve_left c1
    have hd := dp_lt hb h c1 c2
    have e2 : (if Heavy p (rev b) (mv b S) ∧ 2 ≤ dp p (mv b S) then K else 0) = K :=
      ite_eq_left ⟨c2, by omega⟩
    rw [e2]
    have h5 := amgm hκ h4 (a S) (a (mv b S))
    have h6 : 0 ≤ (if Heavy p b S ∧ 2 ≤ dp p S then K else 0) * a S ^ 2 := by
      split_ifs
      · positivity
      · simp
    nlinarith [mul_nonneg hκ.le s2]

/-- Total weight at one configuration. -/
lemma sum_wt_le (hG : DegLe G Δ) {κ K : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K) (E : Bd V → Prop) [DecidablePred E]
    (hE : ∀ b, E b → G.Adj b.1.1 b.1.2) {N : ℝ}
    (hN : ((Finset.univ.filter E).card : ℝ) ≤ N) (S : Conf V) :
    (∑ b, if E b ∧ Ok b S then wt p κ K b S else 0) ≤
      κ * N + K * (4 * Δ) * (if 2 ≤ dp p S then (dp p S : ℝ) else 0) := by
  have h1 : (∑ b, if E b ∧ Ok b S then wt p κ K b S else 0) ≤
      ∑ b, (if E b then κ else 0) +
        ∑ b : Bd V, if G.Adj b.1.1 b.1.2 ∧ Heavy p b S then (if 2 ≤ dp p S then K else 0) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    unfold wt
    by_cases c0 : E b
    · have c1 := hE b c0
      by_cases c2 : Ok b S <;> by_cases c3 : Heavy p b S <;> by_cases c4 : 2 ≤ dp p S <;>
        simp [c0, c1, c2, c3, c4] <;> linarith
    · have : ¬(E b ∧ Ok b S) := fun h => c0 h.1
      rw [ite_eq_right this, ite_eq_right c0, zero_add]
      split_ifs <;> first | exact hK | exact le_rfl
  refine h1.trans (add_le_add ?_ ?_)
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hN hκ
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    split_ifs
    · have := mul_le_mul_of_nonneg_right (card_heavy_le (p := p) hG S) hK
      linarith
    · simp

end Region

end HubbardCoexistence.Phys.Pin
