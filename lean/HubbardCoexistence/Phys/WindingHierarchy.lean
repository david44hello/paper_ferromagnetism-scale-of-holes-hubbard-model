-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.WindingBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # The hierarchy of paired marginals -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Doubly occupied site. -/
def Dbl (S : Conf V) (x : V) : Prop := (x, 0) ∈ S ∧ (x, 1) ∈ S

/-- Empty site. -/
def Emp (S : Conf V) (x : V) : Prop := (x, 0) ∉ S ∧ (x, 1) ∉ S

/-- Singly occupied site. -/
def Sgl (S : Conf V) (x : V) : Prop := ¬IsDefect S x

instance (S : Conf V) : DecidablePred (Dbl S) := fun x => by unfold Dbl; infer_instance
instance (S : Conf V) : DecidablePred (Emp S) := fun x => by unfold Emp; infer_instance
instance (S : Conf V) : DecidablePred (Sgl S) := fun x => by unfold Sgl; infer_instance

/-- Sites of a set of designated pairs `(doublon, vacancy)`. -/
def pairSites (A : Finset (V × V)) : Finset V := A.image Prod.fst ∪ A.image Prod.snd

/-- `Y` is a set of `h` marks and `A` a partial matching of doublons to unmarked vacancies of `S`. -/
def Compat (h : ℕ) (A : Finset (V × V)) (Y : Finset V) (S : Conf V) : Prop :=
  TagValid h (Y, S) ∧ (∀ p ∈ A, Dbl S p.1 ∧ Emp S p.2 ∧ p.2 ∉ Y) ∧
    ∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 ∨ p.2 = q.2 → p = q

/-- Everything that one electron hop from `(b, σ)` to `(a, σ)`, ending in `S'`, feeds into the marginal
at `(A, Y, S')`. The configuration before the hop is `S = hopTo (b, σ) (a, σ) S'`. In order: hops of the
unmarked background, a mark move, a move of a designated vacancy, a move of a designated doublon,
creation of a designated pair, and, when a doublon at `b` and a vacancy at `a` annihilate, the joining
of two designated pairs and the replacement of a killed mark by the partner of its killer. -/
def feed (Ψ : Finset (V × V) → Finset V → Conf V → ℝ) (A : Finset (V × V)) (Y : Finset V)
    (S' : Conf V) (a b : V) (σ : Fin 2) : ℝ :=
  let S := hopTo (b, σ) (a, σ) S'
  (if a ∉ pairSites A ∧ b ∉ pairSites A ∧ b ∉ Y then Ψ A Y S else 0) +
  (if b ∈ Y ∧ Sgl S' a then Ψ A (insert a (Y.erase b)) S else 0) +
  (∑ p ∈ A, if p.2 = b ∧ Sgl S' a then Ψ (insert (p.1, a) (A.erase p)) Y S else 0) +
  (∑ p ∈ A, if p.1 = a ∧ Sgl S' b then Ψ (insert (b, p.2) (A.erase p)) Y S else 0) +
  (if (a, b) ∈ A then Ψ (A.erase (a, b)) Y S else 0) +
  (if Sgl S' a ∧ Sgl S' b then
    (∑ p ∈ A, Ψ (insert (p.1, a) (insert (b, p.2) (A.erase p))) Y S) +
      ∑ x ∈ Y, Ψ (insert (b, x) A) (insert a (Y.erase x)) S
   else 0)

namespace WindingHierarchy

/-! ### The status of the sites before and after a hop -/

omit [Fintype V] [DecidableEq V] in
lemma dbl_iff (S : Conf V) (x : V) (σ : Fin 2) :
    Dbl S x ↔ (x, σ) ∈ S ∧ (x, 1 - σ) ∈ S := by
  unfold Dbl; fin_cases σ <;> simp [and_comm]

omit [Fintype V] [DecidableEq V] in
lemma emp_iff (S : Conf V) (x : V) (σ : Fin 2) :
    Emp S x ↔ (x, σ) ∉ S ∧ (x, 1 - σ) ∉ S := by
  unfold Emp; fin_cases σ <;> simp [and_comm]

omit [Fintype V] [DecidableEq V] in
lemma sgl_iff (S : Conf V) (x : V) : Sgl S x ↔ ¬Dbl S x ∧ ¬Emp S x := by
  unfold Sgl IsDefect Dbl Emp; tauto

omit [Fintype V] [DecidableEq V] in
lemma not_dbl_and_emp (S : Conf V) (x : V) : ¬(Dbl S x ∧ Emp S x) := by
  unfold Dbl Emp; tauto

/-- Doubly occupied and empty sites before (`D`, `E`) and after (`D'`, `E'`) an electron hop from
`b` to `a`. -/
structure HopStatus (D E D' E' : V → Prop) (a b : V) : Prop where
  ne : a ≠ b
  dis : ∀ y, D y → ¬E y
  dis' : ∀ y, D' y → ¬E' y
  dbl : ∀ y, y ≠ a → y ≠ b → (D' y ↔ D y)
  emp : ∀ y, y ≠ a → y ≠ b → (E' y ↔ E y)
  ea' : ¬E' a
  db' : ¬D' b
  da : ¬D a
  eb : ¬E b
  da' : D' a ↔ ¬E a
  eb' : E' b ↔ ¬D b

omit [Fintype V] in
lemma hopStatus {S : Conf V} {a b : V} {σ : Fin 2} (hab : a ≠ b) (hb : (b, σ) ∈ S)
    (ha : (a, σ) ∉ S) :
    HopStatus (Dbl S) (Emp S) (Dbl (hopTo (a, σ) (b, σ) S)) (Emp (hopTo (a, σ) (b, σ) S)) a b := by
  have hm : ∀ y τ, (y, τ) ∈ hopTo (a, σ) (b, σ) S ↔
      (y = a ∧ τ = σ) ∨ (¬(y = b ∧ τ = σ) ∧ (y, τ) ∈ S) := by
    intro y τ; simp [hopTo]
  have h1 : 1 - σ ≠ σ := by fin_cases σ <;> simp
  constructor
  · exact hab
  · intro y h h'; exact not_dbl_and_emp _ _ ⟨h, h'⟩
  · intro y h h'; exact not_dbl_and_emp _ _ ⟨h, h'⟩
  all_goals (try intro y hya hyb); simp only [dbl_iff _ _ σ, emp_iff _ _ σ, hm]; grind

section HopTo

variable {ι : Type*} [DecidableEq ι] {a b : ι} {S : Finset ι}

lemma hopTo_hopTo (hb : b ∈ S) (ha : a ∉ S) : hopTo b a (hopTo a b S) = S := by
  ext c; simp only [hopTo]; grind

lemma mem_hopTo_self : a ∈ hopTo a b S := by simp [hopTo]

lemma notMem_hopTo (hab : a ≠ b) : b ∉ hopTo a b S := by simp [hopTo, hab.symm]

lemma card_hopTo (hb : b ∈ S) (ha : a ∉ S) : (hopTo a b S).card = S.card := by
  unfold hopTo
  rw [Finset.card_insert_of_notMem (by simp [ha]), Finset.card_erase_of_mem hb]
  have := Finset.card_pos.mpr ⟨b, hb⟩
  omega

lemma hopAmp_symm (s : SignRule ι) (ha : a ∉ S) :
    hopAmp s b a (hopTo a b S) = hopAmp s a b S := by
  unfold hopAmp hopTo
  rw [Finset.erase_insert (by simp [ha])]
  exact Finset.prod_congr rfl fun k _ => mul_comm _ _

end HopTo

omit [Fintype V] [DecidableEq V] in
lemma tagValid_iff (h : ℕ) (Y : Finset V) (S : Conf V) :
    TagValid h (Y, S) ↔ Y.card = h ∧ ∀ x ∈ Y, Emp S x := by
  unfold TagValid Emp
  simp [Fin.forall_fin_two]

omit [Fintype V] in
lemma swap_eq (a b y : V) :
    Equiv.swap a b y = if y = a then b else if y = b then a else y := Equiv.swap_apply_def a b y

/-! ### Lift of a hop to marks and complete pairings -/

/-- The marks after a hop from `b` to `a`. When a doublon and a mark annihilate, the mark goes to the
partner of the doublon. -/
def updY (a b : V) (Y : Finset V) (π : Finset (V × V)) (S : Conf V) : Finset V :=
  if Emp S a ∧ Dbl S b then Finset.univ.filter fun y => y ≠ a ∧ (y ∈ Y ∨ (a ∈ Y ∧ (b, y) ∈ π))
  else if ¬Emp S a ∧ ¬Dbl S b then Y
  else Finset.univ.filter fun y => Equiv.swap a b y ∈ Y

/-- The pairing after a hop from `b` to `a`. When a doublon annihilates with the partner of another
doublon, the two survivors are paired. -/
def updP (a b : V) (π : Finset (V × V)) (S : Conf V) : Finset (V × V) :=
  if Emp S a ∧ Dbl S b then Finset.univ.filter fun p =>
    p.1 ≠ b ∧ p.2 ≠ a ∧ (p ∈ π ∨ ((p.1, a) ∈ π ∧ (b, p.2) ∈ π))
  else if ¬Emp S a ∧ ¬Dbl S b then insert (a, b) π
  else Finset.univ.filter fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2) ∈ π

/-- Complete data: all doublons are paired with all unmarked vacancies. -/
def Full (h : ℕ) (Y : Finset V) (π : Finset (V × V)) (S : Conf V) : Prop :=
  S.card = Fintype.card V - h ∧ Compat h π Y S ∧ (∀ z, Dbl S z → ∃ x, (z, x) ∈ π) ∧
    ∀ x, Emp S x → x ∉ Y → ∃ z, (z, x) ∈ π

lemma card_updY {h : ℕ} {Y : Finset V} {π : Finset (V × V)} {S : Conf V} {a b : V}
    (hf : Full h Y π S) : (updY a b Y π S).card = h := by
  obtain ⟨_, ⟨hT, hc, hu⟩, hD, hE⟩ := hf
  rw [tagValid_iff] at hT
  obtain ⟨hY, hYE⟩ := hT
  unfold updY
  split_ifs with h1 h2
  · obtain ⟨x, hx⟩ := hD b h1.2
    by_cases ha : a ∈ Y
    · have : (Finset.univ.filter fun y => y ≠ a ∧ (y ∈ Y ∨ (a ∈ Y ∧ (b, y) ∈ π))) =
          insert x (Y.erase a) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; grind
      rw [this, Finset.card_insert_of_notMem (by grind), Finset.card_erase_of_mem ha]
      have := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    · have : (Finset.univ.filter fun y => y ≠ a ∧ (y ∈ Y ∨ (a ∈ Y ∧ (b, y) ∈ π))) = Y := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; grind
      rw [this, hY]
  · exact hY
  · rw [← hY]
    refine Finset.card_bij (fun y _ => Equiv.swap a b y) (by simp) (by simp) ?_
    intro y hy; exact ⟨Equiv.swap a b y, by simpa using hy, by simp⟩

lemma full_upd {h : ℕ} {Y : Finset V} {π : Finset (V × V)} {S : Conf V} {a b : V} {σ : Fin 2}
    (hab : a ≠ b) (hb : (b, σ) ∈ S) (ha : (a, σ) ∉ S) (hf : Full h Y π S) :
    Full h (updY a b Y π S) (updP a b π S) (hopTo (a, σ) (b, σ) S) := by
  have hs := hopStatus hab hb ha
  have hcard := card_updY (a := a) (b := b) hf
  refine ⟨by rw [card_hopTo hb ha]; exact hf.1, ?_⟩
  obtain ⟨_, ⟨hT, hc, hu⟩, hD, hE⟩ := hf
  rw [tagValid_iff] at hT
  obtain ⟨hY, hYE⟩ := hT
  have hsw := swap_eq a b
  unfold Compat
  rw [tagValid_iff]
  generalize hopTo (a, σ) (b, σ) S = S' at *
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  replace h4 : ∀ y, y = a ∨ y = b ∨ (Dbl S' y ↔ Dbl S y) := fun y => by have := h4 y; tauto
  replace h5 : ∀ y, y = a ∨ y = b ∨ (Emp S' y ↔ Emp S y) := fun y => by have := h5 y; tauto
  have hD₂ : ∀ z, Dbl S z → ∃ x, (z, Equiv.swap a b x) ∈ π := fun z hz => by
    obtain ⟨x, hx⟩ := hD z hz; exact ⟨Equiv.swap a b x, by simpa using hx⟩
  have hE₂ : ∀ x, Emp S x → x ∉ Y → ∃ z, (Equiv.swap a b z, x) ∈ π := fun x hx hxY => by
    obtain ⟨z, hz⟩ := hE x hx hxY; exact ⟨Equiv.swap a b z, by simpa using hz⟩
  refine ⟨⟨⟨hcard, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  all_goals
    clear hcard hY hb ha
    by_cases hEa : Emp S a <;> by_cases hDb : Dbl S b <;>
      simp only [updY, updP, hEa, hDb, and_self, not_true, not_false_eq_true, and_false,
        and_true, ite_true, ite_false, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, iff_true, iff_false] at h10 h11 ⊢ <;>
      first
      | grind (splits := 30)
      | (intro z hz
         by_cases hza : z = a
         · exact ⟨b, Or.inl (by rw [hza])⟩
         · obtain ⟨x, hx⟩ := hD z (by grind)
           exact ⟨x, Or.inr hx⟩)
      | (intro x hx hxY
         by_cases hxb : x = b
         · exact ⟨a, Or.inl (by rw [hxb])⟩
         · obtain ⟨z, hz⟩ := hE x (by grind) hxY
           exact ⟨z, Or.inr hz⟩)

/-! ### The ground state equation -/

/-- Matrix elements of the Hubbard matrix are symmetric. -/
lemma hubMat_symm (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (S' S : Conf V) : hubMat s G U S' S = hubMat s G U S S' := by
  unfold hubMat
  congr 1
  · by_cases h : S' = S
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
    · obtain ⟨h1, h2, h3, rfl⟩ := h
      have hne : (x, σ) ≠ (y, σ) := by simpa using h1.ne
      rw [ite_eq_left ⟨h1, h2, h3, rfl⟩, ite_eq_left ⟨h1.symm, mem_hopTo_self, notMem_hopTo hne,
        (hopTo_hopTo h2 h3).symm⟩, hopAmp_symm s h3]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨h1, h2, h3, rfl⟩
      exact h ⟨h1.symm, mem_hopTo_self, notMem_hopTo (by simpa using h1.ne),
        (hopTo_hopTo h2 h3).symm⟩

/-- The ground state equation, with the hops read from the configuration they start in. -/
lemma exists_ground (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (h : ℕ) : ∃ ψ : Conf V → ℝ, (∃ S, S.card = Fintype.card V - h ∧ ψ S ≠ 0) ∧
      ∀ S, S.card = Fintype.card V - h →
        U / 2 * defects S * ψ S - ∑ a : V, ∑ b : V, ∑ σ : Fin 2,
            (if G.Adj a b ∧ (b, σ) ∈ S ∧ (a, σ) ∉ S then
              hopAmp s (a, σ) (b, σ) S * ψ (hopTo (a, σ) (b, σ) S) else 0) =
          bot (hubMat s G U) (fun S => S.card = Fintype.card V - h) * ψ S := by
  obtain ⟨S₀, -, hS₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Conf V))
    (n := Fintype.card V - h) (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨ψ, h1, h2, h3⟩ := exists_minimizer (hubMat s G U)
    (P := fun S => S.card = Fintype.card V - h) ⟨S₀, hS₀⟩
  refine ⟨ψ, ?_, fun S hS => ?_⟩
  · by_contra hcon
    push Not at hcon
    have : ψ = 0 := by
      funext S
      by_cases hS : S.card = Fintype.card V - h
      · exact hcon S hS
      · exact h1 S hS
    rw [nsq_eq_zero.mpr this] at h2
    exact zero_ne_one h2
  · rw [← minimizer_eigen (hubMat_symm s G U) h1 h2 h3 S hS]
    simp_rw [hubMat_symm s G U S]
    unfold hubMat
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul]
    congr 1
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hc : G.Adj a b ∧ (b, σ) ∈ S ∧ (a, σ) ∉ S
    · rw [ite_eq_left hc, Finset.sum_eq_single (hopTo (a, σ) (b, σ) S)]
      · rw [ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, rfl⟩]
      · intro T _ hT; rw [ite_eq_right fun h => hT h.2.2.2, zero_mul]
      · simp
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩, zero_mul]

/-- A configuration in the sector carries complete data. -/
lemma exists_full {h : ℕ} (hh : h ≤ Fintype.card V) {S : Conf V}
    (hS : S.card = Fintype.card V - h) : ∃ Y π, Full h Y π S := by
  classical
  set DD := Finset.univ.filter fun x => Dbl S x with hDD
  set EE := Finset.univ.filter fun x => Emp S x with hEE
  have hcount : EE.card = DD.card + h := by
    have h1 : S.card = ∑ x : V, ∑ σ : Fin 2, if (x, σ) ∈ S then 1 else 0 := by
      rw [← Fintype.sum_prod_type (f := fun p => if p ∈ S then 1 else 0)]; simp
    have h2 : DD.card = ∑ x : V, if Dbl S x then 1 else 0 := Finset.card_filter _ _
    have h3 : EE.card = ∑ x : V, if Emp S x then 1 else 0 := Finset.card_filter _ _
    have h4 : Fintype.card V = ∑ _x : V, 1 := by simp
    have h5 : S.card + EE.card = Fintype.card V + DD.card := by
      rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fin.sum_univ_two]
      unfold Dbl Emp
      by_cases hx : (x, (0 : Fin 2)) ∈ S <;> by_cases hy : (x, (1 : Fin 2)) ∈ S <;> simp [hx, hy]
    omega
  obtain ⟨Y, hYE, hY⟩ := Finset.exists_subset_card_eq (s := EE) (n := h) (by omega)
  have hc : DD.card = (EE \ Y).card := by
    rw [Finset.card_sdiff_of_subset hYE]; omega
  obtain e := Finset.equivOfCardEq hc
  refine ⟨Y, Finset.univ.image fun z : DD => (z.1, (e z).1), hS, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [tagValid_iff]
    exact ⟨hY, fun x hx => (Finset.mem_filter.mp (hYE hx)).2⟩
  · intro p hp
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
    have h1 := z.2
    have h2 := (e z).2
    rw [Finset.mem_sdiff] at h2
    exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2.1).2, h2.2⟩
  · intro p hp q hq hpq
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
    have : z = w := by
      rcases hpq with h1 | h1
      · exact Subtype.ext h1
      · exact e.injective (Subtype.ext h1)
    rw [this]
  · intro z hz
    exact ⟨_, Finset.mem_image.mpr ⟨⟨z, by simp [hDD, hz]⟩, Finset.mem_univ _, rfl⟩⟩
  · intro x hx hxY
    refine ⟨(e.symm ⟨x, by simp [hEE, hx, hxY]⟩).1, Finset.mem_image.mpr
      ⟨e.symm ⟨x, by simp [hEE, hx, hxY]⟩, Finset.mem_univ _, by simp⟩⟩

/-! ### The lifted eigenvector -/

/-- The lift of a hop, as a map of complete data. -/
def lift (a b : V) (σ : Fin 2) (c : Finset V × Finset (V × V) × Conf V) :
    Finset V × Finset (V × V) × Conf V :=
  (updY a b c.1 c.2.1 c.2.2, updP a b c.2.1 c.2.2, hopTo (a, σ) (b, σ) c.2.2)

/-- The ground energy is an eigenvalue of the lifted matrix. -/
lemma exists_lifted (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (h : ℕ) (hh : h ≤ Fintype.card V) :
    ∃ F : Finset V × Finset (V × V) × Conf V → ℝ,
      (∀ c, ¬Full h c.1 c.2.1 c.2.2 → F c = 0) ∧ (∃ c, F c ≠ 0) ∧
      ∀ c', bot (hubMat s G U) (fun S => S.card = Fintype.card V - h) * F c' =
        U / 2 * defects c'.2.2 * F c' - ∑ a : V, ∑ b : V, ∑ σ : Fin 2, ∑ c,
          if G.Adj a b ∧ (b, σ) ∈ c.2.2 ∧ (a, σ) ∉ c.2.2 ∧ lift a b σ c = c' then
            hopAmp s (a, σ) (b, σ) c.2.2 * F c else 0 := by
  classical
  set E := bot (hubMat s G U) (fun S => S.card = Fintype.card V - h)
  obtain ⟨ψ, ⟨S₀, hS₀, hψ₀⟩, hψ⟩ := exists_ground s G U h
  let FL : Finset V × Finset (V × V) × Conf V → Prop := fun c => Full h c.1 c.2.1 c.2.2
  have hlift : ∀ a b σ c, FL c → G.Adj a b → (b, σ) ∈ c.2.2 → (a, σ) ∉ c.2.2 → FL (lift a b σ c) :=
    fun a b σ c hc h1 h2 h3 => full_upd h1.ne h2 h3 hc
  let N : Matrix (Finset V × Finset (V × V) × Conf V) (Finset V × Finset (V × V) × Conf V) ℝ :=
    fun c' c => if FL c then
      (if c' = c then U / 2 * defects c.2.2 - E else 0) - ∑ a : V, ∑ b : V, ∑ σ : Fin 2,
        (if G.Adj a b ∧ (b, σ) ∈ c.2.2 ∧ (a, σ) ∉ c.2.2 ∧ lift a b σ c = c' then
          hopAmp s (a, σ) (b, σ) c.2.2 else 0)
      else if c' = c then 1 else 0
  have hN : ∃ F, F ≠ 0 ∧ Matrix.mulVec N F = 0 := by
    rw [Matrix.exists_mulVec_eq_zero_iff, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun c => if FL c then ψ c.2.2 else 0, ?_, ?_⟩
    · obtain ⟨Y, π, hf⟩ := exists_full hh hS₀
      intro h0
      have := congrFun h0 (Y, π, S₀)
      rw [ite_eq_left (show FL (Y, π, S₀) from hf)] at this
      exact hψ₀ this
    · funext c
      rw [Matrix.vecMul, dotProduct]
      by_cases hc : FL c
      · simp only [N, hc, ite_true, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, Finset.mul_sum, Pi.zero_apply]
        rw [sub_eq_zero]
        have hg := hψ c.2.2 hc.1
        have : ψ c.2.2 * (U / 2 * defects c.2.2) - ψ c.2.2 * E = ∑ a : V, ∑ b : V, ∑ σ : Fin 2,
            (if G.Adj a b ∧ (b, σ) ∈ c.2.2 ∧ (a, σ) ∉ c.2.2 then
              hopAmp s (a, σ) (b, σ) c.2.2 * ψ (hopTo (a, σ) (b, σ) c.2.2) else 0) := by
          linear_combination hg
        rw [this]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hcond : G.Adj a b ∧ (b, σ) ∈ c.2.2 ∧ (a, σ) ∉ c.2.2
        · rw [ite_eq_left hcond, Finset.sum_eq_single (lift a b σ c)]
          · rw [ite_eq_left ⟨hcond.1, hcond.2.1, hcond.2.2, rfl⟩,
              ite_eq_left (hlift a b σ c hc hcond.1 hcond.2.1 hcond.2.2), mul_comm]
            rfl
          · intro c' _ hne; exact ite_eq_right fun hh => hne hh.2.2.2.symm
          · simp
        · rw [ite_eq_right hcond]
          exact Finset.sum_eq_zero fun c' _ =>
            ite_eq_right fun hh => hcond ⟨hh.1, hh.2.1, hh.2.2.1⟩
      · simp [N, hc]
  obtain ⟨F, hF0, hF⟩ := hN
  have hF' : ∀ c', ∑ c, N c' c * F c = 0 := fun c' => congrFun hF c'
  have hoff : ∀ c', ¬FL c' → ∀ a b σ c, FL c →
      ¬(G.Adj a b ∧ (b, σ) ∈ c.2.2 ∧ (a, σ) ∉ c.2.2 ∧ lift a b σ c = c') := by
    rintro c' hc' a b σ c hc ⟨h1, h2, h3, rfl⟩
    exact hc' (hlift a b σ c hc h1 h2 h3)
  have hsupp : ∀ c, ¬FL c → F c = 0 := by
    intro c' hc'
    have := hF' c'
    rw [Finset.sum_eq_single c'] at this
    · simpa [N, hc'] using this
    · intro c _ hne
      by_cases hc : FL c
      · simp only [N, hc, ite_true, hne.symm, ite_false, hoff c' hc' _ _ _ c hc,
          Finset.sum_const_zero, sub_zero, zero_mul]
      · simp only [N, hc, ite_false, hne.symm, zero_mul]
    · simp
  refine ⟨F, hsupp, ?_, fun c' => ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hF0 (funext hcon)
  · by_cases hc' : FL c'
    · have h1 : ∑ c, N c' c * F c = (U / 2 * defects c'.2.2 - E) * F c' -
          ∑ c, ∑ a : V, ∑ b : V, ∑ σ : Fin 2,
            (if G.Adj a b ∧ (b, σ) ∈ c.2.2 ∧ (a, σ) ∉ c.2.2 ∧ lift a b σ c = c' then
              hopAmp s (a, σ) (b, σ) c.2.2 * F c else 0) := by
        have : (U / 2 * defects c'.2.2 - E) * F c' =
            ∑ c, if c' = c then (U / 2 * defects c.2.2 - E) * F c else 0 := by simp
        rw [this, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : FL c
        · simp only [N, hc, ite_true, sub_mul, ite_mul, zero_mul, Finset.sum_mul]
        · simp [hsupp c hc]
      rw [hF' c'] at h1
      have h2 : (∑ c, ∑ a : V, ∑ b : V, ∑ σ : Fin 2,
            (if G.Adj a b ∧ (b, σ) ∈ c.2.2 ∧ (a, σ) ∉ c.2.2 ∧ lift a b σ c = c' then
              hopAmp s (a, σ) (b, σ) c.2.2 * F c else 0)) = ∑ a : V, ∑ b : V, ∑ σ : Fin 2, ∑ c,
            (if G.Adj a b ∧ (b, σ) ∈ c.2.2 ∧ (a, σ) ∉ c.2.2 ∧ lift a b σ c = c' then
              hopAmp s (a, σ) (b, σ) c.2.2 * F c else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
      rw [h2] at h1
      linear_combination h1
    · rw [hsupp c' hc', mul_zero, mul_zero, zero_sub, eq_comm, neg_eq_zero]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : FL c
      · exact ite_eq_right (hoff c' hc' a b σ c hc)
      · simp [hsupp c hc]

/-! ### Marginals: `feed` is linear, and on one complete datum it is the lift of the hop -/

/-- Indicator family of one complete datum. -/
def ind (Y₀ : Finset V) (π : Finset (V × V)) (S₀ : Conf V) (A : Finset (V × V)) (Y : Finset V)
    (S : Conf V) : ℝ := if A ⊆ π ∧ Y = Y₀ ∧ S = S₀ then 1 else 0

omit [Fintype V] in
lemma feed_sum {κ : Type*} (t : Finset κ) (f : κ → ℝ)
    (Φ : κ → Finset (V × V) → Finset V → Conf V → ℝ) (A : Finset (V × V)) (Y : Finset V)
    (S' : Conf V) (a b : V) (σ : Fin 2) :
    feed (fun A Y S => ∑ c ∈ t, f c * Φ c A Y S) A Y S' a b σ =
      ∑ c ∈ t, f c * feed (Φ c) A Y S' a b σ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [feed]
  | insert c t hc ih =>
    rw [Finset.sum_insert hc, ← ih]
    simp only [feed, Finset.sum_insert hc]
    simp only [← Finset.sum_filter, ite_add_zero, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
      mul_ite, mul_zero]
    ring

lemma sum_ind_unique {κ : Type*} [DecidableEq κ] (t : Finset κ) (P : κ → Prop) [DecidablePred P]
    (c₀ : κ) (h : ∀ c ∈ t, P c → c = c₀) :
    (∑ c ∈ t, if P c then (1 : ℝ) else 0) = if c₀ ∈ t ∧ P c₀ then 1 else 0 := by
  by_cases h0 : c₀ ∈ t ∧ P c₀
  · rw [ite_eq_left h0, Finset.sum_eq_single c₀, ite_eq_left h0.2]
    · intro c hc hne; exact ite_eq_right fun hP => hne (h c hc hP)
    · intro h1; exact absurd h0.1 h1
  · rw [ite_eq_right h0]
    refine Finset.sum_eq_zero fun c hc => ite_eq_right fun hP => h0 ?_
    obtain rfl := h c hc hP
    exact ⟨hc, hP⟩

lemma sum_ind_zero {κ : Type*} (t : Finset κ) (P : κ → Prop) [DecidablePred P]
    (h : ∀ c ∈ t, ¬P c) : (∑ c ∈ t, if P c then (1 : ℝ) else 0) = 0 :=
  Finset.sum_eq_zero fun c hc => ite_eq_right (h c hc)

omit [Fintype V] in
lemma ind_self (Y₀ : Finset V) (π : Finset (V × V)) (S₀ : Conf V) (A : Finset (V × V))
    (Y : Finset V) :
    ind Y₀ π S₀ A Y S₀ = if A ⊆ π ∧ Y = Y₀ then 1 else 0 := by
  unfold ind; simp

/-- The hop feeds a complete datum into the marginal exactly when its lift contributes to it. -/
lemma feed_ind {h : ℕ} {Y Y' : Finset V} {π A : Finset (V × V)} {S : Conf V} {a b : V} {σ : Fin 2}
    (hab : a ≠ b) (hb : (b, σ) ∈ S) (ha : (a, σ) ∉ S) (hf : Full h Y π S)
    (hc : Compat h A Y' (hopTo (a, σ) (b, σ) S)) :
    feed (ind Y π S) A Y' (hopTo (a, σ) (b, σ) S) a b σ =
      if A ⊆ updP a b π S ∧ Y' = updY a b Y π S then 1 else 0 := by
  have hs := hopStatus hab hb ha
  obtain ⟨_, ⟨hT, hm, hu⟩, hD, hE⟩ := hf
  obtain ⟨hT', hm', hu'⟩ := hc
  rw [tagValid_iff] at hT hT'
  obtain ⟨-, hYE⟩ := hT
  obtain ⟨-, hYE'⟩ := hT'
  have hsw := swap_eq a b
  have hpa : ∀ v, v ∈ pairSites A ↔ ∃ p ∈ A, p.1 = v ∨ p.2 = v := by
    intro v; simp only [pairSites, Finset.mem_union, Finset.mem_image]; grind
  unfold feed
  simp only [hopTo_hopTo hb ha, ind_self, sgl_iff]
  generalize hopTo (a, σ) (b, σ) S = S' at *
  clear hb ha
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  replace h4 : ∀ y, y = a ∨ y = b ∨ (Dbl S' y ↔ Dbl S y) := fun y => by have := h4 y; tauto
  replace h5 : ∀ y, y = a ∨ y = b ∨ (Emp S' y ↔ Emp S y) := fun y => by have := h5 y; tauto
  have ha0 : ∀ p ∈ π, p.1 ≠ a ∧ p.2 ≠ b := by grind
  have hab' := h1.symm
  have hite : ∀ {P Q : Prop} [Decidable P] [Decidable Q], (P ↔ Q) →
      (if P then (1 : ℝ) else 0) = if Q then 1 else 0 := by
    intro P Q _ _ h; simp only [h]
  have hpA : ∀ v, v ∉ pairSites A ↔ ∀ p ∈ A, p.1 ≠ v ∧ p.2 ≠ v := by
    intro v; rw [hpa]; grind
  have hmv : (A ⊆ (Finset.univ.filter fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2) ∈ π) ∧
      Y' = Finset.univ.filter fun y => Equiv.swap a b y ∈ Y) ↔
      (∀ p ∈ A, (Equiv.swap a b p.1, Equiv.swap a b p.2) ∈ π) ∧
        ∀ v, v ∈ Y ↔ Equiv.swap a b v ∈ Y' := by
    refine and_congr (by simp [Finset.subset_iff]) ⟨fun h v => by simp [h], fun h => ?_⟩
    ext v; simp [h]
  by_cases hEa : Emp S a <;> by_cases hDb : Dbl S b <;>
    simp only [updY, updP, hEa, hDb, and_self, not_true, not_false_eq_true, and_false,
        and_true, ite_true, ite_false, iff_true, iff_false, h6, h7, true_and, ← ite_and] at h10 h11 ⊢
  · -- annihilation
    have hA : ∀ p ∈ A, p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b := by grind
    have hbY : b ∉ Y' := fun h => h11 (hYE' b h)
    have haY : a ∉ Y' := fun h => h6 (hYE' a h)
    have hpa1 : a ∉ pairSites A := by rw [hpA]; grind
    have hpb1 : b ∉ pairSites A := by rw [hpA]; grind
    have hab1 : (a, b) ∉ A := fun h => (hA _ h).1 rfl
    obtain ⟨x₀, hx₀⟩ := hD b hDb
    simp only [hpa1, hpb1, hbY, h10, h11, hab1, not_false_eq_true, true_and, false_and, and_true,
      ite_true, ite_false, add_zero]
    rw [sum_ind_zero A _ (by grind), sum_ind_zero A _ (by grind), add_zero, add_zero]
    have hbu : ∀ v, (b, v) ∈ π ↔ v = x₀ := fun v =>
      ⟨fun hv => congrArg Prod.snd (hu _ hv _ hx₀ (Or.inl rfl)), fun hv => hv ▸ hx₀⟩
    by_cases haYY : a ∈ Y
    · have hna : ∀ z, (z, a) ∉ π := fun z hz => (hm _ hz).2.2 haYY
      have hx₀Y : x₀ ∉ Y := (hm _ hx₀).2.2
      have hx₀a : x₀ ≠ a := fun hx => hx₀Y (hx ▸ haYY)
      have hne : Y' ≠ Y := fun hh => haY (hh ▸ haYY)
      simp only [hne, and_false, ite_false, Finset.sum_const_zero, zero_add]
      rw [sum_ind_unique Y' _ x₀ (by
        rintro x - ⟨hh, -⟩; exact (hbu x).1 (hh (Finset.mem_insert_self _ _)))]
      refine hite ?_
      simp only [Finset.subset_iff, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase, hbu, hna, haYY, false_and, or_false]
      clear hsw hpa hpA hD hE hite h2 h3 h4 h5 hm hm' hu hu' hYE hYE' hna ha0
      constructor
      · rintro ⟨k1, k2, k3⟩
        exact ⟨fun p hp => ⟨(hA p hp).2.1, (hA p hp).2.2.1, k2 (Or.inr hp)⟩, by grind⟩
      · rintro ⟨k1, k2⟩; exact ⟨by grind, by grind, by grind⟩
    · obtain ⟨z₀, hz₀⟩ := hE a hEa haYY
      have hau : ∀ z, (z, a) ∈ π ↔ z = z₀ := fun z =>
        ⟨fun hz => congrArg Prod.fst (hu _ hz _ hz₀ (Or.inr rfl)), fun hz => hz ▸ hz₀⟩
      rw [sum_ind_zero Y' _ (by
          rintro x - ⟨-, hh⟩; exact haYY (hh ▸ Finset.mem_insert_self _ _)), add_zero,
        sum_ind_unique A _ (z₀, x₀) (by
          rintro p - ⟨hh, -⟩
          exact Prod.ext ((hau p.1).1 (hh (Finset.mem_insert_self _ _)))
            ((hbu p.2).1 (hh (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))]
      have hYY : (Finset.univ.filter fun y => y ≠ a ∧ (y ∈ Y ∨ a ∈ Y ∧ (b, y) ∈ π)) = Y := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, haYY, false_and, or_false]
        exact ⟨fun hy => hy.2, fun hy => ⟨fun hya => haYY (hya ▸ hy), hy⟩⟩
      rw [hYY]
      by_cases hY : Y' = Y
      swap
      · simp [hY]
      have hxz : (z₀, x₀) ∈ π → z₀ = b := fun hz =>
        congrArg Prod.fst (hu _ hz _ hx₀ (Or.inr rfl))
      simp only [hY, and_true, hau, hbu]
      by_cases hp : (z₀, x₀) ∈ A
      · have hb0 : z₀ ≠ b := (hA _ hp).2.1
        rw [ite_eq_right fun hh => hb0 (hxz (hh hp)), zero_add]
        refine hite ?_
        simp only [hp, true_and, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro k p hpA
          refine ⟨(hA p hpA).2.1, (hA p hpA).2.2.1, ?_⟩
          by_cases hpp : p = (z₀, x₀)
          · exact Or.inr (by rw [hpp]; exact ⟨rfl, rfl⟩)
          · exact Or.inl (k (Or.inr (Or.inr ⟨hpp, hpA⟩)))
        · rintro k p (rfl | rfl | ⟨hpp, hpA⟩)
          · exact hz₀
          · exact hx₀
          · rcases (k hpA).2.2 with h | h
            · exact h
            · exact absurd (Prod.ext h.1 h.2) hpp
      · simp only [hp, false_and, ite_false, add_zero]
        refine hite ?_
        simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro k p hpA
          exact ⟨(hA p hpA).2.1, (hA p hpA).2.2.1, Or.inl (k hpA)⟩
        · intro k p hpA
          rcases (k hpA).2.2 with h | h
          · exact h
          · exact absurd ((Prod.ext h.1 h.2 : p = (z₀, x₀)) ▸ hpA) hp
  · -- a vacancy moves
    have hA : ∀ p ∈ A, p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a := by grind
    have haY : a ∉ Y' := fun h => h6 (hYE' a h)
    have hpa1 : a ∉ pairSites A := by rw [hpA]; grind
    have hab1 : (a, b) ∉ A := fun h => (hA _ h).1 rfl
    simp only [hpa1, h10, h11, hab1, not_true, not_false_eq_true, true_and, false_and,
      and_false, and_true, ite_false, add_zero, Finset.sum_const_zero]
    by_cases hbY : b ∈ Y'
    · simp only [hbY, not_true, false_and, and_false, true_and, ite_false, zero_add]
      rw [sum_ind_zero A _ (by grind), add_zero]
      refine hite ?_
      rw [hmv, Finset.ext_iff]
      have hs2 : ∀ p ∈ A, (Equiv.swap a b p.1, Equiv.swap a b p.2) = p := fun p hp => by
        have := hA p hp
        have hpb : p.2 ≠ b := fun hh => (hm' p hp).2.2 (hh ▸ hbY)
        rw [Equiv.swap_apply_of_ne_of_ne this.1 this.2.1, Equiv.swap_apply_of_ne_of_ne this.2.2 hpb]
      refine and_congr (forall₂_congr fun p hp => by rw [hs2 p hp]) (forall_congr' fun v => ?_)
      rw [Finset.mem_insert, Finset.mem_erase, hsw]
      by_cases hva : v = a
      · simp [hva, hbY]
      · by_cases hvb : v = b
        · simp [hvb, hab', haY]
        · simp [hva, hvb, iff_comm]
    · by_cases hpb : ∃ z, (z, b) ∈ A
      · obtain ⟨z, hz⟩ := hpb
        have hpb1 : ¬b ∉ pairSites A := by rw [hpA]; grind
        simp only [hpb1, hbY, not_false_eq_true, false_and, ite_false, zero_add]
        rw [sum_ind_unique A _ (z, b) (by grind)]
        refine hite ?_
        rw [hmv, Finset.ext_iff, Finset.insert_subset_iff]
        have hs1 : ∀ p ∈ A, Equiv.swap a b p.1 = p.1 := fun p hp =>
          Equiv.swap_apply_of_ne_of_ne (hA p hp).1 (hA p hp).2.1
        have hs2 : ∀ p ∈ A, p ≠ (z, b) → p.2 ≠ b := fun p hp hne hpb =>
          hne (hu' p hp _ hz (Or.inr hpb))
        have hY : ∀ v, (v ∈ Y' ↔ v ∈ Y) ↔ (v ∈ Y ↔ Equiv.swap a b v ∈ Y') := fun v => by
          rw [hsw]
          by_cases hva : v = a
          · simp [hva, hbY, haY]
          · by_cases hvb : v = b
            · simp [hvb, hab', haY, hbY]
            · simp [hva, hvb, iff_comm]
        rw [← forall_congr' hY]
        constructor
        · rintro ⟨-, -, ⟨k1, k2⟩, k3⟩
          refine ⟨fun p hp => ?_, k3⟩
          rw [hs1 p hp]
          by_cases hpp : p = (z, b)
          · rw [hpp]; simpa using k1
          · rw [Equiv.swap_apply_of_ne_of_ne (hA p hp).2.2 (hs2 p hp hpp)]
            exact k2 (Finset.mem_erase.mpr ⟨hpp, hp⟩)
        · rintro ⟨k, k3⟩
          refine ⟨hz, rfl, ⟨?_, fun p hp => ?_⟩, k3⟩
          · have := k _ hz
            rw [hs1 _ hz] at this
            simpa using this
          · obtain ⟨hpp, hp⟩ := Finset.mem_erase.mp hp
            have := k _ hp
            rwa [hs1 _ hp, Equiv.swap_apply_of_ne_of_ne (hA p hp).2.2 (hs2 p hp hpp)] at this
      · have hpb1 : b ∉ pairSites A := by rw [hpA]; grind
        simp only [hpb1, hbY, not_false_eq_true, true_and, false_and, ite_false, add_zero]
        rw [sum_ind_zero A _ (by grind), add_zero]
        refine hite ?_
        rw [hmv, Finset.ext_iff]
        have hs2 : ∀ p ∈ A, (Equiv.swap a b p.1, Equiv.swap a b p.2) = p := fun p hp => by
          have := hA p hp
          have hpb2 : p.2 ≠ b := ((hpA b).1 hpb1 p hp).2
          rw [Equiv.swap_apply_of_ne_of_ne this.1 this.2.1,
            Equiv.swap_apply_of_ne_of_ne this.2.2 hpb2]
        refine and_congr (forall₂_congr fun p hp => by rw [hs2 p hp]) (forall_congr' fun v => ?_)
        rw [hsw]
        by_cases hva : v = a
        · simp [hva, hbY, haY]
        · by_cases hvb : v = b
          · simp [hvb, hab', haY, hbY]
          · simp [hva, hvb, iff_comm]
  · -- a doublon moves
    have hA : ∀ p ∈ A, p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b := by grind
    have haY : a ∉ Y' := fun h => h6 (hYE' a h)
    have hbY : b ∉ Y' := fun h => h11 (hYE' b h)
    have hab1 : (a, b) ∉ A := fun h => (hA _ h).2.2 rfl
    simp only [hbY, h10, h11, hab1, not_true, not_false_eq_true, false_and, and_false,
      and_true, ite_false, add_zero, Finset.sum_const_zero]
    by_cases hpb : ∃ x, (a, x) ∈ A
    · obtain ⟨x, hx⟩ := hpb
      have hpa1 : ¬a ∉ pairSites A := by rw [hpA]; grind
      simp only [hpa1, false_and, ite_false, zero_add]
      rw [sum_ind_unique A _ (a, x) (by grind)]
      refine hite ?_
      rw [hmv, Finset.ext_iff, Finset.insert_subset_iff]
      have hs1 : ∀ p ∈ A, Equiv.swap a b p.2 = p.2 := fun p hp =>
        Equiv.swap_apply_of_ne_of_ne (hA p hp).2.1 (hA p hp).2.2
      have hs2 : ∀ p ∈ A, p ≠ (a, x) → p.1 ≠ a := fun p hp hne hpb =>
        hne (hu' p hp _ hx (Or.inl hpb))
      have hY : ∀ v, (v ∈ Y' ↔ v ∈ Y) ↔ (v ∈ Y ↔ Equiv.swap a b v ∈ Y') := fun v => by
        rw [hsw]
        by_cases hva : v = a
        · simp [hva, hbY, haY]
        · by_cases hvb : v = b
          · simp [hvb, hab', haY, hbY]
          · simp [hva, hvb, iff_comm]
      rw [← forall_congr' hY]
      constructor
      · rintro ⟨-, -, ⟨k1, k2⟩, k3⟩
        refine ⟨fun p hp => ?_, k3⟩
        rw [hs1 p hp]
        by_cases hpp : p = (a, x)
        · rw [hpp]; simpa using k1
        · rw [Equiv.swap_apply_of_ne_of_ne (hs2 p hp hpp) (hA p hp).1]
          exact k2 (Finset.mem_erase.mpr ⟨hpp, hp⟩)
      · rintro ⟨k, k3⟩
        refine ⟨hx, rfl, ⟨?_, fun p hp => ?_⟩, k3⟩
        · have := k _ hx
          rw [hs1 _ hx] at this
          simpa using this
        · obtain ⟨hpp, hp⟩ := Finset.mem_erase.mp hp
          have := k _ hp
          rwa [hs1 _ hp, Equiv.swap_apply_of_ne_of_ne (hs2 p hp hpp) (hA p hp).1] at this
    · have hpa1 : a ∉ pairSites A := by rw [hpA]; grind
      have hpb1 : b ∉ pairSites A := by rw [hpA]; grind
      simp only [hpa1, hpb1, not_false_eq_true, true_and]
      rw [sum_ind_zero A _ (by grind), add_zero]
      refine hite ?_
      rw [hmv, Finset.ext_iff]
      have hs2 : ∀ p ∈ A, (Equiv.swap a b p.1, Equiv.swap a b p.2) = p := fun p hp => by
        have := hA p hp
        have hpa2 : p.1 ≠ a := ((hpA a).1 hpa1 p hp).1
        rw [Equiv.swap_apply_of_ne_of_ne hpa2 this.1, Equiv.swap_apply_of_ne_of_ne this.2.1 this.2.2]
      refine and_congr (forall₂_congr fun p hp => by rw [hs2 p hp]) (forall_congr' fun v => ?_)
      rw [hsw]
      by_cases hva : v = a
      · simp [hva, hbY, haY]
      · by_cases hvb : v = b
        · simp [hvb, hab', haY, hbY]
        · simp [hva, hvb, iff_comm]
  · -- creation
    have haY : a ∉ Y' := fun h => h6 (hYE' a h)
    simp only [h10, h11, not_true, false_and, and_false, ite_false,
      add_zero, Finset.sum_const_zero]
    by_cases hab1 : (a, b) ∈ A
    · rw [ite_eq_right (by grind), zero_add]
      refine hite ?_
      rw [Finset.subset_insert_iff]
      grind
    · simp only [hab1, false_and, ite_false, add_zero]
      refine hite ?_
      rw [Finset.subset_insert_iff_of_notMem hab1]
      grind

/-- The marginals. -/
def marg (F : Finset V × Finset (V × V) × Conf V → ℝ) (A : Finset (V × V)) (Y : Finset V)
    (S : Conf V) : ℝ := ∑ c, F c * ind c.1 c.2.1 c.2.2 A Y S

/-- One hop, one complete datum: the lift contributes to a marginal exactly through `feed`. -/
lemma transfer (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] {h : ℕ}
    {c : Finset V × Finset (V × V) × Conf V} (hf : Full h c.1 c.2.1 c.2.2) {A : Finset (V × V)}
    {Y : Finset V} {S' : Conf V} (hc : Compat h A Y S') (a b : V) (σ : Fin 2) :
    (if G.Adj a b ∧ (b, σ) ∈ c.2.2 ∧ (a, σ) ∉ c.2.2 then hopAmp s (a, σ) (b, σ) c.2.2 *
        ind (lift a b σ c).1 (lift a b σ c).2.1 (lift a b σ c).2.2 A Y S' else 0) =
      if G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S' then
        hopAmp s (a, σ) (b, σ) (hopTo (b, σ) (a, σ) S') *
          feed (ind c.1 c.2.1 c.2.2) A Y S' a b σ else 0 := by
  obtain ⟨Y₀, π, S⟩ := c
  simp only [lift] at hf ⊢
  by_cases hab : G.Adj a b
  swap
  · simp [hab]
  have hne : (a, σ) ≠ (b, σ) := by simpa using hab.ne
  by_cases hS : (b, σ) ∈ S ∧ (a, σ) ∉ S ∧ S' = hopTo (a, σ) (b, σ) S
  · obtain ⟨hb, ha, rfl⟩ := hS
    rw [ite_eq_left ⟨hab, hb, ha⟩, ite_eq_left ⟨hab, mem_hopTo_self, notMem_hopTo hne⟩,
      feed_ind hab.ne hb ha hf hc, hopTo_hopTo hb ha]
    simp [ind]
  · have hl : (if G.Adj a b ∧ (b, σ) ∈ S ∧ (a, σ) ∉ S then hopAmp s (a, σ) (b, σ) S *
        ind (updY a b Y₀ π S) (updP a b π S) (hopTo (a, σ) (b, σ) S) A Y S' else 0) = 0 := by
      split_ifs with h1
      · rw [ind, ite_eq_right fun hh => hS ⟨h1.2.1, h1.2.2, hh.2.2⟩, mul_zero]
      · rfl
    rw [hl]
    symm
    split_ifs with h1
    · have hT : hopTo (b, σ) (a, σ) S' ≠ S := by
        rintro rfl
        exact hS ⟨mem_hopTo_self, notMem_hopTo hne.symm, (hopTo_hopTo h1.2.1 h1.2.2).symm⟩
      simp [feed, ind, hT]
    · rfl

/-- `exists_hierarchy`, inside the working namespace. -/
theorem hierarchy (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (h : ℕ) (hh : h ≤ Fintype.card V) :
    ∃ Ψ : Finset (V × V) → Finset V → Conf V → ℝ,
      (∀ A Y S, ¬Compat h A Y S → Ψ A Y S = 0) ∧ (∃ A Y S, Ψ A Y S ≠ 0) ∧
      ∀ A Y S', Compat h A Y S' →
        bot (hubMat s G U) (fun S => S.card = Fintype.card V - h) * Ψ A Y S' =
          U / 2 * defects S' * Ψ A Y S' -
            ∑ a : V, ∑ b : V, ∑ σ : Fin 2,
              if G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S' then
                hopAmp s (a, σ) (b, σ) (hopTo (b, σ) (a, σ) S') * feed Ψ A Y S' a b σ
              else 0 := by
  classical
  obtain ⟨F, hF, ⟨c₀, hc₀⟩, hE⟩ := exists_lifted s G U h hh
  refine ⟨marg F, ?_, ⟨c₀.2.1, c₀.1, c₀.2.2, ?_⟩, ?_⟩
  · intro A Y S hn
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : Full h c.1 c.2.1 c.2.2
    · unfold ind
      rw [ite_eq_right, mul_zero]
      rintro ⟨h1, h2, h3⟩
      rw [← h2, ← h3] at hc
      obtain ⟨k1, k2, k3⟩ := hc.2.1
      exact hn ⟨k1, fun p hp => k2 p (h1 hp), fun p hp q hq => k3 p (h1 hp) q (h1 hq)⟩
    · rw [hF c hc, zero_mul]
  · have hf₀ : Full h c₀.1 c₀.2.1 c₀.2.2 := by
      by_contra hn; exact hc₀ (hF _ hn)
    unfold marg
    rw [Finset.sum_eq_single c₀]
    · unfold ind; simpa using hc₀
    · intro c _ hne
      by_cases hc : Full h c.1 c.2.1 c.2.2
      · unfold ind
        rw [ite_eq_right, mul_zero]
        rintro ⟨h1, h2, h3⟩
        refine hne ?_
        obtain ⟨Y, π, S⟩ := c
        obtain ⟨Y₀, π₀, S₀⟩ := c₀
        simp only at h1 h2 h3 hc hf₀
        subst h2 h3
        have : π = π₀ := by
          refine Finset.Subset.antisymm (fun p hp => ?_) h1
          obtain ⟨x, hx⟩ := hf₀.2.2.1 p.1 (hc.2.1.2.1 p hp).1
          rwa [hc.2.1.2.2 p hp _ (h1 hx) (Or.inl rfl)]
        rw [this]
      · rw [hF c hc, zero_mul]
    · simp
  · intro A Y S' hc
    have e1 : ∀ x : ℝ, x * marg F A Y S' = ∑ c, x * F c * ind c.1 c.2.1 c.2.2 A Y S' := by
      intro x; unfold marg; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have e2 : U / 2 * defects S' * marg F A Y S' =
        ∑ c, U / 2 * defects c.2.2 * F c * ind c.1 c.2.1 c.2.2 A Y S' := by
      rw [e1]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold ind
      by_cases hS : S' = c.2.2
      · rw [hS]
      · simp [hS]
    rw [e1, e2]
    simp_rw [hE, sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e3 : feed (marg F) A Y S' a b σ =
        ∑ c, F c * feed (ind c.1 c.2.1 c.2.2) A Y S' a b σ := feed_sum _ _ _ _ _ _ _ _ _
    have e4 : (if G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S' then
        hopAmp s (a, σ) (b, σ) (hopTo (b, σ) (a, σ) S') * feed (marg F) A Y S' a b σ else 0) =
        ∑ c, if G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S' then
          hopAmp s (a, σ) (b, σ) (hopTo (b, σ) (a, σ) S') *
            (F c * feed (ind c.1 c.2.1 c.2.2) A Y S' a b σ) else 0 := by
      by_cases hcond : G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S'
      · simp only [hcond, not_false_eq_true, and_self, ite_true, e3, Finset.mul_sum]
      · simp only [hcond, ite_false, Finset.sum_const_zero]
    rw [e4, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (lift a b σ c) (by
      intro c' _ hne; rw [ite_eq_right fun hh => hne hh.2.2.2.symm, zero_mul]) (by simp)]
    by_cases hf : Full h c.1 c.2.1 c.2.2
    · have := transfer s G hf hc a b σ
      have k1 : ∀ (P : Prop) [Decidable P] (x y : ℝ),
          (if P then x * F c else 0) * y = F c * if P then x * y else 0 := by
        intro P _ x y; split_ifs <;> ring
      have k2 : ∀ (P : Prop) [Decidable P] (x y : ℝ),
          (if P then x * (F c * y) else 0) = F c * if P then x * y else 0 := by
        intro P _ x y; split_ifs <;> ring
      simp only [and_true]
      rw [k1, k2, this]
    · simp [hF c hf]

end WindingHierarchy

/-- The ground energy with `h` missing electrons is an eigenvalue of the hierarchy: there is a nonzero
family of marginals, supported on compatible data, that satisfies the closed equations. -/
theorem exists_hierarchy (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (h : ℕ) (hh : h ≤ Fintype.card V) :
    ∃ Ψ : Finset (V × V) → Finset V → Conf V → ℝ,
      (∀ A Y S, ¬Compat h A Y S → Ψ A Y S = 0) ∧ (∃ A Y S, Ψ A Y S ≠ 0) ∧
      ∀ A Y S', Compat h A Y S' →
        bot (hubMat s G U) (fun S => S.card = Fintype.card V - h) * Ψ A Y S' =
          U / 2 * defects S' * Ψ A Y S' -
            ∑ a : V, ∑ b : V, ∑ σ : Fin 2,
              if G.Adj a b ∧ (a, σ) ∈ S' ∧ (b, σ) ∉ S' then
                hopAmp s (a, σ) (b, σ) (hopTo (b, σ) (a, σ) S') * feed Ψ A Y S' a b σ
              else 0 :=
  WindingHierarchy.hierarchy s G U h hh

end HubbardCoexistence.Phys
