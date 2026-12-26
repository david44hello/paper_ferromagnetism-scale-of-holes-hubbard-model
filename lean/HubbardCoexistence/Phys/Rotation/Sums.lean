-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Rotation.Defect
public import HubbardCoexistence.Phys.Rotation.Cluster
import Mathlib.Tactic

/-!
# Sums of hops over the bonds of a graph of bounded degree

Counting of touching bonds, and the bounds of the commutators `[V₊, V₋]` and `[V₊, V₀]` by local
weights.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Rot

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The hops along the edges of `G`. -/
def bonds (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Bond V) :=
  Finset.univ.filter fun b => G.Adj b.1 b.2.1

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma mem_bonds (b : Bond V) : b ∈ bonds G ↔ G.Adj b.1 b.2.1 := by simp [bonds]

/-! ### Counting -/

variable {G} {Δ : ℕ}

lemma card_target_le (hG : DegLe G Δ) (z : V) :
    ((bonds G).filter fun b => b.1 = z).card ≤ 2 * Δ := by
  have hsub : ((bonds G).filter fun b => b.1 = z) ⊆
      ((Finset.univ.filter fun y => G.Adj z y) ×ˢ (Finset.univ : Finset (Fin 2))).image
        (fun p => ((z, p.1, p.2) : Bond V)) := by
    rintro ⟨x, y, σ⟩ hb
    simp only [Finset.mem_filter, mem_bonds] at hb
    obtain ⟨h1, rfl⟩ := hb
    simp [h1]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left 2 (hG z)

lemma card_source_le (hG : DegLe G Δ) (z : V) :
    ((bonds G).filter fun b => b.2.1 = z).card ≤ 2 * Δ := by
  have hsub : ((bonds G).filter fun b => b.2.1 = z) ⊆
      ((Finset.univ.filter fun y => G.Adj z y) ×ˢ (Finset.univ : Finset (Fin 2))).image
        (fun p => ((p.1, z, p.2) : Bond V)) := by
    rintro ⟨x, y, σ⟩ hb
    simp only [Finset.mem_filter, mem_bonds] at hb
    obtain ⟨h1, rfl⟩ := hb
    simp [h1.symm]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left 2 (hG z)

lemma card_touch_le (hG : DegLe G Δ) (b : Bond V) :
    ((bonds G).filter fun b' => Touch b b').card ≤ 8 * Δ := by
  have hsub : ((bonds G).filter fun b' => Touch b b') ⊆
      (((bonds G).filter fun b' => b'.1 = b.1) ∪ ((bonds G).filter fun b' => b'.2.1 = b.1)) ∪
        (((bonds G).filter fun b' => b'.1 = b.2.1) ∪ ((bonds G).filter fun b' => b'.2.1 = b.2.1)) := by
    intro b' hb'
    obtain ⟨h1, h⟩ := Finset.mem_filter.mp hb'
    simp only [Finset.mem_filter, Finset.mem_union, h1, true_and]
    rcases h with h | h | h | h <;> simp [h]
  refine (Finset.card_le_card hsub).trans ?_
  have a1 := card_target_le hG b.1
  have a2 := card_source_le hG b.1
  have a3 := card_target_le hG b.2.1
  have a4 := card_source_le hG b.2.1
  refine (Finset.card_union_le _ _).trans ?_
  refine (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)).trans ?_
  omega

lemma sum_bonds_le (hG : DegLe G Δ) (q : V → ℝ) (hq : ∀ z, 0 ≤ q z) :
    ∑ b ∈ bonds G, (q b.1 + q b.2.1) ≤ 4 * Δ * ∑ z, q z := by
  have key : ∀ g : Bond V → V, (∀ z, ((bonds G).filter fun b => g b = z).card ≤ 2 * Δ) →
      ∑ b ∈ bonds G, q (g b) ≤ 2 * Δ * ∑ z, q z := by
    intro g hg
    rw [← Finset.sum_fiberwise (bonds G) g, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have : ∑ b ∈ bonds G with g b = z, q (g b) = ∑ b ∈ bonds G with g b = z, q z :=
      Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
    rw [this, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hq z)
    exact_mod_cast hg z
  rw [Finset.sum_add_distrib]
  have h1 := key (fun b => b.1) (card_target_le hG)
  have h2 := key (fun b => b.2.1) (card_source_le hG)
  linarith

lemma card_bonds_le (hG : DegLe G Δ) : ((bonds G).card : ℝ) ≤ 2 * Δ * Fintype.card V := by
  have h := sum_bonds_le hG (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
  linarith

/-- Sum over touching pairs of a weight carried by the four sites. -/
lemma sum_pairs_le (hG : DegLe G Δ) (q : V → ℝ) (hq : ∀ z, 0 ≤ q z) :
    ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b',
      ((q b.1 + q b.2.1) + (q b'.1 + q b'.2.1)) ≤ 64 * Δ ^ 2 * ∑ z, q z := by
  have hw : ∀ b : Bond V, 0 ≤ q b.1 + q b.2.1 := fun b => add_nonneg (hq _) (hq _)
  have h1 : ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', (q b.1 + q b.2.1) ≤
      8 * Δ * ∑ b ∈ bonds G, (q b.1 + q b.2.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hw b)
    exact_mod_cast card_touch_le hG b
  have h2 : ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', (q b'.1 + q b'.2.1) =
      ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', (q b.1 + q b.2.1) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    have : Touch b' b ↔ Touch b b' := ⟨Touch.symm, Touch.symm⟩
    simp only [this]
  have h3 := sum_bonds_le hG q hq
  have h4 : ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b',
      ((q b.1 + q b.2.1) + (q b'.1 + q b'.2.1)) =
      ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', (q b.1 + q b.2.1) +
      ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', (q b'.1 + q b'.2.1) := by
    simp only [Finset.sum_add_distrib]
  rw [h4, h2]
  have h5 : (8 * Δ : ℝ) * ∑ b ∈ bonds G, (q b.1 + q b.2.1) ≤ 8 * Δ * (4 * Δ * ∑ z, q z) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  calc _ ≤ 8 * Δ * (4 * Δ * ∑ z, q z) + 8 * Δ * (4 * Δ * ∑ z, q z) :=
        add_le_add (h1.trans h5) (h1.trans h5)
    _ = _ := by ring

/-! ### Weights -/

section Weights

variable {κ : Type*} [Fintype κ]

lemma wt_nonneg (p : κ → Prop) [DecidablePred p] (ψ : κ → ℝ) : 0 ≤ wt p ψ := by
  unfold wt
  refine Finset.sum_nonneg fun c _ => ?_
  split_ifs <;> positivity

lemma wt_or_le (p q : κ → Prop) [DecidablePred p] [DecidablePred q] (ψ : κ → ℝ) :
    wt (fun c => p c ∨ q c) ψ ≤ wt p ψ + wt q ψ := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have := sq_nonneg (ψ c)
  by_cases h1 : p c <;> by_cases h2 : q c <;> simp [h1, h2, this]

lemma sum_wt {ι : Type*} [Fintype ι] (q : ι → κ → Prop) [∀ i, DecidablePred (q i)] (ψ : κ → ℝ) :
    ∑ i, wt (q i) ψ = ∑ c, ((Finset.univ.filter fun i => q i c).card : ℝ) * ψ c ^ 2 := by
  unfold wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end Weights

/-- The four sites of two bonds. -/
def On (q : V → TagConf V → Prop) (b b' : Bond V) (c : TagConf V) : Prop :=
  (q b.1 c ∨ q b.2.1 c) ∨ (q b'.1 c ∨ q b'.2.1 c)

instance (q : V → TagConf V → Prop) [∀ z, DecidablePred (q z)] (b b' : Bond V) :
    DecidablePred (On q b b') := fun c => by unfold On; infer_instance

omit [DecidableEq V] in
lemma wt_on_le (q : V → TagConf V → Prop) [∀ z, DecidablePred (q z)] (b b' : Bond V)
    (ψ : TagConf V → ℝ) : wt (On q b b') ψ ≤
      (wt (q b.1) ψ + wt (q b.2.1) ψ) + (wt (q b'.1) ψ + wt (q b'.2.1) ψ) := by
  refine (wt_or_le (fun c => q b.1 c ∨ q b.2.1 c) (fun c => q b'.1 c ∨ q b'.2.1 c) ψ).trans ?_
  exact add_le_add (wt_or_le _ _ ψ) (wt_or_le _ _ ψ)

/-! ### The commutators -/

/-- Lowering after raising on the bonds `b'` that undo or exchange the pair created by `b`. -/
def exchM (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (TagConf V) (TagConf V) ℝ :=
  ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Opp b b', hopM s (-1) b' * hopM s 1 b

omit [Fintype V] [DecidableEq V] in
lemma Opp.touch {b b' : Bond V} (h : Opp b b') : Touch b b' := Or.inr (Or.inl h.2.symm)

lemma cm_hopM (s : SignRule (V × Fin 2)) (ε ε' : SignType) (b b' : Bond V) (h : ¬Touch b b') :
    cm (hopM s ε b) (hopM s ε' b') = 0 := sub_eq_zero.mpr (hopM_comm s ε ε' h)

lemma mul_apply_ne_zero {κ : Type*} [Fintype κ] {A B : Matrix κ κ ℝ} {c' c : κ}
    (h : (A * B) c' c ≠ 0) : ∃ d, A c' d ≠ 0 ∧ B d c ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨d, left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩

/-- Sum of local bounds over touching pairs. -/
lemma pair_form_bound (hG : DegLe G Δ) (F : Bond V → Bond V → Matrix (TagConf V) (TagConf V) ℝ)
    (ψ : TagConf V → ℝ) (q : V → ℝ) (hq : ∀ z, 0 ≤ q z) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : ∀ b b', |bf (F b b') ψ ψ| ≤ a * ((q b.1 + q b.2.1) + (q b'.1 + q b'.2.1)) + d) :
    |bf (∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', F b b') ψ ψ| ≤
      a * (64 * Δ ^ 2 * ∑ z, q z) + 16 * Δ ^ 2 * Fintype.card V * d := by
  have h1 : |bf (∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', F b b') ψ ψ| ≤
      ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b',
        (a * ((q b.1 + q b.2.1) + (q b'.1 + q b'.2.1)) + d) := by
    rw [bf_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [bf_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => h b b')
  have h2 : ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b',
        (a * ((q b.1 + q b.2.1) + (q b'.1 + q b'.2.1)) + d) =
      a * ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b',
        ((q b.1 + q b.2.1) + (q b'.1 + q b'.2.1)) +
      ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have h3 : ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', d ≤ 16 * Δ ^ 2 * Fintype.card V * d := by
    have h4 : ∀ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', d ≤ 8 * Δ * d := by
      intro b _
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hd
      exact_mod_cast card_touch_le hG b
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h5 := mul_le_mul_of_nonneg_right (card_bonds_le hG)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * Δ) hd)
    refine h5.trans (le_of_eq ?_)
    ring
  rw [h2] at h1
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (sum_pairs_le hG q hq) ha) h3)

lemma hopM_mul_norm_le (s : SignRule (V × Fin 2)) (ε ε' : SignType) (b b' : Bond V) :
    ‖hopM s ε b * hopM s ε' b'‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  have h := mul_le_mul (hopM_norm_le s ε b) (hopM_norm_le s ε' b') (norm_nonneg _) zero_le_one
  rwa [one_mul] at h

/-- The part of `[h_b⁺, h_b'⁻]` that needs a defect to start with. -/
def restM (s : SignRule (V × Fin 2)) (b b' : Bond V) : Matrix (TagConf V) (TagConf V) ℝ :=
  hopM s 1 b * hopM s (-1) b' - if Opp b b' then 0 else hopM s (-1) b' * hopM s 1 b

lemma restM_local (s : SignRule (V × Fin 2)) (b b' : Bond V) (c' c : TagConf V)
    (h : restM s b b' c' c ≠ 0) : On Ud b b' c' ∧ On Ud b b' c := by
  by_cases h1 : (hopM s 1 b * hopM s (-1) b') c' c ≠ 0
  · obtain ⟨d, hd1, hd2⟩ := mul_apply_ne_zero h1
    obtain ⟨a1, rfl⟩ := hopM_ne_zero hd1
    obtain ⟨a2, rfl⟩ := hopM_ne_zero hd2
    exact ⟨Or.inl (Or.inl (ud_of_raise a1)), Or.inr (Or.inl (ud_of_lower a2))⟩
  · rw [not_not] at h1
    by_cases ho : Opp b b'
    · exact absurd (by simp [restM, ho, h1]) h
    · have h2 : (hopM s (-1) b' * hopM s 1 b) c' c ≠ 0 := by
        intro h2; exact h (by simp [restM, ho, h1, h2])
      obtain ⟨d, hd1, hd2⟩ := mul_apply_ne_zero h2
      obtain ⟨a1, rfl⟩ := hopM_ne_zero hd1
      obtain ⟨a2, rfl⟩ := hopM_ne_zero hd2
      refine ⟨Or.inl ?_, Or.inr (ud_before ho a2 a1)⟩
      have r1 : HopCond 1 b'.rev (hopMap b' (hopMap b c)) := hopCond_rev a1
      have r2 : HopCond (-1) b.rev (hopMap b'.rev (hopMap b' (hopMap b c))) := by
        rw [hopMap_rev a1]; exact hopCond_rev a2
      have ho' : ¬Opp b'.rev b.rev := fun hh => ho ⟨hh.1.symm, hh.2.symm⟩
      exact (ud_before ho' r1 r2).symm

lemma restM_norm_le (s : SignRule (V × Fin 2)) (b b' : Bond V) : ‖restM s b b'‖ ≤ 2 := by
  have h1 := hopM_mul_norm_le s 1 (-1) b b'
  have h2 := hopM_mul_norm_le s (-1) 1 b' b
  refine (norm_sub_le _ _).trans ?_
  split_ifs
  · rw [norm_zero]; linarith
  · linarith

lemma cm_add_exchM (s : SignRule (V × Fin 2)) :
    cm (∑ b ∈ bonds G, hopM s 1 b) (∑ b ∈ bonds G, hopM s (-1) b) + exchM s G =
      ∑ b ∈ bonds G, ∑ b' ∈ bonds G with Touch b b', restM s b b' := by
  rw [cm_sum_sum (bonds G) Touch _ _ (cm_hopM s 1 (-1)), exchM, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b' _ => ?_
  by_cases h1 : Opp b b'
  · simp [restM, cm, h1, h1.touch]
  · simp [restM, cm, h1]

/-- The commutator of raising and lowering terms is minus the exchange part, up to terms with an
unmarked defect at both ends. -/
theorem exchange_bound (hG : DegLe G Δ) (s : SignRule (V × Fin 2)) (ψ : TagConf V → ℝ) :
    |bf (cm (∑ b ∈ bonds G, hopM s 1 b) (∑ b ∈ bonds G, hopM s (-1) b) + exchM s G) ψ ψ| ≤
      128 * Δ ^ 2 * ∑ c, (udf c : ℝ) * ψ c ^ 2 := by
  have hU : ∑ z : V, wt (Ud z) ψ = ∑ c, (udf c : ℝ) * ψ c ^ 2 := sum_wt (fun z => Ud z) ψ
  have h := pair_form_bound hG (restM s) ψ (fun z => wt (Ud z) ψ) (fun z => wt_nonneg _ _)
    (a := 2) (d := 0) zero_le_two le_rfl ?_
  · rw [cm_add_exchM]
    refine h.trans (le_of_eq ?_)
    rw [hU]; ring
  · intro b b'
    rw [add_zero]
    refine (abs_bf_local_both (restM_local s b b') ψ).trans ?_
    exact mul_le_mul (restM_norm_le s b b') (wt_on_le Ud b b' ψ) (wt_nonneg _ _) zero_le_two

lemma cross_local (s : SignRule (V × Fin 2)) (b b' : Bond V) (c' c : TagConf V)
    (h : cm (hopM s 1 b) (hopM s 0 b') c' c ≠ 0) : On Dbl b b' c' := by
  by_cases h1 : (hopM s 1 b * hopM s 0 b') c' c ≠ 0
  · obtain ⟨d, hd1, hd2⟩ := mul_apply_ne_zero h1
    obtain ⟨a1, rfl⟩ := hopM_ne_zero hd1
    obtain ⟨a2, rfl⟩ := hopM_ne_zero hd2
    exact Or.inl (Or.inl (dbl_after_left a1))
  · rw [not_not] at h1
    have h2 : (hopM s 0 b' * hopM s 1 b) c' c ≠ 0 := by
      intro h2; exact h (by simp [cm, h1, h2])
    obtain ⟨d, hd1, hd2⟩ := mul_apply_ne_zero h2
    obtain ⟨a1, rfl⟩ := hopM_ne_zero hd1
    obtain ⟨a2, rfl⟩ := hopM_ne_zero hd2
    rcases dbl_after_right a2 a1 with h3 | h3
    · exact Or.inl (Or.inl h3)
    · exact Or.inr (Or.inl h3)

lemma cross_norm_le (s : SignRule (V × Fin 2)) (b b' : Bond V) :
    ‖cm (hopM s 1 b) (hopM s 0 b')‖ ≤ 2 := by
  have h1 := hopM_mul_norm_le s 1 0 b b'
  have h2 := hopM_mul_norm_le s 0 1 b' b
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- The commutator of raising and defect-preserving terms. -/
theorem cross_bound (hG : DegLe G Δ) (s : SignRule (V × Fin 2)) (ψ : TagConf V → ℝ) {l : ℝ}
    (hl : 0 < l) :
    |bf (cm (∑ b ∈ bonds G, hopM s 1 b) (∑ b ∈ bonds G, hopM s 0 b)) ψ ψ| ≤
      l * (64 * Δ ^ 2 * ∑ c, ((Finset.univ.filter fun z => Dbl z c).card : ℝ) * ψ c ^ 2) +
        16 * Δ ^ 2 * Fintype.card V * (nsq ψ / l) := by
  have hU : ∑ z : V, wt (Dbl z) ψ =
      ∑ c, ((Finset.univ.filter fun z => Dbl z c).card : ℝ) * ψ c ^ 2 := sum_wt (fun z => Dbl z) ψ
  have hnn : 0 ≤ nsq ψ / l := div_nonneg (nsq_nonneg ψ) hl.le
  have h := pair_form_bound hG (fun b b' => cm (hopM s 1 b) (hopM s 0 b')) ψ
    (fun z => wt (Dbl z) ψ) (fun z => wt_nonneg _ _) (a := l) (d := nsq ψ / l) hl.le hnn ?_
  · rw [cm_sum_sum (bonds G) Touch _ _ (cm_hopM s 1 0), ← hU]
    exact h
  · intro b b'
    refine (abs_bf_local_left (cross_local s b b') ψ hl).trans ?_
    have h1 := wt_on_le Dbl b b' ψ
    have h2 := wt_nonneg (On Dbl b b') ψ
    have h3 := mul_le_mul_of_nonneg_left h1 hl.le
    have h4 : 0 ≤ l * wt (On Dbl b b') ψ := mul_nonneg hl.le h2
    calc _ ≤ 2 * ((l * wt (On Dbl b b') ψ + nsq ψ / l) / 2) :=
          mul_le_mul_of_nonneg_right (cross_norm_le s b b') (by linarith)
      _ = l * wt (On Dbl b b') ψ + nsq ψ / l := by ring
      _ ≤ _ := add_le_add h3 le_rfl

end HubbardCoexistence.Phys.Rot
