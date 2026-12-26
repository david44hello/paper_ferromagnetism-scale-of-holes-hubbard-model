-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Line.Defs

/-! # Closing the weak bonds of a cycle -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Line

open scoped BigOperators

/-- The phase from `b + 1` to `b + 1 + j`, cut to `0` as soon as a bond of `D` is passed. -/
private def wsA {L : ℕ} (π : ZMod L → ℂ) (D : Finset (ZMod L)) (b : ZMod L) : ℕ → ℂ
  | 0 => 1
  | j + 1 => if b + ((j + 1 : ℕ) : ZMod L) ∈ D then 0
      else π (b + ((j + 1 : ℕ) : ZMod L)) * wsA π D b j

/-- The weight `1 - j / r`, cut at `0`. -/
private def wsW (r j : ℕ) : ℝ := ((r - j : ℕ) : ℝ) / (r : ℝ)

/-- The correction at the site `b + i`. -/
private def wsR {L : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : ZMod L → ℂ) (D : Finset (ZMod L)) (r : ℕ) (b : ZMod L) (v : E) : ℕ → E
  | 0 => 0
  | j + 1 => (-(wsW r j : ℂ) * wsA π D b j) • v

private lemma ws_W_nonneg (r j : ℕ) : 0 ≤ wsW r j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma ws_W_le_one (r j : ℕ) : wsW r j ≤ 1 := by
  unfold wsW
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Nat.sub_le r j)) (Nat.cast_nonneg _)

private lemma ws_W_succ {r j : ℕ} (h : j < r) : wsW r j = wsW r (j + 1) + 1 / (r : ℝ) := by
  unfold wsW
  have e : r - j = (r - (j + 1)) + 1 := by omega
  rw [e, Nat.cast_add, Nat.cast_one, add_div]

private lemma ws_A_zero {L : ℕ} (π : ZMod L → ℂ) (D : Finset (ZMod L)) (b : ZMod L) :
    wsA π D b 0 = 1 := by
  first
    | rfl
    | simp [wsA]

private lemma ws_A_succ_mem {L : ℕ} {π : ZMod L → ℂ} {D : Finset (ZMod L)} {b : ZMod L} {j : ℕ}
    (h : b + ((j + 1 : ℕ) : ZMod L) ∈ D) : wsA π D b (j + 1) = 0 := by
  first
    | exact if_pos h
    | rw [wsA, if_pos h]

private lemma ws_A_succ_not {L : ℕ} {π : ZMod L → ℂ} {D : Finset (ZMod L)} {b : ZMod L} {j : ℕ}
    (h : b + ((j + 1 : ℕ) : ZMod L) ∉ D) :
    wsA π D b (j + 1) = π (b + ((j + 1 : ℕ) : ZMod L)) * wsA π D b j := by
  first
    | exact if_neg h
    | rw [wsA, if_neg h]

private lemma ws_A_norm {L : ℕ} {π : ZMod L → ℂ} (hπ : ∀ n, ‖π n‖ = 1) (D : Finset (ZMod L))
    (b : ZMod L) (j : ℕ) : ‖wsA π D b j‖ ≤ 1 := by
  induction j with
  | zero =>
    have h1 : ‖wsA π D b 0‖ = 1 := by rw [ws_A_zero, norm_one]
    exact h1.le
  | succ j ih =>
    by_cases h : b + ((j + 1 : ℕ) : ZMod L) ∈ D
    · have h1 : ‖wsA π D b (j + 1)‖ = 0 := by rw [ws_A_succ_mem h, norm_zero]
      exact h1.le.trans zero_le_one
    · have h1 : ‖wsA π D b (j + 1)‖ = ‖wsA π D b j‖ := by
        rw [ws_A_succ_not h, norm_mul, hπ, one_mul]
      exact h1.le.trans ih

section vec

variable {L : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma ws_R_zero (π : ZMod L → ℂ) (D : Finset (ZMod L)) (r : ℕ) (b : ZMod L) (v : E) :
    wsR π D r b v 0 = 0 := by
  first
    | rfl
    | simp [wsR]

private lemma ws_R_succ (π : ZMod L → ℂ) (D : Finset (ZMod L)) (r : ℕ) (b : ZMod L) (v : E)
    (j : ℕ) : wsR π D r b v (j + 1) = (-(wsW r j : ℂ) * wsA π D b j) • v := by
  first
    | rfl
    | rw [wsR]

private lemma ws_R_one (π : ZMod L → ℂ) (D : Finset (ZMod L)) {r : ℕ} (hr : 1 ≤ r) (b : ZMod L)
    (v : E) : wsR π D r b v (0 + 1) = -v := by
  have h1 : wsW r 0 = 1 := by
    unfold wsW
    rw [Nat.sub_zero]
    exact div_self (Nat.cast_ne_zero.2 (by omega))
  rw [ws_R_succ, h1, ws_A_zero, Complex.ofReal_one, mul_one, neg_smul, one_smul]

private lemma ws_R_end (π : ZMod L → ℂ) (D : Finset (ZMod L)) (r : ℕ) (b : ZMod L) (v : E) :
    wsR π D r b v (r + 1) = 0 := by
  have h1 : wsW r r = 0 := by
    unfold wsW
    rw [Nat.sub_self, Nat.cast_zero, zero_div]
  rw [ws_R_succ, h1, Complex.ofReal_zero, neg_zero, zero_mul, zero_smul]

private lemma ws_R_norm (π : ZMod L → ℂ) (D : Finset (ZMod L)) (r : ℕ) (b : ZMod L) (v : E)
    (j : ℕ) : ‖wsR π D r b v (j + 1)‖ ≤ ‖wsA π D b j‖ * ‖v‖ := by
  rw [ws_R_succ, norm_smul, norm_mul, norm_neg, Complex.norm_of_nonneg (ws_W_nonneg r j)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (ws_W_le_one r j)) (norm_nonneg _)

private lemma ws_R_norm_le {π : ZMod L → ℂ} (hπ : ∀ n, ‖π n‖ = 1) (D : Finset (ZMod L)) (r : ℕ)
    (b : ZMod L) (v : E) (i : ℕ) : ‖wsR π D r b v i‖ ≤ ‖v‖ := by
  cases i with
  | zero =>
    have h1 : ‖wsR π D r b v 0‖ = 0 := by rw [ws_R_zero, norm_zero]
    exact h1.le.trans (norm_nonneg _)
  | succ j =>
    exact (ws_R_norm π D r b v j).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ws_A_norm hπ D b j))

/-- Along a bond that is not cut the phases cancel and the weights differ by `1 / r`. -/
private lemma ws_step {π : ZMod L → ℂ} (hπ : ∀ n, ‖π n‖ = 1) {D : Finset (ZMod L)} {r j : ℕ}
    (hj : j < r) {b : ZMod L} (v : E) (h : b + ((j + 1 : ℕ) : ZMod L) ∉ D) :
    ‖wsR π D r b v (j + 1 + 1) - π (b + ((j + 1 : ℕ) : ZMod L)) • wsR π D r b v (j + 1)‖
      ≤ ‖v‖ / (r : ℝ) := by
  have hr : (0 : ℝ) ≤ 1 / (r : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have e : wsR π D r b v (j + 1 + 1) - π (b + ((j + 1 : ℕ) : ZMod L)) • wsR π D r b v (j + 1)
      = (((1 / (r : ℝ) : ℝ) : ℂ) * (π (b + ((j + 1 : ℕ) : ZMod L)) * wsA π D b j)) • v := by
    rw [ws_R_succ π D r b v (j + 1), ws_R_succ π D r b v j, ws_A_succ_not h, smul_smul,
      ← sub_smul, ws_W_succ hj, Complex.ofReal_add]
    congr 1
    ring
  rw [e, norm_smul, norm_mul, norm_mul, hπ, one_mul, Complex.norm_of_nonneg hr]
  calc 1 / (r : ℝ) * ‖wsA π D b j‖ * ‖v‖ ≤ 1 / (r : ℝ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr (ws_A_norm hπ D b j))
          (norm_nonneg _)
    _ = ‖v‖ / (r : ℝ) := by ring

/-- At most one end of a bond in `D` lies in the support of one correction (telescoping form). -/
private lemma ws_ends {π : ZMod L → ℂ} (hπ : ∀ n, ‖π n‖ = 1) {D : Finset (ZMod L)} (r : ℕ)
    {b : ZMod L} (hb : b ∉ D) (v : E) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (if b + (i : ZMod L) ∈ D ∨ b + (i : ZMod L) - 1 ∈ D then
      ‖wsR π D r b v i‖ ^ 2 else 0) ≤ ‖v‖ ^ 2 * (1 - ‖wsA π D b m‖ ^ 2) := by
  induction m with
  | zero =>
    rw [zero_add, Finset.sum_range_one, ws_R_zero, norm_zero, ws_A_zero, norm_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hR := pow_le_pow_left₀ (norm_nonneg _) (ws_R_norm π D r b v m) 2
    have step : (if b + ((m + 1 : ℕ) : ZMod L) ∈ D ∨ b + ((m + 1 : ℕ) : ZMod L) - 1 ∈ D then
        ‖wsR π D r b v (m + 1)‖ ^ 2 else 0)
        ≤ ‖v‖ ^ 2 * (‖wsA π D b m‖ ^ 2 - ‖wsA π D b (m + 1)‖ ^ 2) := by
      by_cases hd : b + ((m + 1 : ℕ) : ZMod L) ∈ D
      · rw [if_pos (Or.inl hd), ws_A_succ_mem hd, norm_zero]
        refine hR.trans (le_of_eq ?_)
        ring
      · have hz : ‖v‖ ^ 2 * (‖wsA π D b m‖ ^ 2 - ‖wsA π D b (m + 1)‖ ^ 2) = 0 := by
          rw [ws_A_succ_not hd, norm_mul, hπ, one_mul, sub_self, mul_zero]
        rw [hz]
        split_ifs with hc
        · have hc1 : b + (m : ZMod L) ∈ D := by
            rcases hc with hc | hc
            · exact absurd hc hd
            · have e : b + ((m + 1 : ℕ) : ZMod L) - 1 = b + (m : ZMod L) := by
                rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
              rwa [e] at hc
          cases m with
          | zero =>
            rw [Nat.cast_zero, add_zero] at hc1
            exact absurd hc1 hb
          | succ k =>
            rw [ws_A_succ_mem hc1, norm_zero, zero_mul] at hR
            refine hR.trans (le_of_eq ?_)
            norm_num
        · exact le_rfl
    linarith

private lemma ws_uniq {l : ℕ} {W : Finset (ZMod L)} (hl : l < L) (hs : Separated l W)
    {b b' : ZMod L} (hb : b ∈ W) (hb' : b' ∈ W) {i i' : ℕ} (hi : i ≤ l) (hi' : i' < l)
    (h : b + (i : ZMod L) = b' + (i' : ZMod L)) : (b = b' ∧ i = i') ∨ (i = l ∧ i' = 0) := by
  have key : b = b' → i = i' := by
    intro e
    rw [e] at h
    have h2 : (i : ZMod L) = (i' : ZMod L) := add_left_cancel h
    have h3 : i % L = i' % L := (ZMod.natCast_eq_natCast_iff i i' L).1 h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  rcases Nat.lt_or_ge i' i with h1 | h1
  · rcases Nat.lt_or_ge (i - i') l with h3 | h3
    · left
      have e : b' = b := hs b hb b' hb' (i - i') h3
        (by rw [Nat.cast_sub h1.le, ← add_sub_assoc, h, add_sub_cancel_right])
      exact ⟨e.symm, key e.symm⟩
    · right
      exact ⟨by omega, by omega⟩
  · left
    have e : b = b' := hs b' hb' b hb (i' - i) (by omega)
      (by rw [Nat.cast_sub h1, ← add_sub_assoc, ← h, add_sub_cancel_right])
    exact ⟨e, key e⟩

private lemma ws_exists {l : ℕ} {W : Finset (ZMod L)} (hl : l < L) (hs : Separated l W)
    (R : ZMod L → ℕ → E) (h0 : ∀ b, R b 0 = 0) (hR : ∀ b, R b l = 0) :
    ∃ c : ZMod L → E, (∀ b ∈ W, ∀ i, i ≤ l → c (b + (i : ZMod L)) = R b i) ∧
      ∀ n, (¬ ∃ b ∈ W, ∃ i < l, n = b + (i : ZMod L)) → c n = 0 := by
  have H : ∀ n : ZMod L, ∃ v : E, (∀ b ∈ W, ∀ i, i ≤ l → n = b + (i : ZMod L) → v = R b i) ∧
      ((¬ ∃ b ∈ W, ∃ i < l, n = b + (i : ZMod L)) → v = 0) := by
    intro n
    by_cases hn : ∃ b ∈ W, ∃ i < l, n = b + (i : ZMod L)
    · have hn' := hn
      obtain ⟨b', hb', i', hi', e'⟩ := hn
      refine ⟨R b' i', ?_, fun h => absurd hn' h⟩
      intro b hb i hi e
      rcases ws_uniq hl hs hb hb' hi hi' (e.symm.trans e') with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, h0, hR]
    · refine ⟨0, ?_, fun _ => rfl⟩
      intro b hb i hi e
      rcases Nat.lt_or_ge i l with h | h
      · exact absurd ⟨b, hb, i, h, e⟩ hn
      · have h1 : i = l := by omega
        rw [h1, hR]
  choose c hc using H
  exact ⟨c, fun b hb i hi => (hc _).1 b hb i hi rfl, fun n hn => (hc n).2 hn⟩

private lemma ws_dif_c {l : ℕ} {W : Finset (ZMod L)} (π : ZMod L → ℂ) {R : ZMod L → ℕ → E}
    {c : ZMod L → E} (hc : ∀ b ∈ W, ∀ i, i ≤ l → c (b + (i : ZMod L)) = R b i)
    {b : ZMod L} (hb : b ∈ W) {i : ℕ} (hi : i < l) :
    dif π c (b + (i : ZMod L)) = R b (i + 1) - π (b + (i : ZMod L)) • R b i := by
  have e : b + (i : ZMod L) + 1 = b + ((i + 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add, Nat.cast_one, add_assoc]
  unfold dif
  rw [e, hc b hb i hi.le, hc b hb (i + 1) hi]

private lemma ws_dif_zero {l : ℕ} {W : Finset (ZMod L)} (π : ZMod L → ℂ) {R : ZMod L → ℕ → E}
    (h0 : ∀ b, R b 0 = 0)
    {c : ZMod L → E} (hc : ∀ b ∈ W, ∀ i, i ≤ l → c (b + (i : ZMod L)) = R b i)
    (hc0 : ∀ n, (¬ ∃ b ∈ W, ∃ i < l, n = b + (i : ZMod L)) → c n = 0)
    {n : ZMod L} (hn : ¬ ∃ b ∈ W, ∃ i < l, n = b + (i : ZMod L)) : dif π c n = 0 := by
  have h1 : c (n + 1) = 0 := by
    by_cases h : ∃ b ∈ W, ∃ i < l, n + 1 = b + (i : ZMod L)
    · obtain ⟨b, hb, i, hi, e⟩ := h
      cases i with
      | zero => rw [e, hc b hb 0 (Nat.zero_le _), h0]
      | succ k =>
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at e
        exact absurd ⟨b, hb, k, by omega, add_right_cancel e⟩ hn
    · exact hc0 _ h
  unfold dif
  rw [h1, hc0 n hn, smul_zero, sub_zero]

end vec

private lemma ws_cover {L l : ℕ} [NeZero L] {W S : Finset (ZMod L)} (f : ZMod L → ℝ)
    (φ : ZMod L → ℕ → ℝ) (hφ : ∀ b i, 0 ≤ φ b i)
    (h : ∀ n ∈ S, f n ≤ 0 ∨ ∃ b ∈ W, ∃ i < l, n = b + (i : ZMod L) ∧ f n ≤ φ b i) :
    ∑ n ∈ S, f n ≤ ∑ b ∈ W, ∑ i ∈ Finset.range l, φ b i := by
  have hq : ∀ (n b : ZMod L) (i : ℕ), 0 ≤ (if n = b + (i : ZMod L) then φ b i else 0) := by
    intro n b i
    split_ifs
    · exact hφ _ _
    · exact le_rfl
  have hq1 : ∀ (n b : ZMod L),
      0 ≤ ∑ i ∈ Finset.range l, (if n = b + (i : ZMod L) then φ b i else 0) :=
    fun n b => Finset.sum_nonneg fun i _ => hq n b i
  have hq2 : ∀ n : ZMod L,
      0 ≤ ∑ b ∈ W, ∑ i ∈ Finset.range l, (if n = b + (i : ZMod L) then φ b i else 0) :=
    fun n => Finset.sum_nonneg fun b _ => hq1 n b
  calc ∑ n ∈ S, f n
      ≤ ∑ n ∈ S, ∑ b ∈ W, ∑ i ∈ Finset.range l, (if n = b + (i : ZMod L) then φ b i else 0) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rcases h n hn with h1 | ⟨b, hb, i, hi, e, h1⟩
        · exact h1.trans (hq2 n)
        · have s1 : f n ≤ (if n = b + (i : ZMod L) then φ b i else 0) := by
            rw [if_pos e]
            exact h1
          have s2 := Finset.single_le_sum
            (f := fun i : ℕ => if n = b + (i : ZMod L) then φ b i else 0)
            (fun i _ => hq n b i) (Finset.mem_range.2 hi)
          have s3 := Finset.single_le_sum
            (f := fun b : ZMod L => ∑ i ∈ Finset.range l,
              (if n = b + (i : ZMod L) then φ b i else 0))
            (fun b _ => hq1 n b) hb
          exact s1.trans (s2.trans s3)
    _ ≤ ∑ n, ∑ b ∈ W, ∑ i ∈ Finset.range l, (if n = b + (i : ZMod L) then φ b i else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun n _ _ => hq2 n
    _ = ∑ b ∈ W, ∑ i ∈ Finset.range l, φ b i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        first
          | (simp; done)
          | rw [Finset.sum_ite_eq' Finset.univ (b + (i : ZMod L)) (fun _ => φ b i),
              if_pos (Finset.mem_univ _)]

private lemma ws_young {x y z δ : ℝ} (hz : 0 ≤ z) (h : z ≤ x + y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    z ^ 2 ≤ (1 + δ) * x ^ 2 + 2 / δ * y ^ 2 := by
  have h1 : z ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ hz h 2
  have hne : δ ≠ 0 := hδ.ne'
  have ht : y ^ 2 / δ * δ = y ^ 2 := by
    first
      | (field_simp; done)
      | exact div_mul_cancel₀ _ hne
  have h3 : y ^ 2 ≤ y ^ 2 / δ := le_div_self (sq_nonneg y) hδ hδ1
  have e2 : 2 / δ * y ^ 2 = 2 * (y ^ 2 / δ) := by ring
  rw [e2]
  generalize y ^ 2 / δ = t at ht h3 ⊢
  have h2 : 0 ≤ δ * x ^ 2 - 2 * x * y + t := by
    refine le_of_mul_le_mul_left ?_ hδ
    have e : δ * (δ * x ^ 2 - 2 * x * y + t) = (δ * x - y) ^ 2 := by
      linear_combination ht
    rw [mul_zero, e]
    exact sq_nonneg _
  nlinarith

private lemma ws_two {x y z : ℝ} (hz : 0 ≤ z) (h : z ≤ x + y) :
    z ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  have h1 : z ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ hz h 2
  nlinarith [sq_nonneg (x - y)]

private lemma ws_num {r : ℕ} (hr : 1 ≤ r) {x δ : ℝ} (hδ : 0 < δ) :
    2 / δ * (((r + 1 : ℕ) : ℝ) * (x / (r : ℝ)) ^ 2)
      ≤ 100 / (δ * ((r + 1 : ℕ) : ℝ)) * x ^ 2 := by
  have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h0 : (0 : ℝ) < (r : ℝ) := by linarith
  have h2 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have n0 : (r : ℝ) ≠ 0 := h0.ne'
  have n2 : (r : ℝ) + 1 ≠ 0 := h2.ne'
  have n3 : δ ≠ 0 := hδ.ne'
  rw [Nat.cast_add, Nat.cast_one]
  have e1 : 2 / δ * (((r : ℝ) + 1) * (x / (r : ℝ)) ^ 2)
      = x ^ 2 * (2 * ((r : ℝ) + 1) ^ 2) / (δ * ((r : ℝ) + 1) * (r : ℝ) ^ 2) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  have e2 : 100 / (δ * ((r : ℝ) + 1)) * x ^ 2
      = x ^ 2 * (100 * (r : ℝ) ^ 2) / (δ * ((r : ℝ) + 1) * (r : ℝ) ^ 2) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
  nlinarith [mul_self_nonneg ((r : ℝ) - 1), mul_le_mul h1 h1 zero_le_one h0.le]

/-- Step 1 of the line inequality: `g` is changed near the weak bonds `W` such that the difference vanishes on them. -/
theorem weak_step : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (π : ZMod L → ℂ) (g : ZMod L → E) (W D : Finset (ZMod L)) (l : ℕ) (δ : ℝ),
    (∀ n, ‖π n‖ = 1) → 2 ≤ l → 4 * l ≤ L → 0 < δ → δ ≤ 1 → Disjoint W D → Separated l W →
    ∃ g₁ : ZMod L → E, (∀ n ∈ W, dif π g₁ n = 0) ∧
      ∑ n ∈ (W ∪ D)ᶜ, ‖dif π g₁ n‖ ^ 2 ≤
        (1 + δ) * ∑ n ∈ (W ∪ D)ᶜ, ‖dif π g n‖ ^ 2 + C / (δ * l) * ∑ n ∈ W, ‖dif π g n‖ ^ 2 ∧
      ∑ n, ‖g₁ n - g n‖ ^ 2 ≤ C * l * ∑ n ∈ W, ‖dif π g n‖ ^ 2 ∧
      ∑ n ∈ ends D, ‖g₁ n‖ ^ 2 ≤ 2 * ∑ n ∈ ends D, ‖g n‖ ^ 2 + C * ∑ n ∈ W, ‖dif π g n‖ ^ 2 := by
  refine ⟨100, by norm_num, ?_⟩
  intro L _ E _ _ π g W D l δ hπ hl hL hδ hδ1 hWD hs
  obtain ⟨r, rfl⟩ : ∃ r, l = r + 1 := ⟨l - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  have hlt : r + 1 < L := by omega
  have h0 : ∀ b : ZMod L, wsR π D r b (dif π g b) 0 = 0 :=
    fun b => ws_R_zero π D r b _
  obtain ⟨c, hc, hc0⟩ := ws_exists (l := r + 1) hlt hs
    (fun (b : ZMod L) (i : ℕ) => wsR π D r b (dif π g b) i) h0
    (fun b => ws_R_end π D r b _)
  have hc' : ∀ b ∈ W, ∀ i, i ≤ r + 1 →
      c (b + (i : ZMod L)) = wsR π D r b (dif π g b) i := hc
  have hd : ∀ b ∈ W, ∀ i, i < r + 1 → dif π c (b + (i : ZMod L))
      = wsR π D r b (dif π g b) (i + 1) - π (b + (i : ZMod L)) • wsR π D r b (dif π g b) i :=
    fun b hb i hi => ws_dif_c
      (R := fun (b : ZMod L) (i : ℕ) => wsR π D r b (dif π g b) i) π hc hb hi
  have hd0 : ∀ n : ZMod L, (¬ ∃ b ∈ W, ∃ i < r + 1, n = b + (i : ZMod L)) → dif π c n = 0 :=
    fun n hn => ws_dif_zero
      (R := fun (b : ZMod L) (i : ℕ) => wsR π D r b (dif π g b) i) π h0 hc hc0 hn
  have hadd : ∀ n, dif π (fun n => g n + c n) n = dif π g n + dif π c n := by
    intro n
    simp only [dif, smul_add]
    abel
  refine ⟨fun n => g n + c n, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have h1 := hd b hb 0 (by omega)
    rw [Nat.cast_zero, add_zero, ws_R_one π D hr, ws_R_zero, smul_zero, sub_zero] at h1
    rw [hadd, h1, add_neg_cancel]
  · have key : ∑ n ∈ (W ∪ D)ᶜ, ‖dif π c n‖ ^ 2
        ≤ ∑ b ∈ W, ∑ i ∈ Finset.range (r + 1), (‖dif π g b‖ / (r : ℝ)) ^ 2 := by
      refine ws_cover (fun n => ‖dif π c n‖ ^ 2) (fun b _ => (‖dif π g b‖ / (r : ℝ)) ^ 2)
        (fun _ _ => sq_nonneg _) ?_
      intro n hn
      rw [Finset.mem_compl, Finset.mem_union, not_or] at hn
      by_cases h : ∃ b ∈ W, ∃ i < r + 1, n = b + (i : ZMod L)
      · right
        obtain ⟨b, hb, i, hi, e⟩ := h
        refine ⟨b, hb, i, hi, e, ?_⟩
        cases i with
        | zero =>
          rw [Nat.cast_zero, add_zero] at e
          have hnW : n ∈ W := by
            rw [e]
            exact hb
          exact absurd hnW hn.1
        | succ j =>
          have h2 : b + ((j + 1 : ℕ) : ZMod L) ∉ D := by
            rw [← e]
            exact hn.2
          have hj : j < r := by omega
          have h3 := ws_step hπ hj (dif π g b) h2
          rw [← hd b hb (j + 1) hi, ← e] at h3
          exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      · left
        have h1 := hd0 n h
        show ‖dif π c n‖ ^ 2 ≤ 0
        rw [h1]
        simp
    have hpt : ∑ n ∈ (W ∪ D)ᶜ, ‖dif π (fun n => g n + c n) n‖ ^ 2
        ≤ ∑ n ∈ (W ∪ D)ᶜ, ((1 + δ) * ‖dif π g n‖ ^ 2 + 2 / δ * ‖dif π c n‖ ^ 2) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [hadd]
      exact ws_young (norm_nonneg _) (norm_add_le _ _) hδ hδ1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hpt
    have hk2 : 2 / δ * ∑ n ∈ (W ∪ D)ᶜ, ‖dif π c n‖ ^ 2
        ≤ 100 / (δ * ((r + 1 : ℕ) : ℝ)) * ∑ n ∈ W, ‖dif π g n‖ ^ 2 := by
      have p0 : 0 ≤ 2 / δ := div_nonneg zero_le_two hδ.le
      refine (mul_le_mul_of_nonneg_left key p0).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact ws_num hr hδ
    exact hpt.trans (add_le_add le_rfl hk2)
  · have key : ∑ n, ‖c n‖ ^ 2
        ≤ ∑ b ∈ W, ∑ i ∈ Finset.range (r + 1), ‖dif π g b‖ ^ 2 := by
      refine ws_cover (fun n => ‖c n‖ ^ 2) (fun b _ => ‖dif π g b‖ ^ 2)
        (fun _ _ => sq_nonneg _) ?_
      intro n _
      by_cases h : ∃ b ∈ W, ∃ i < r + 1, n = b + (i : ZMod L)
      · right
        obtain ⟨b, hb, i, hi, e⟩ := h
        refine ⟨b, hb, i, hi, e, ?_⟩
        show ‖c n‖ ^ 2 ≤ ‖dif π g b‖ ^ 2
        rw [e, hc' b hb i hi.le]
        exact pow_le_pow_left₀ (norm_nonneg _) (ws_R_norm_le hπ D r b _ i) 2
      · left
        show ‖c n‖ ^ 2 ≤ 0
        rw [hc0 n h]
        simp
    have e1 : ∑ n, ‖(g n + c n) - g n‖ ^ 2 = ∑ n, ‖c n‖ ^ 2 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_sub_cancel_left]
    refine (le_of_eq e1).trans (key.trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have p1 : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have key : ∑ n ∈ ends D, ‖c n‖ ^ 2
        ≤ ∑ b ∈ W, ∑ i ∈ Finset.range (r + 1),
          (if b + (i : ZMod L) ∈ D ∨ b + (i : ZMod L) - 1 ∈ D then
            ‖wsR π D r b (dif π g b) i‖ ^ 2 else 0) := by
      refine ws_cover (fun n => ‖c n‖ ^ 2)
        (fun b i => if b + (i : ZMod L) ∈ D ∨ b + (i : ZMod L) - 1 ∈ D then
            ‖wsR π D r b (dif π g b) i‖ ^ 2 else 0) ?_ ?_
      · intro b i
        show 0 ≤ (if b + (i : ZMod L) ∈ D ∨ b + (i : ZMod L) - 1 ∈ D then
            ‖wsR π D r b (dif π g b) i‖ ^ 2 else 0)
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
      · intro n hn
        have hn2 : n ∈ D ∨ n - 1 ∈ D := by
          unfold ends at hn
          exact (Finset.mem_filter.1 hn).2
        by_cases h : ∃ b ∈ W, ∃ i < r + 1, n = b + (i : ZMod L)
        · right
          obtain ⟨b, hb, i, hi, e⟩ := h
          refine ⟨b, hb, i, hi, e, ?_⟩
          rw [e] at hn2
          show ‖c n‖ ^ 2 ≤ (if b + (i : ZMod L) ∈ D ∨ b + (i : ZMod L) - 1 ∈ D then
            ‖wsR π D r b (dif π g b) i‖ ^ 2 else 0)
          rw [if_pos hn2, e]
          exact le_of_eq (by rw [hc' b hb i hi.le])
        · left
          show ‖c n‖ ^ 2 ≤ 0
          rw [hc0 n h]
          simp
    have key2 : ∑ n ∈ ends D, ‖c n‖ ^ 2 ≤ ∑ b ∈ W, ‖dif π g b‖ ^ 2 := by
      refine key.trans (Finset.sum_le_sum fun b hb => ?_)
      have hbD : b ∉ D := Finset.disjoint_left.1 hWD hb
      refine (ws_ends hπ r hbD (dif π g b) r).trans ?_
      exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg ‖wsA π D b r‖])
    have hpt : ∑ n ∈ ends D, ‖g n + c n‖ ^ 2
        ≤ ∑ n ∈ ends D, (2 * ‖g n‖ ^ 2 + 2 * ‖c n‖ ^ 2) :=
      Finset.sum_le_sum fun n _ => ws_two (norm_nonneg _) (norm_add_le _ _)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hpt
    have hpos : 0 ≤ ∑ b ∈ W, ‖dif π g b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine hpt.trans ?_
    linarith

end HubbardDoping.Line
