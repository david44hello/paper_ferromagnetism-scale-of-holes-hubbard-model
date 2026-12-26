-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Windows on the torus -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Body

open scoped BigOperators

/-- Sites of the torus `(ℤ/Lℤ)^d`. -/
abbrev Tor (d L : ℕ) : Type := Fin d → ZMod L

/-- The point `c + v`. -/
def torPt {d L : ℕ} (c : Tor d L) (v : Fin d → ℕ) : Tor d L := fun j => c j + (v j : ZMod L)

/-- The integer points of the box `∏ [0, m_j)`. -/
def boxPts {d : ℕ} (m : Fin d → ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun j => Finset.range (m j)

private lemma circ : ∃ P Q : ℝ → ℝ, (∀ u, P u ^ 2 + Q u ^ 2 = 1) ∧ P 0 = 0 ∧ Q 0 = 1 ∧ P 1 = 1 ∧ Q 1 = 0 ∧
    ∀ u v, (P v - P u) ^ 2 + (Q v - Q u) ^ 2 ≤ 4 * (v - u) ^ 2 := by
  refine ⟨fun u => 2 * u / (1 + u ^ 2), fun u => (1 - u ^ 2) / (1 + u ^ 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have h : (1 + u ^ 2) ≠ 0 := by positivity
    show (2 * u / (1 + u ^ 2)) ^ 2 + ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h)]
    ring1
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro u v
    have h : (1 + u ^ 2) ≠ 0 := by positivity
    have h' : (1 + v ^ 2) ≠ 0 := by positivity
    have e : (2 * v / (1 + v ^ 2) - 2 * u / (1 + u ^ 2)) ^ 2
        + ((1 - v ^ 2) / (1 + v ^ 2) - (1 - u ^ 2) / (1 + u ^ 2)) ^ 2
        = 4 * (v - u) ^ 2 / ((1 + u ^ 2) * (1 + v ^ 2)) := by
      rw [div_sub_div _ _ h' h, div_sub_div _ _ h' h, div_pow, div_pow, ← add_div,
        div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h' h)) (mul_ne_zero h h')]
      ring1
    show (2 * v / (1 + v ^ 2) - 2 * u / (1 + u ^ 2)) ^ 2
        + ((1 - v ^ 2) / (1 + v ^ 2) - (1 - u ^ 2) / (1 + u ^ 2)) ^ 2 ≤ 4 * (v - u) ^ 2
    rw [e]
    apply div_le_self (by positivity)
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg (sq_nonneg u) (sq_nonneg v)]

private lemma two_sum {n : ℕ} (k q : Fin n) (h : q ≠ k) (A B : ℝ) :
    ∑ i, (A * (if i = k then 1 else 0) + B * (if i = q then 1 else 0)) ^ 2 = A ^ 2 + B ^ 2 := by
  have e : ∀ i : Fin n, (A * (if i = k then 1 else 0) + B * (if i = q then 1 else 0)) ^ 2
      = (if i = k then A ^ 2 else 0) + (if i = q then B ^ 2 else 0) := by
    intro i
    by_cases h1 : i = k
    · simp [h1, Ne.symm h]
    · by_cases h2 : i = q
      · simp [h2, h]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib]
  simp

private lemma K_spec (S N p : ℕ) (hS : 0 < S) :
    min (p / S) N * S ≤ p ∧ (min (p / S) N < N → p < min (p / S) N * S + S) := by
  constructor
  · exact le_trans (Nat.mul_le_mul_right S (min_le_left _ _)) (Nat.div_mul_le_self p S)
  · intro h
    have h1 : min (p / S) N = p / S := by omega
    rw [h1]
    have := (Nat.div_lt_iff_lt_mul hS).1 (Nat.lt_succ_self (p / S))
    rwa [Nat.succ_mul] at this

private lemma K_uniq (S N p k k' : ℕ) (hk : k ≤ N) (hk' : k' ≤ N) (h1 : k * S ≤ p) (h1' : k' * S ≤ p)
    (h2 : k < N → p < k * S + S) (h2' : k' < N → p < k' * S + S) : k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · have := h2 (by omega)
    have h3 := Nat.mul_le_mul_right S (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h3
    omega
  · exact h
  · have := h2' (by omega)
    have h3 := Nat.mul_le_mul_right S (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h3
    omega

/-- The combinatorial state: every point is in an interval `k x` at the distance `r x` from its start; `q x` is the
preceding interval. -/
private lemma state (S N L : ℕ) [NeZero L] (hS : 0 < S) (hN : 1 ≤ N) (h1 : N * S + S ≤ L) (h2 : L ≤ N * S + 2 * S) :
    ∃ (a b : Fin (N + 1) → ℕ) (k q : ZMod L → Fin (N + 1)) (r : ZMod L → ℕ),
      (∑ i, b i = L) ∧ (∀ i, S ≤ b i ∧ b i ≤ 2 * S) ∧ (∀ x, q x ≠ k x) ∧
      (∀ x, r x < b (k x) ∧ x = (a (k x) : ZMod L) + (r x : ZMod L)) ∧
      (∀ x, x = (a (q x) : ZMod L) + ((b (q x) + r x : ℕ) : ZMod L)) ∧
      (∀ x, (k (x + 1) = k x ∧ q (x + 1) = q x ∧ r (x + 1) = r x + 1) ∨
        (r (x + 1) = 0 ∧ q (x + 1) = k x ∧ S ≤ r x + 1)) := by
  have hKN : ∀ p, min (p / S) N < N + 1 := fun p => Nat.lt_succ_of_le (min_le_right _ _)
  have hPN : ∀ p, (if min (p / S) N = 0 then N else min (p / S) N - 1) < N + 1 := by
    intro p
    have := hKN p
    split_ifs <;> omega
  refine ⟨fun i => (i : ℕ) * S, fun i => if (i : ℕ) < N then S else L - N * S,
    fun x => ⟨min (x.val / S) N, hKN _⟩,
    fun x => ⟨if min (x.val / S) N = 0 then N else min (x.val / S) N - 1, hPN _⟩,
    fun x => x.val - min (x.val / S) N * S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp
    omega
  · intro i
    try dsimp only
    split_ifs <;> omega
  · intro x h
    have h' := congrArg Fin.val h
    try dsimp only at h'
    have h6 := hKN x.val
    split_ifs at h' <;> omega
  · intro x
    obtain ⟨h3, h4⟩ := K_spec S N x.val hS
    have h5 := ZMod.val_lt x
    have h6 := hKN x.val
    show (x.val - min (x.val / S) N * S < if min (x.val / S) N < N then S else L - N * S) ∧
      x = ((min (x.val / S) N * S : ℕ) : ZMod L) + ((x.val - min (x.val / S) N * S : ℕ) : ZMod L)
    obtain ⟨k, hkdef⟩ : ∃ k, k = min (x.val / S) N := ⟨_, rfl⟩
    rw [← hkdef] at h3 h4 h6 ⊢
    constructor
    · split_ifs with h
      · have := h4 h
        omega
      · have hk : k = N := by omega
        rw [hk] at h3 ⊢
        omega
    · rw [← Nat.cast_add, Nat.add_sub_cancel' h3, ZMod.natCast_zmod_val]
  · intro x
    obtain ⟨h3, h4⟩ := K_spec S N x.val hS
    have h6 := hKN x.val
    show x = (((if min (x.val / S) N = 0 then N else min (x.val / S) N - 1) * S : ℕ) : ZMod L)
      + (((if (if min (x.val / S) N = 0 then N else min (x.val / S) N - 1) < N then S else L - N * S)
        + (x.val - min (x.val / S) N * S) : ℕ) : ZMod L)
    obtain ⟨k, hkdef⟩ : ∃ k, k = min (x.val / S) N := ⟨_, rfl⟩
    rw [← hkdef] at h3 h4 h6 ⊢
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · have ea : (if k = 0 then N else k - 1) = N := ite_eq_left h0
      have e : N * S + (L - N * S + (x.val - k * S)) = L + x.val := by
        rw [h0, Nat.zero_mul]
        omega
      rw [ea, ite_eq_right (lt_irrefl N), ← Nat.cast_add, e, Nat.cast_add, ZMod.natCast_self, zero_add,
        ZMod.natCast_zmod_val]
    · have ea : (if k = 0 then N else k - 1) = k - 1 := ite_eq_right (by omega)
      have hj : k - 1 < N := by omega
      have e0 : k * S = (k - 1) * S + S := by
        obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [hj, Nat.add_sub_cancel, Nat.succ_mul]
      have e : (k - 1) * S + (S + (x.val - k * S)) = x.val := by omega
      rw [ea, ite_eq_left hj, ← Nat.cast_add, e, ZMod.natCast_zmod_val]
  · intro x
    obtain ⟨h3, h4⟩ := K_spec S N x.val hS
    have h5 := ZMod.val_lt x
    have h6 := hKN x.val
    have hv : (x + 1).val = (x.val + 1) % L := by
      have h7 : x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [h7, ZMod.val_natCast]
    obtain ⟨h3', h4'⟩ := K_spec S N (x + 1).val hS
    have h6' := hKN (x + 1).val
    try dsimp only
    simp only [Fin.mk.injEq]
    obtain ⟨k, hkdef⟩ : ∃ k, k = min (x.val / S) N := ⟨_, rfl⟩
    obtain ⟨k', hkdef'⟩ : ∃ k', k' = min ((x + 1).val / S) N := ⟨_, rfl⟩
    rw [← hkdef] at h3 h4 h6 ⊢
    rw [← hkdef'] at h3' h4' h6' ⊢
    rcases Nat.lt_or_ge (x.val + 1) L with hL | hL
    · rw [Nat.mod_eq_of_lt hL] at hv
      rw [hv] at h3' h4' ⊢
      by_cases hc : k < N → x.val + 1 < k * S + S
      · left
        have hkk : k' = k := K_uniq S N _ k' k (by omega) (by omega) h3' (by omega) h4' hc
        rw [hkk]
        refine ⟨rfl, rfl, ?_⟩
        omega
      · right
        obtain ⟨hc1, hc2⟩ := Classical.not_imp.1 hc
        have hc3 := h4 hc1
        have e : (k + 1) * S = k * S + S := Nat.succ_mul k S
        have hkk : k' = k + 1 :=
          K_uniq S N _ k' (k + 1) (by omega) (by omega) h3' (by omega) h4' (by omega)
        rw [hkk]
        refine ⟨by omega, by simp, by omega⟩
    · have hL' : x.val + 1 = L := by omega
      rw [hL', Nat.mod_self] at hv
      rw [hv] at h3' h4' ⊢
      right
      have hk' : k' = 0 := K_uniq S N _ k' 0 (by omega) (by omega) h3' (by omega) h4' (by omega)
      have hk : k = N := K_uniq S N _ k N (by omega) le_rfl h3 (by omega) h4 (by omega)
      rw [hk', hk]
      refine ⟨by omega, by simp, by omega⟩

private lemma one_dim (s S L : ℕ) [NeZero L] (hs : 1 ≤ s) (hS : 4 * s ≤ S) (hL : 2 * S ≤ L) :
    ∃ (n : ℕ) (a b : Fin n → ℕ) (ζ : Fin n → ZMod L → ℝ), n * S ≤ L ∧ (∑ i, b i = L) ∧ (∀ i, b i ≤ 2 * S) ∧
      (∀ i x, ζ i x ≠ 0 → ∃ v : ℕ, 1 ≤ v ∧ v + 1 < b i + s + 1 ∧ x = (a i : ZMod L) + (v : ZMod L)) ∧
      (∀ x, ∑ i, ζ i x ^ 2 = 1) ∧ (∀ x, ∑ i, (ζ i (x + 1) - ζ i x) ^ 2 ≤ 4 / (s : ℝ) ^ 2) := by
  have hS0 : 0 < S := by omega
  have hd2 : 2 ≤ L / S := (Nat.le_div_iff_mul_le hS0).2 hL
  obtain ⟨N, hN⟩ : ∃ N, L / S = N + 1 := ⟨L / S - 1, by omega⟩
  have h1 : (N + 1) * S ≤ L := by
    rw [← hN]
    exact Nat.div_mul_le_self L S
  have h2 : L < (N + 1 + 1) * S := (Nat.div_lt_iff_lt_mul hS0).1 (by omega)
  have h1' : N * S + S ≤ L := by rwa [Nat.succ_mul] at h1
  have h2' : L ≤ N * S + 2 * S := by
    rw [Nat.succ_mul, Nat.succ_mul] at h2
    omega
  obtain ⟨a, b, k, q, r, hb, hbS, hqk, hk, hq, hst⟩ := state S N L hS0 (by omega) h1' h2'
  obtain ⟨P, Q, hPQ, hP0, hQ0, hP1, hQ1, hlip⟩ := circ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨u, hu⟩ : ∃ u : ZMod L → ℝ, ∀ x, u x = min ((r x : ℝ) / s) 1 :=
    ⟨fun x => min ((r x : ℝ) / s) 1, fun _ => rfl⟩
  have hu1 : ∀ x, s ≤ r x → u x = 1 := by
    intro x hx
    have h3 : (1 : ℝ) ≤ (r x : ℝ) / s := by
      rw [le_div_iff₀ hs0, one_mul]
      exact_mod_cast hx
    rw [hu]
    exact min_eq_right h3
  have hu0 : ∀ x, r x = 0 → u x = 0 := by
    intro x hx
    rw [hu, hx]
    simp
  refine ⟨N + 1, a, b, fun i x => P (u x) * (if i = k x then 1 else 0) + Q (u x) * (if i = q x then 1 else 0),
    h1, hb, fun i => (hbS i).2, ?_, ?_, ?_⟩
  · intro i x hne
    by_cases hi : i = k x
    · by_cases hr : r x = 0
      · exfalso
        apply hne
        have h3 : i ≠ q x := fun h => hqk x (h.symm.trans hi)
        simp [hu0 x hr, hP0, h3]
      · refine ⟨r x, by omega, ?_, ?_⟩
        · have := (hk x).1
          rw [hi]
          omega
        · rw [hi]
          exact (hk x).2
    · by_cases hi' : i = q x
      · by_cases hr : s ≤ r x
        · exfalso
          apply hne
          simp [hu1 x hr, hQ1, hi]
        · have := (hbS i).1
          refine ⟨b i + r x, by omega, by omega, ?_⟩
          rw [hi']
          exact hq x
      · exact (hne (by simp [hi, hi'])).elim
  · intro x
    exact (two_sum (k x) (q x) (hqk x) (P (u x)) (Q (u x))).trans (hPQ (u x))
  · intro x
    try dsimp only
    rcases hst x with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · rw [e1, e2]
      have e4 : ∀ i, (P (u (x + 1)) * (if i = k x then 1 else 0) + Q (u (x + 1)) * (if i = q x then 1 else 0)
          - (P (u x) * (if i = k x then 1 else 0) + Q (u x) * (if i = q x then 1 else 0))) ^ 2
          = ((P (u (x + 1)) - P (u x)) * (if i = k x then 1 else 0)
            + (Q (u (x + 1)) - Q (u x)) * (if i = q x then 1 else 0)) ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => e4 i, two_sum (k x) (q x) (hqk x)]
      refine (hlip _ _).trans ?_
      have h3 : |u (x + 1) - u x| ≤ 1 / (s : ℝ) := by
        rw [hu, hu, e3]
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        have h5 : ((r x + 1 : ℕ) : ℝ) / s - (r x : ℝ) / s = 1 / s := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        have h6 : (0 : ℝ) < 1 / s := by positivity
        rw [h5, sub_self, abs_zero, abs_of_pos h6]
        exact max_le le_rfl h6.le
      have h4 : (u (x + 1) - u x) ^ 2 ≤ (1 / (s : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      calc 4 * (u (x + 1) - u x) ^ 2 ≤ 4 * (1 / (s : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left h4 (by norm_num)
        _ = 4 / (s : ℝ) ^ 2 := by ring
    · rw [hu0 _ e1, hu1 x (by omega), e2, hP0, hQ0, hP1, hQ1]
      exact le_of_eq_of_le (Finset.sum_eq_zero fun i _ => by ring) (by positivity)

private lemma sum_prod_pi {d n : ℕ} (f : Fin d → Fin n → ℝ) :
    ∑ α : Fin d → Fin n, ∏ j, f j (α j) = ∏ j, ∑ i, f j i := by
  have h := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin n))) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

private lemma prod_diff {d n : ℕ} (a : Fin d) (f g : Fin d → Fin n → ℝ) (hfg : ∀ j, j ≠ a → f j = g j)
    (hg : ∀ j, ∑ i, g j i ^ 2 = 1) :
    ∑ α : Fin d → Fin n, (∏ j, f j (α j) - ∏ j, g j (α j)) ^ 2 = ∑ i, (f a i - g a i) ^ 2 := by
  have e : ∀ α : Fin d → Fin n, (∏ j, f j (α j) - ∏ j, g j (α j)) ^ 2
      = ∏ j, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) := by
    intro α
    have p1 : ∏ j, f j (α j) = f a (α a) * ∏ j ∈ Finset.univ.erase a, f j (α j) :=
      (Finset.mul_prod_erase Finset.univ (fun j => f j (α j)) (Finset.mem_univ a)).symm
    have p2 : ∏ j, g j (α j) = g a (α a) * ∏ j ∈ Finset.univ.erase a, g j (α j) :=
      (Finset.mul_prod_erase Finset.univ (fun j => g j (α j)) (Finset.mem_univ a)).symm
    have p3 : ∏ j, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2)
        = (if a = a then (f a (α a) - g a (α a)) ^ 2 else g a (α a) ^ 2)
          * ∏ j ∈ Finset.univ.erase a, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) :=
      (Finset.mul_prod_erase Finset.univ
        (fun j => if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) (Finset.mem_univ a)).symm
    have e1 : ∏ j ∈ Finset.univ.erase a, f j (α j) = ∏ j ∈ Finset.univ.erase a, g j (α j) :=
      Finset.prod_congr rfl fun j hj => by rw [hfg j (Finset.ne_of_mem_erase hj)]
    have e2 : ∏ j ∈ Finset.univ.erase a, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2)
        = (∏ j ∈ Finset.univ.erase a, g j (α j)) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [p3, e2, p1, p2, e1, ite_eq_left rfl]
    ring
  have e' : ∑ α : Fin d → Fin n, ∏ j, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2)
      = ∏ j, ∑ i, (if j = a then (f j i - g j i) ^ 2 else g j i ^ 2) :=
    sum_prod_pi fun j i => if j = a then (f j i - g j i) ^ 2 else g j i ^ 2
  rw [Finset.sum_congr rfl fun α _ => e α, e', Finset.prod_eq_single a]
  · exact Finset.sum_congr rfl fun i _ => ite_eq_left rfl
  · intro j _ hj
    simp only [ite_eq_right hj]
    exact hg j
  · intro h
    exact absurd (Finset.mem_univ a) h

private lemma pow_bound (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (d : ℕ) : (1 + y) ^ d ≤ 1 + 3 ^ d * y := by
  induction d with
  | zero => simp [h0]
  | succ d ih =>
    have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    have h4 : (3 : ℝ) ^ d * (y * y) ≤ 3 ^ d * y :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h5 : y ≤ 3 ^ d * y := le_mul_of_one_le_left h0 h3
    have h6 : (3 : ℝ) ^ (d + 1) * y = 3 * (3 ^ d * y) := by ring
    calc (1 + y) ^ (d + 1) = (1 + y) ^ d * (1 + y) := pow_succ _ _
      _ ≤ (1 + 3 ^ d * y) * (1 + y) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + y + 3 ^ d * y + 3 ^ d * (y * y) := by ring
      _ ≤ 1 + 3 ^ (d + 1) * y := by
        rw [h6]
        linarith

/-- The choice of the translation. -/
private lemma translate (d L n : ℕ) [NeZero L] (a m : Fin n → ℕ) (W : Tor d L → ℝ) (hW : ∀ x, 0 ≤ W x) (δ : ℝ)
    (h : ((∑ i, m i : ℕ) : ℝ) ^ d ≤ (L : ℝ) ^ d * (1 + δ)) :
    ∃ t : Tor d L, ∑ α : Fin d → Fin n, ∑ v ∈ boxPts (fun j => m (α j)),
      W (torPt (fun j => (a (α j) : ZMod L) + t j) v) ≤ (1 + δ) * ∑ x, W x := by
  have hne : (Finset.univ : Finset (Tor d L)).Nonempty := ⟨(fun _ => 0 : Tor d L), Finset.mem_univ _⟩
  have e1 : ∀ (α : Fin d → Fin n) (v : Fin d → ℕ),
      ∑ t : Tor d L, W (torPt (fun j => (a (α j) : ZMod L) + t j) v) = ∑ x, W x := by
    intro α v
    refine Fintype.sum_equiv
      (Equiv.addRight ((fun j => (a (α j) : ZMod L) + (v j : ZMod L)) : Tor d L)) _ _ fun t => ?_
    refine congrArg W (funext fun j => ?_)
    show (a (α j) : ZMod L) + t j + (v j : ZMod L) = t j + ((a (α j) : ZMod L) + (v j : ZMod L))
    ring
  have e3 : ∀ α : Fin d → Fin n, ∑ t : Tor d L, ∑ v ∈ boxPts (fun j => m (α j)),
      W (torPt (fun j => (a (α j) : ZMod L) + t j) v) = (∏ j, (m (α j) : ℝ)) * ∑ x, W x := by
    intro α
    have hc : ((boxPts (fun j => m (α j))).card : ℝ) = ∏ j, (m (α j) : ℝ) := by
      simp [boxPts, Fintype.card_piFinset]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ => e1 α v, Finset.sum_const, nsmul_eq_mul, hc]
  have e5 : ∑ α : Fin d → Fin n, ∏ j, (m (α j) : ℝ) = ((∑ i, m i : ℕ) : ℝ) ^ d := by
    refine (sum_prod_pi fun (_ : Fin d) (i : Fin n) => (m i : ℝ)).trans ?_
    simp
  have e2 : ∑ t : Tor d L, ∑ α : Fin d → Fin n, ∑ v ∈ boxPts (fun j => m (α j)),
      W (torPt (fun j => (a (α j) : ZMod L) + t j) v)
      = ((∑ i, m i : ℕ) : ℝ) ^ d * ∑ x, W x := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun α _ => e3 α, ← Finset.sum_mul, e5]
  have e4 : ((Fintype.card (Tor d L) : ℕ) : ℝ) = (L : ℝ) ^ d := by
    simp [Tor, ZMod.card]
  have key : ∑ t : Tor d L, ∑ α : Fin d → Fin n, ∑ v ∈ boxPts (fun j => m (α j)),
      W (torPt (fun j => (a (α j) : ZMod L) + t j) v) ≤ ∑ _t : Tor d L, (1 + δ) * ∑ x, W x := by
    rw [e2, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, e4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun x _ => hW x)
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le hne key
  exact ⟨t, ht⟩

/-- The boxes have together only a little more points than the torus. -/
private lemma volume (d s S T L n : ℕ) (b : Fin n → ℕ) (δ : ℝ) (hδ : 0 < δ) (hT4 : 4 ≤ T) (hT0 : (0 : ℝ) < T)
    (hTδ : (2 * 3 ^ d / δ : ℝ) ≤ (T : ℝ)) (hs : 1 ≤ s) (hSdef : S = s * T) (hn : n * S ≤ L)
    (hb : ∑ i, b i = L) :
    ((∑ i, (b i + s + 1) : ℕ) : ℝ) ^ d ≤ (L : ℝ) ^ d * (1 + δ) := by
  have e1 : ∑ i, (b i + s + 1) = L + n * (s + 1) := by
    simp only [add_assoc]
    rw [Finset.sum_add_distrib, hb]
    simp
  have e2 : ((L + n * (s + 1) : ℕ) : ℝ) ≤ L * (1 + 2 / T) := by
    have h1 : (n : ℝ) * S ≤ L := by exact_mod_cast hn
    have hs3 : (s : ℝ) + 1 ≤ 2 * s := by
      have h7 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have h2 : (n : ℝ) * (s + 1) ≤ n * (2 * s) := mul_le_mul_of_nonneg_left hs3 (Nat.cast_nonneg n)
    have hTT : (T : ℝ) * (2 / T) = 2 := by
      have h8 : (T : ℝ) ≠ 0 := hT0.ne'
      field_simp
    have h3 : (n : ℝ) * (2 * s) = (n : ℝ) * S * (2 / T) := by
      have h9 : (S : ℝ) = s * T := by exact_mod_cast hSdef
      calc (n : ℝ) * (2 * s) = n * s * 2 := by ring
        _ = n * s * (T * (2 / T)) := by rw [hTT]
        _ = (n : ℝ) * S * (2 / T) := by rw [h9]; ring
    have h4 : (n : ℝ) * S * (2 / T) ≤ L * (2 / T) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h5 : ((L + n * (s + 1) : ℕ) : ℝ) = (L : ℝ) + n * (s + 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h6 : (L : ℝ) * (1 + 2 / T) = L + L * (2 / T) := by ring
    rw [h5, h6]
    linarith
  rw [e1]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) e2 d).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : (2 : ℝ) / T ≤ 1 := by
    rw [div_le_one hT0]
    exact_mod_cast (by omega : 2 ≤ T)
  refine (pow_bound (2 / T) (by positivity) h1 d).trans ?_
  have h2 : (3 : ℝ) ^ d * (2 / T) ≤ δ := by
    rw [div_le_iff₀ hδ] at hTδ
    rw [← mul_div_assoc, div_le_iff₀ hT0]
    linarith
  linarith

private lemma sq_sum {d L n : ℕ} (ζ : Fin n → ZMod L → ℝ) (hsq : ∀ x, ∑ i, ζ i x ^ 2 = 1) (y : Fin d → ZMod L) :
    ∑ α : Fin d → Fin n, (∏ j, ζ (α j) (y j)) ^ 2 = 1 := by
  have h1 : ∀ α : Fin d → Fin n, (∏ j, ζ (α j) (y j)) ^ 2 = ∏ j, ζ (α j) (y j) ^ 2 :=
    fun α => (Finset.prod_pow _ _ _).symm
  rw [Finset.sum_congr rfl fun α _ => h1 α]
  refine (sum_prod_pi fun j i => ζ i (y j) ^ 2).trans ?_
  exact Finset.prod_eq_one fun j _ => hsq _

private lemma diff_sum {d L n : ℕ} (ζ : Fin n → ZMod L → ℝ) (hsq : ∀ x, ∑ i, ζ i x ^ 2 = 1) (κ : ℝ)
    (hdiff : ∀ x, ∑ i, (ζ i (x + 1) - ζ i x) ^ 2 ≤ κ) (c : Fin d) (y z : Fin d → ZMod L)
    (hz : ∀ j, j ≠ c → z j = y j) (hzc : z c = y c + 1) :
    ∑ α : Fin d → Fin n, (∏ j, ζ (α j) (z j) - ∏ j, ζ (α j) (y j)) ^ 2 ≤ κ := by
  have h := prod_diff c (fun j i => ζ i (z j)) (fun j i => ζ i (y j))
    (fun j hj => by simp only [hz j hj]) (fun j => hsq (y j))
  have h' := hdiff (y c)
  rw [← hzc] at h'
  exact h.le.trans h'

/-- The functions `x ↦ ∏ ζ (x j - t j)`, for a general finite index. -/
private def prodFn {d L n : ℕ} (ζ : Fin n → ZMod L → ℝ) (t : Tor d L) (α : Fin d → Fin n) (x : Tor d L) : ℝ :=
  ∏ j, ζ (α j) (x j - t j)

private lemma prodFn_supp {d L n s : ℕ} (a b : Fin n → ℕ) (ζ : Fin n → ZMod L → ℝ)
    (hsupp : ∀ i x, ζ i x ≠ 0 → ∃ v : ℕ, 1 ≤ v ∧ v + 1 < b i + s + 1 ∧ x = (a i : ZMod L) + (v : ZMod L))
    (t : Tor d L) (α : Fin d → Fin n) (x : Tor d L) (hx : prodFn ζ t α x ≠ 0) :
    ∃ v : Fin d → ℕ, (∀ j, 1 ≤ v j ∧ v j + 1 < b (α j) + s + 1) ∧
      x = torPt (fun j => (a (α j) : ZMod L) + t j) v := by
  have h1 : ∀ j, ∃ v : ℕ, 1 ≤ v ∧ v + 1 < b (α j) + s + 1 ∧
      x j - t j = (a (α j) : ZMod L) + (v : ZMod L) := fun j =>
    hsupp (α j) (x j - t j) (Finset.prod_ne_zero_iff.1 hx j (Finset.mem_univ j))
  choose v hv using h1
  refine ⟨v, fun j => ⟨(hv j).1, (hv j).2.1⟩, ?_⟩
  funext j
  show x j = (a (α j) : ZMod L) + t j + (v j : ZMod L)
  exact (sub_eq_iff_eq_add.1 (hv j).2.2).trans (by ring)

private lemma prodFn_step {d L n : ℕ} (ζ : Fin n → ZMod L → ℝ) (hsq : ∀ x, ∑ i, ζ i x ^ 2 = 1) (κ : ℝ)
    (hdiff : ∀ x, ∑ i, (ζ i (x + 1) - ζ i x) ^ 2 ≤ κ) (t x : Tor d L) (c : Fin d) :
    ∑ α : Fin d → Fin n, (prodFn ζ t α (x + Pi.single c 1) - prodFn ζ t α x) ^ 2 ≤ κ := by
  obtain ⟨x', hx'⟩ : ∃ x' : Tor d L, x' = x + Pi.single c 1 := ⟨_, rfl⟩
  have h1 : ∀ j, j ≠ c → x' j - t j = x j - t j := by
    intro j hj
    rw [hx', Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
  have h2 : x' c - t c = x c - t c + 1 := by
    rw [hx', Pi.add_apply, Pi.single_eq_same]
    ring
  rw [← hx']
  unfold prodFn
  exact diff_sum ζ hsq κ hdiff c (fun j => x j - t j) (fun j => x' j - t j) h1 h2

/-- Any finite index can be replaced by `Fin n`. -/
private lemma reindex {ι : Type} [Fintype ι] {d L : ℕ} [NeZero L] (W : Tor d L → ℝ) (M : ℕ) (κ R : ℝ)
    (c : ι → Tor d L) (m : ι → Fin d → ℕ) (η : ι → Tor d L → ℝ) (hM : 2 * M + 2 ≤ L) (hm : ∀ α j, m α j ≤ M)
    (hsupp : ∀ α x, η α x ≠ 0 → ∃ v : Fin d → ℕ, (∀ j, 1 ≤ v j ∧ v j + 1 < m α j) ∧ x = torPt (c α) v)
    (hsq : ∀ x, ∑ α, η α x ^ 2 = 1)
    (hdiff : ∀ x a, ∑ α, (η α (x + Pi.single a 1) - η α x) ^ 2 ≤ κ)
    (hsum : ∑ α, ∑ v ∈ boxPts (m α), W (torPt (c α) v) ≤ R) :
    ∃ (n M : ℕ) (c : Fin n → Tor d L) (m : Fin n → Fin d → ℕ) (η : Fin n → Tor d L → ℝ),
      2 * M + 2 ≤ L ∧ (∀ α j, m α j ≤ M) ∧
      (∀ α x, η α x ≠ 0 → ∃ v : Fin d → ℕ, (∀ j, 1 ≤ v j ∧ v j + 1 < m α j) ∧ x = torPt (c α) v) ∧
      (∀ x, ∑ α, η α x ^ 2 = 1) ∧
      (∀ x a, ∑ α, (η α (x + Pi.single a 1) - η α x) ^ 2 ≤ κ) ∧
      ∑ α, ∑ v ∈ boxPts (m α), W (torPt (c α) v) ≤ R := by
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card ι) ≃ ι) := ⟨(Fintype.equivFin ι).symm⟩
  refine ⟨Fintype.card ι, M, fun β => c (e β), fun β => m (e β), fun β => η (e β), hM, fun β => hm (e β),
    fun β => hsupp (e β), fun x => ?_, fun x a => ?_, ?_⟩
  · exact (Equiv.sum_comp e fun α => η α x ^ 2).trans (hsq x)
  · exact (Equiv.sum_comp e fun α => (η α (x + Pi.single a 1) - η α x) ^ 2).le.trans (hdiff x a)
  · exact (Equiv.sum_comp e fun α => ∑ v ∈ boxPts (m α), W (torPt (c α) v)).le.trans hsum

/-- The size of the steps. -/
private lemma step_size (s δ ε : ℝ) (hs0 : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hδε : 0 < δ * ε)
    (hs1 : 2 / (δ * ε) ≤ s) : 4 / s ^ 2 ≤ δ * ε ^ 2 := by
  rw [div_le_iff₀ (pow_pos hs0 2)]
  rw [div_le_iff₀ hδε] at hs1
  have h3 : (2 : ℝ) ^ 2 ≤ (s * (δ * ε)) ^ 2 := pow_le_pow_left₀ (by norm_num) hs1 2
  have h4 : (s * (δ * ε)) ^ 2 = δ * (δ * ε ^ 2 * s ^ 2) := by ring
  have h5 : δ * (δ * ε ^ 2 * s ^ 2) ≤ 1 * (δ * ε ^ 2 * s ^ 2) :=
    mul_le_mul_of_nonneg_right hδ' (by positivity)
  rw [h4] at h3
  linarith

/-- A partition of unity on the torus: the squares of the functions `η α` add up to one, their differences are small,
each is supported in a box with sides at most `M < L / 2`, one step away from its upper faces, and for a given weight
`W ≥ 0` the boxes cover the torus only a little more than once on the average. -/
theorem windows (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) : ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (ε : ℝ) (L : ℕ) [NeZero L] (W : Tor d L → ℝ), 0 < ε → ε ≤ 1 → C₁ / ε ≤ L → (∀ x, 0 ≤ W x) →
    ∃ (n M : ℕ) (c : Fin n → Tor d L) (m : Fin n → Fin d → ℕ) (η : Fin n → Tor d L → ℝ),
      2 * M + 2 ≤ L ∧ (∀ α j, m α j ≤ M) ∧
      (∀ α x, η α x ≠ 0 → ∃ v : Fin d → ℕ, (∀ j, 1 ≤ v j ∧ v j + 1 < m α j) ∧ x = torPt (c α) v) ∧
      (∀ x, ∑ α, η α x ^ 2 = 1) ∧
      (∀ x a, ∑ α, (η α (x + Pi.single a 1) - η α x) ^ 2 ≤ δ * ε ^ 2) ∧
      ∑ α, ∑ v ∈ boxPts (m α), W (torPt (c α) v) ≤ (1 + δ) * ∑ x, W x := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈(2 * 3 ^ d / δ : ℝ)⌉₊ + 4 := ⟨_, rfl⟩
  have hT4 : 4 ≤ T := by omega
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hTδ : (2 * 3 ^ d / δ : ℝ) ≤ (T : ℝ) := by
    have h1 := Nat.le_ceil (2 * 3 ^ d / δ : ℝ)
    have h2 : ((⌈(2 * 3 ^ d / δ : ℝ)⌉₊ : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (by omega : ⌈(2 * 3 ^ d / δ : ℝ)⌉₊ ≤ T)
    exact h1.trans h2
  refine ⟨3 / δ * (4 * T + 6), by positivity, ?_⟩
  intro ε L _ W hε hε1 hL hW
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = ⌈2 / (δ * ε)⌉₊ := ⟨_, rfl⟩
  have hδε : 0 < δ * ε := mul_pos hδ hε
  have hδε1 : δ * ε ≤ 1 := by nlinarith
  have hs1 : 2 / (δ * ε) ≤ (s : ℝ) := by
    rw [hsdef]
    exact Nat.le_ceil _
  have hpos : 0 < 2 / (δ * ε) := by positivity
  have hs2 : (s : ℝ) ≤ 3 / (δ * ε) := by
    have h1 : (s : ℝ) < 2 / (δ * ε) + 1 := by
      rw [hsdef]
      exact Nat.ceil_lt_add_one hpos.le
    have h2 : 1 ≤ 1 / (δ * ε) := by rwa [le_div_iff₀ hδε, one_mul]
    have h3 : 3 / (δ * ε) = 2 / (δ * ε) + 1 / (δ * ε) := by ring
    linarith
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le hpos hs1
  have hs' : 0 < s := by exact_mod_cast hs0
  have hs : 1 ≤ s := hs'
  have hLs : s * (4 * T + 6) ≤ L := by
    have h1 : (s : ℝ) * (4 * T + 6) ≤ 3 / (δ * ε) * (4 * T + 6) :=
      mul_le_mul_of_nonneg_right hs2 (by positivity)
    have h2 : 3 / (δ * ε) * (4 * T + 6) = 3 / δ * (4 * T + 6) / ε := by ring
    have h3 : (s : ℝ) * (4 * T + 6) ≤ L := h1.trans (h2.le.trans hL)
    exact_mod_cast h3
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ, S = s * T := ⟨_, rfl⟩
  have hLs' : 4 * S + 6 * s ≤ L := by
    have h1 : s * (4 * T + 6) = 4 * S + 6 * s := by
      rw [hSdef]
      ring
    rwa [h1] at hLs
  have hS4 : 4 * s ≤ S := by
    rw [hSdef, mul_comm 4 s]
    exact Nat.mul_le_mul_left s hT4
  obtain ⟨n, a, b, ζ, hn, hb, hbS, hsupp, hsq, hdiff⟩ := one_dim s S L hs hS4 (by omega)
  have hvol := volume d s S T L n b δ hδ hT4 hT0 hTδ hs hSdef hn hb
  obtain ⟨t, ht⟩ := translate d L n a (fun i => b i + s + 1) W hW δ hvol
  refine reindex W (2 * S + s + 1) (δ * ε ^ 2) ((1 + δ) * ∑ x, W x)
    (fun (α : Fin d → Fin n) j => (a (α j) : ZMod L) + t j) (fun α j => b (α j) + s + 1) (prodFn ζ t)
    (by omega) ?_ (prodFn_supp a b ζ hsupp t) (fun x => sq_sum ζ hsq fun j => x j - t j) ?_ ht
  · intro α j
    have := hbS (α j)
    show b (α j) + s + 1 ≤ 2 * S + s + 1
    omega
  · intro x c
    exact (prodFn_step ζ hsq _ hdiff t x c).trans (step_size s δ ε hs0 hδ hδ' hδε hs1)

end HubbardDoping.Body
