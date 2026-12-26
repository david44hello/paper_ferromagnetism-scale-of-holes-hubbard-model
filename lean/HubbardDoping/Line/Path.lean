-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Closing the dropped bonds of a path -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Line

open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma ps_sum_supp (f : ℕ → ℝ) (c : ℝ) (t : ℕ) (hc : 0 ≤ c) (h1 : ∀ n, n < t → f n ≤ c)
    (h2 : ∀ n, t ≤ n → f n ≤ 0) (N : ℕ) : ∑ n ∈ Finset.range N, f n ≤ (t : ℝ) * c := by
  have key : ∑ n ∈ Finset.range N, f n ≤ ((min N t : ℕ) : ℝ) * c := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.lt_or_ge N t with h | h
      · rw [min_eq_left (by omega : N + 1 ≤ t)]
        rw [min_eq_left (by omega : N ≤ t)] at ih
        have h3 := h1 N h
        push_cast
        linarith
      · rw [min_eq_right (by omega : t ≤ N + 1)]
        rw [min_eq_right h] at ih
        have h3 := h2 N h
        linarith
  have h4 : ((min N t : ℕ) : ℝ) ≤ t := by exact_mod_cast min_le_right N t
  exact key.trans (mul_le_mul_of_nonneg_right h4 hc)

private lemma ps_ramp (t : ℕ) (ht : 1 ≤ t) : ∃ r : ℕ → ℝ, r 0 = 1 ∧ (∀ n, t ≤ n → r n = 0) ∧
    (∀ n, n ≤ t → r n = 1 - (n : ℝ) / t) := by
  have ht0 : (t : ℝ) ≠ 0 := by
    have : t ≠ 0 := by omega
    exact_mod_cast this
  refine ⟨fun n => if n < t then 1 - (n : ℝ) / t else 0, ?_, ?_, ?_⟩
  · have h : 0 < t := by omega
    simp [h]
  · intro n hn
    have h : ¬ n < t := by omega
    simp [h]
  · intro n hn
    rcases Nat.lt_or_ge n t with h | h
    · simp [h]
    · have h2 : n = t := by omega
      subst h2
      simp [div_self ht0]

private lemma ps_ramp_sq (t : ℕ) (ht : 1 ≤ t) (r : ℕ → ℝ) (r1 : ∀ n, t ≤ n → r n = 0)
    (r2 : ∀ n, n ≤ t → r n = 1 - (n : ℝ) / t) (N : ℕ) :
    ∑ n ∈ Finset.range N, (r n) ^ 2 ≤ (t : ℝ) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have h := ps_sum_supp (fun n => (r n) ^ 2) 1 t zero_le_one (fun n hn => by
    have h1 : (0 : ℝ) ≤ (n : ℝ) / t := by positivity
    have h2 : (n : ℝ) / t ≤ 1 := by
      rw [div_le_one ht0]
      exact_mod_cast hn.le
    show (r n) ^ 2 ≤ 1
    rw [r2 n hn.le]
    nlinarith) (fun n hn => by
    show (r n) ^ 2 ≤ 0
    rw [r1 n hn]
    norm_num) N
  simpa using h

private lemma ps_ramp_diff (t : ℕ) (r : ℕ → ℝ)
    (r2 : ∀ n, n ≤ t → r n = 1 - (n : ℝ) / t) (n : ℕ) (hn : n < t) :
    r (n + 1) - r n = -(1 / (t : ℝ)) := by
  rw [r2 n hn.le, r2 (n + 1) hn]
  push_cast
  ring

private lemma ps_diff_sq (t : ℕ) (ht : 1 ≤ t) (r : ℕ → ℝ) (r1 : ∀ n, t ≤ n → r n = 0)
    (r2 : ∀ n, n ≤ t → r n = 1 - (n : ℝ) / t) (N : ℕ) :
    ∑ n ∈ Finset.range N, (r (n + 1) - r n) ^ 2 ≤ 1 / (t : ℝ) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have h := ps_sum_supp (fun n => (r (n + 1) - r n) ^ 2) ((1 / (t : ℝ)) ^ 2) t (by positivity)
    (fun n hn => by
      show (r (n + 1) - r n) ^ 2 ≤ _
      rw [ps_ramp_diff t r r2 n hn, neg_sq]) (fun n hn => by
      show (r (n + 1) - r n) ^ 2 ≤ 0
      rw [r1 n hn, r1 (n + 1) (by omega)]
      norm_num) N
  have h2 : (t : ℝ) * (1 / (t : ℝ)) ^ 2 = 1 / (t : ℝ) := by
    field_simp
  rw [h2] at h
  exact h

private lemma ps_reflect (f : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), f (m - n) = ∑ n ∈ Finset.range (m + 1), f n := by
  rw [← Finset.sum_range_reflect f (m + 1)]
  apply Finset.sum_congr rfl
  intro n _
  congr 1

private lemma ps_reflect_diff (r : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range m, (r (m - (n + 1)) - r (m - n)) ^ 2 =
      ∑ n ∈ Finset.range m, (r (n + 1) - r n) ^ 2 := by
  rw [← Finset.sum_range_reflect (fun n => (r (n + 1) - r n) ^ 2) m]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n < m := Finset.mem_range.mp hn
  have e1 : m - 1 - n = m - (n + 1) := by omega
  have e2 : m - (n + 1) + 1 = m - n := by omega
  show _ = (r (m - 1 - n + 1) - r (m - 1 - n)) ^ 2
  rw [e1, e2]
  ring

private lemma ps_young (x y δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (x + y) ^ 2 ≤ (1 + δ) * x ^ 2 + 2 / δ * y ^ 2 := by
  have h1 : 0 ≤ (δ * x - y) ^ 2 / δ := by positivity
  have h2 : (δ * x - y) ^ 2 / δ = δ * x ^ 2 - 2 * x * y + y ^ 2 / δ := by
    have hδ0 : δ ≠ 0 := hδ.ne'
    have h5 : (δ * x - y) ^ 2 = (δ * x ^ 2 - 2 * x * y) * δ + y ^ 2 := by ring
    rw [h5, add_div, mul_div_assoc, div_self hδ0, mul_one]
  have h3 : y ^ 2 ≤ y ^ 2 / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith [sq_nonneg y]
  have h4 : 2 / δ * y ^ 2 = 2 * (y ^ 2 / δ) := by ring
  rw [h4]
  nlinarith

private lemma ps_norm_smul (p : ℝ) (x : E) : ‖(p : ℂ) • x‖ = |p| * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma ps_two_sq (p q : ℝ) (x y : E) :
    ‖(p : ℂ) • x + (q : ℂ) • y‖ ^ 2 ≤ 2 * p ^ 2 * ‖x‖ ^ 2 + 2 * q ^ 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le ((p : ℂ) • x) ((q : ℂ) • y)
  rw [ps_norm_smul, ps_norm_smul] at h
  have h0 := norm_nonneg ((p : ℂ) • x + (q : ℂ) • y)
  have h1 : 2 * p ^ 2 * ‖x‖ ^ 2 = 2 * (|p| * ‖x‖) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  have h2 : 2 * q ^ 2 * ‖y‖ ^ 2 = 2 * (|q| * ‖y‖) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [h1, h2]
  have h3 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (|p| * ‖x‖ - |q| * ‖y‖)]

private lemma ps_sub_sq (a w : E) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖a - w‖ ^ 2 ≤ (1 + δ) * ‖a‖ ^ 2 + 2 / δ * ‖w‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a w) 2).trans (ps_young _ _ δ hδ hδ1)

private lemma ps_inner_scale (c : ℝ) (v : E) :
    RCLike.re (inner ℂ ((c : ℂ) • v) v) = c * ‖v‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, inner_smul_left, Complex.conj_ofReal]
  first
    | exact Complex.re_ofReal_mul _ _
    | (rw [RCLike.re_eq_complex_re, Complex.re_ofReal_mul])
    | simp

private lemma ps_var (G : ℕ → E) (m : ℕ) (v : E) (hv : (((m : ℝ)) : ℂ) • v = G m - G 0) :
    ∑ n ∈ Finset.range m, ‖(G (n + 1) - G n) - v‖ ^ 2 ≤
      ∑ n ∈ Finset.range m, ‖G (n + 1) - G n‖ ^ 2 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, ∀ n, φ n = RCLike.re (inner ℂ (G n) v) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ n ∈ Finset.range m, ‖(G (n + 1) - G n) - v‖ ^ 2 =
      ‖G (n + 1) - G n‖ ^ 2 - 2 * (φ (n + 1) - φ n) + ‖v‖ ^ 2 := by
    intro n _
    rw [norm_sub_sq (𝕜 := ℂ), inner_sub_left, map_sub, hφ, hφ]
  have h2 : φ m - φ 0 = (m : ℝ) * ‖v‖ ^ 2 := by
    rw [hφ, hφ, ← map_sub, ← inner_sub_left, ← hv, ps_inner_scale]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub φ m, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : 0 ≤ (m : ℝ) * ‖v‖ ^ 2 := by positivity
  linarith

private lemma ps_bond (G : ℕ → E) (r : ℕ → ℝ) (m n : ℕ) :
    (G (n + 1) - ((r (n + 1) : ℂ) • G 0 + (r (m - (n + 1)) : ℂ) • G m)) -
      (G n - ((r n : ℂ) • G 0 + (r (m - n) : ℂ) • G m)) =
    (G (n + 1) - G n) - (((r (n + 1) - r n : ℝ) : ℂ) • G 0 +
      ((r (m - (n + 1)) - r (m - n) : ℝ) : ℂ) • G m) := by
  rw [Complex.ofReal_sub, Complex.ofReal_sub, sub_smul, sub_smul]
  abel

private lemma ps_long (G : ℕ → E) (m t : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 1 ≤ t)
    (r : ℕ → ℝ) (r1 : ∀ n, t ≤ n → r n = 0) (r2 : ∀ n, n ≤ t → r n = 1 - (n : ℝ) / t) :
    ∑ n ∈ Finset.range m, ‖(G (n + 1) - G n) - (((r (n + 1) - r n : ℝ) : ℂ) • G 0 +
      ((r (m - (n + 1)) - r (m - n) : ℝ) : ℂ) • G m)‖ ^ 2 ≤
    (1 + δ) * ∑ n ∈ Finset.range m, ‖G (n + 1) - G n‖ ^ 2 +
      100 / (δ * t) * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hS := ps_diff_sq t ht r r1 r2 m
  have hS' := ps_reflect_diff r m
  have hA : 0 ≤ ‖G 0‖ ^ 2 := by positivity
  have hB : 0 ≤ ‖G m‖ ^ 2 := by positivity
  have h1 : ∀ n ∈ Finset.range m, ‖(G (n + 1) - G n) - (((r (n + 1) - r n : ℝ) : ℂ) • G 0 +
      ((r (m - (n + 1)) - r (m - n) : ℝ) : ℂ) • G m)‖ ^ 2 ≤
      (1 + δ) * ‖G (n + 1) - G n‖ ^ 2 + (4 / δ * ‖G 0‖ ^ 2 * (r (n + 1) - r n) ^ 2 +
        4 / δ * ‖G m‖ ^ 2 * (r (m - (n + 1)) - r (m - n)) ^ 2) := by
    intro n _
    refine (ps_sub_sq _ _ δ hδ hδ1).trans ?_
    have h2 := mul_le_mul_of_nonneg_left
      (ps_two_sq (r (n + 1) - r n) (r (m - (n + 1)) - r (m - n)) (G 0) (G m))
      (by positivity : (0 : ℝ) ≤ 2 / δ)
    refine (add_le_add_right h2 _).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hS']
  have h3 := mul_le_mul_of_nonneg_left hS
    (by positivity : (0 : ℝ) ≤ 4 / δ * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2))
  have h4 : 100 / (δ * t) * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2) =
      25 * (4 / δ * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2) * (1 / (t : ℝ))) := by
    ring
  have h5 : 0 ≤ 4 / δ * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2) * (1 / (t : ℝ)) := by positivity
  rw [h4]
  linarith

private lemma ps_short (G : ℕ → E) (m : ℕ) (hm : 1 ≤ m)
    (r : ℕ → ℝ) (r2 : ∀ n, n ≤ m → r n = 1 - (n : ℝ) / m) :
    ∑ n ∈ Finset.range m, ‖(G (n + 1) - G n) - (((r (n + 1) - r n : ℝ) : ℂ) • G 0 +
      ((r (m - (n + 1)) - r (m - n) : ℝ) : ℂ) • G m)‖ ^ 2 ≤
    ∑ n ∈ Finset.range m, ‖G (n + 1) - G n‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  have h1 : ∀ n ∈ Finset.range m, ‖(G (n + 1) - G n) - (((r (n + 1) - r n : ℝ) : ℂ) • G 0 +
      ((r (m - (n + 1)) - r (m - n) : ℝ) : ℂ) • G m)‖ ^ 2 =
      ‖(G (n + 1) - G n) - ((1 / (m : ℝ) : ℝ) : ℂ) • (G m - G 0)‖ ^ 2 := by
    intro n hn
    have hn' : n < m := Finset.mem_range.mp hn
    have e1 := ps_ramp_diff m r r2 n hn'
    have e2 := ps_ramp_diff m r r2 (m - (n + 1)) (by omega)
    have e3 : m - (n + 1) + 1 = m - n := by omega
    rw [e3] at e2
    have e4 : r (m - (n + 1)) - r (m - n) = 1 / (m : ℝ) := by linarith
    rw [e1, e4, Complex.ofReal_neg, neg_smul, smul_sub]
    congr 2
    abel
  rw [Finset.sum_congr rfl h1]
  apply ps_var
  rw [smul_smul, ← Complex.ofReal_mul, mul_one_div, div_self hm0, Complex.ofReal_one, one_smul]

private lemma ps_close (G : ℕ → E) (m t : ℕ) (ht : 1 ≤ t)
    (r : ℕ → ℝ) (r1 : ∀ n, t ≤ n → r n = 0) (r2 : ∀ n, n ≤ t → r n = 1 - (n : ℝ) / t) :
    ∑ n ∈ Finset.range (m + 1),
      ‖G n - (G n - ((r n : ℂ) • G 0 + (r (m - n) : ℂ) • G m))‖ ^ 2 ≤
    2 * t * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2) := by
  have hS := ps_ramp_sq t ht r r1 r2 (m + 1)
  have hS' := ps_reflect (fun n => (r n) ^ 2) m
  have h1 : ∀ n ∈ Finset.range (m + 1),
      ‖G n - (G n - ((r n : ℂ) • G 0 + (r (m - n) : ℂ) • G m))‖ ^ 2 ≤
      2 * ‖G 0‖ ^ 2 * (r n) ^ 2 + 2 * ‖G m‖ ^ 2 * (r (m - n)) ^ 2 := by
    intro n _
    rw [sub_sub_cancel]
    refine (ps_two_sq _ _ _ _).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS']
  have h3 := mul_le_mul_of_nonneg_left hS
    (by positivity : (0 : ℝ) ≤ 2 * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2))
  linarith

/-- One segment `{0, …, m}`: subtracting linear ramps of length `min s m` at both ends. -/
theorem segment_step : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (G : ℕ → E) (m s : ℕ) (δ : ℝ), 1 ≤ s → 0 < δ → δ ≤ 1 →
    ∃ H : ℕ → E, H 0 = 0 ∧ H m = 0 ∧
      ∑ n ∈ Finset.range m, ‖H (n + 1) - H n‖ ^ 2 ≤
        (1 + δ) * ∑ n ∈ Finset.range m, ‖G (n + 1) - G n‖ ^ 2 +
          C / (δ * s) * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2) ∧
      ∑ n ∈ Finset.range (m + 1), ‖G n - H n‖ ^ 2 ≤ C * s * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2) := by
  refine ⟨100, by norm_num, ?_⟩
  intro E _ _ G m s δ hs hδ hδ1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨fun _ => 0, rfl, rfl, ?_, ?_⟩
    · rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, mul_zero, zero_add]
      positivity
    · rw [zero_add, Finset.sum_range_one, sub_zero]
      have h1 : ‖G 0‖ ^ 2 ≤ s * ‖G 0‖ ^ 2 := le_mul_of_one_le_left (by positivity) hs1
      have h2 : 0 ≤ ‖G 0‖ ^ 2 := by positivity
      linarith
  · obtain ⟨t, ht⟩ : ∃ t, t = min s m := ⟨_, rfl⟩
    have ht1 : 1 ≤ t := by omega
    have hts : t ≤ s := by omega
    have htm : t ≤ m := by omega
    obtain ⟨r, r0, r1, r2⟩ := ps_ramp t ht1
    have rm : r m = 0 := r1 m htm
    refine ⟨fun n => G n - ((r n : ℂ) • G 0 + (r (m - n) : ℂ) • G m), ?_, ?_, ?_, ?_⟩
    · show G 0 - ((r 0 : ℂ) • G 0 + (r (m - 0) : ℂ) • G m) = 0
      rw [Nat.sub_zero, r0, rm, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
        add_zero, sub_self]
    · show G m - ((r m : ℂ) • G 0 + (r (m - m) : ℂ) • G m) = 0
      rw [Nat.sub_self, r0, rm, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
        zero_add, sub_self]
    · have h1 : ∀ n ∈ Finset.range m,
          ‖(G (n + 1) - ((r (n + 1) : ℂ) • G 0 + (r (m - (n + 1)) : ℂ) • G m)) -
            (G n - ((r n : ℂ) • G 0 + (r (m - n) : ℂ) • G m))‖ ^ 2 =
          ‖(G (n + 1) - G n) - (((r (n + 1) - r n : ℝ) : ℂ) • G 0 +
            ((r (m - (n + 1)) - r (m - n) : ℝ) : ℂ) • G m)‖ ^ 2 := by
        intro n _
        rw [ps_bond]
      refine (le_of_eq (Finset.sum_congr rfl h1)).trans ?_
      rcases Nat.lt_or_ge m s with h | h
      · have e : t = m := by omega
        subst e
        refine (ps_short G t hm r r2).trans ?_
        have h2 : 0 ≤ ∑ n ∈ Finset.range t, ‖G (n + 1) - G n‖ ^ 2 :=
          Finset.sum_nonneg fun n _ => by positivity
        have h3 : 0 ≤ 100 / (δ * s) * (‖G 0‖ ^ 2 + ‖G t‖ ^ 2) := by positivity
        have h4 := mul_nonneg hδ.le h2
        linarith
      · have e : t = s := by omega
        subst e
        exact ps_long G m t δ hδ hδ1 ht1 r r1 r2
    · refine (ps_close G m t ht1 r r1 r2).trans ?_
      have h1 : (t : ℝ) ≤ s := by exact_mod_cast hts
      have h2 : 0 ≤ ‖G 0‖ ^ 2 + ‖G m‖ ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) h2

/-- The site sum of a path, written with `if`. -/
private lemma ps_ends (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (a : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (h0 : p 0) (ha : p a) :
    f 0 + f a ≤ 2 * ∑ n ∈ Finset.range (a + 1), if p n then f n else 0 := by
  have hn : ∀ n ∈ Finset.range (a + 1), 0 ≤ if p n then f n else 0 := by
    intro n _
    split_ifs
    · exact hf n
    · exact le_rfl
  have h1 := Finset.single_le_sum hn (Finset.mem_range.mpr (by omega : 0 < a + 1))
  have h2 := Finset.single_le_sum hn (Finset.mem_range.mpr (by omega : a < a + 1))
  simp only [if_pos h0] at h1
  simp only [if_pos ha] at h2
  linarith

private lemma ps_path (C : ℝ) (hC : 1 ≤ C)
    (hseg : ∀ (G : ℕ → E) (m s : ℕ) (δ : ℝ), 1 ≤ s → 0 < δ → δ ≤ 1 →
      ∃ H : ℕ → E, H 0 = 0 ∧ H m = 0 ∧
        ∑ n ∈ Finset.range m, ‖H (n + 1) - H n‖ ^ 2 ≤
          (1 + δ) * ∑ n ∈ Finset.range m, ‖G (n + 1) - G n‖ ^ 2 +
            C / (δ * s) * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2) ∧
        ∑ n ∈ Finset.range (m + 1), ‖G n - H n‖ ^ 2 ≤ C * s * (‖G 0‖ ^ 2 + ‖G m‖ ^ 2))
    (s : ℕ) (δ : ℝ) (hs : 1 ≤ s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    ∀ (G : ℕ → E) (D : Finset ℕ),
    ∃ H : ℕ → E, H 0 = 0 ∧ H m = 0 ∧ (∀ n ∈ D, n < m → H n = 0 ∧ H (n + 1) = 0) ∧
      ∑ n ∈ Finset.range m, ‖H (n + 1) - H n‖ ^ 2 ≤
        (1 + δ) * ∑ n ∈ Finset.range m, (if n ∉ D then ‖G (n + 1) - G n‖ ^ 2 else 0) +
          2 * (C / (δ * s)) * ∑ n ∈ Finset.range (m + 1),
            (if n = 0 ∨ n = m ∨ n ∈ D ∨ (1 ≤ n ∧ n - 1 ∈ D) then ‖G n‖ ^ 2 else 0) ∧
      ∑ n ∈ Finset.range (m + 1), ‖G n - H n‖ ^ 2 ≤
        2 * (C * s) * ∑ n ∈ Finset.range (m + 1),
            (if n = 0 ∨ n = m ∨ n ∈ D ∨ (1 ≤ n ∧ n - 1 ∈ D) then ‖G n‖ ^ 2 else 0) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hK : 0 ≤ C / (δ * s) := by positivity
  have hL : 0 ≤ C * s := by positivity
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G D
  by_cases hD : ∃ n, n ∈ D ∧ n < m
  · obtain ⟨a, ⟨haD, ham⟩, hmin⟩ : ∃ a, (a ∈ D ∧ a < m) ∧ ∀ j, j < a → ¬ (j ∈ D ∧ j < m) :=
      ⟨Nat.find hD, Nat.find_spec hD, fun j hj => Nat.find_min hD hj⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = a + 1 + k := ⟨m - (a + 1), by omega⟩
    have hlow : ∀ j, j < a → j ∉ D := fun j hj hjD => hmin j hj ⟨hjD, by omega⟩
    obtain ⟨H1, p0, pa, pb, pc⟩ := hseg G a s δ hs hδ hδ1
    obtain ⟨H2, q0, qk, qD, qb, qc⟩ := ih k (by omega) (fun n => G (a + 1 + n))
      ((Finset.range k).filter fun n => a + 1 + n ∈ D)
    obtain ⟨H, hHl, hHr⟩ : ∃ H : ℕ → E, (∀ n, n ≤ a → H n = H1 n) ∧
        ∀ j, H (a + 1 + j) = H2 j := by
      refine ⟨fun n => if n ≤ a then H1 n else H2 (n - (a + 1)), ?_, ?_⟩
      · intro n hn
        simp [hn]
      · intro j
        have h1 : ¬ a + 1 + j ≤ a := by omega
        have h2 : a + 1 + j - (a + 1) = j := by omega
        simp only [if_neg h1, h2]
    have hHa1 : H (a + 1) = 0 := (hHr 0).trans q0
    have hHa : H a = 0 := (hHl a le_rfl).trans pa
    -- the site sums
    have hY1 : ‖G 0‖ ^ 2 + ‖G a‖ ^ 2 ≤ 2 * ∑ n ∈ Finset.range (a + 1),
        (if n = 0 ∨ n = a + 1 + k ∨ n ∈ D ∨ (1 ≤ n ∧ n - 1 ∈ D) then ‖G n‖ ^ 2 else 0) :=
      ps_ends (fun n => ‖G n‖ ^ 2) (fun n => by positivity) a
        (fun n => n = 0 ∨ n = a + 1 + k ∨ n ∈ D ∨ (1 ≤ n ∧ n - 1 ∈ D))
        (Or.inl rfl) (Or.inr (Or.inr (Or.inl haD)))
    have hY2 : ∑ n ∈ Finset.range (k + 1),
        (if n = 0 ∨ n = k ∨ n ∈ (Finset.range k).filter (fun n => a + 1 + n ∈ D) ∨
          (1 ≤ n ∧ n - 1 ∈ (Finset.range k).filter (fun n => a + 1 + n ∈ D))
          then ‖G (a + 1 + n)‖ ^ 2 else 0) ≤
        ∑ n ∈ Finset.range (k + 1),
        (if a + 1 + n = 0 ∨ a + 1 + n = a + 1 + k ∨ a + 1 + n ∈ D ∨
          (1 ≤ a + 1 + n ∧ a + 1 + n - 1 ∈ D) then ‖G (a + 1 + n)‖ ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hc : n = 0 ∨ n = k ∨ n ∈ (Finset.range k).filter (fun n => a + 1 + n ∈ D) ∨
          (1 ≤ n ∧ n - 1 ∈ (Finset.range k).filter (fun n => a + 1 + n ∈ D))
      · have hc' : a + 1 + n = 0 ∨ a + 1 + n = a + 1 + k ∨ a + 1 + n ∈ D ∨
            (1 ≤ a + 1 + n ∧ a + 1 + n - 1 ∈ D) := by
          rcases hc with h | h | h | ⟨h, h'⟩
          · subst h
            exact Or.inr (Or.inr (Or.inr ⟨by omega, haD⟩))
          · subst h
            exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp h).2))
          · have h2 := (Finset.mem_filter.mp h').2
            have h3 : a + 1 + n - 1 = a + 1 + (n - 1) := by omega
            rw [← h3] at h2
            exact Or.inr (Or.inr (Or.inr ⟨by omega, h2⟩))
        rw [if_pos hc, if_pos hc']
      · rw [if_neg hc]
        split_ifs
        · positivity
        · exact le_rfl
    -- the bond sums
    have hX1 : ∑ n ∈ Finset.range a, (if n ∉ D then ‖G (n + 1) - G n‖ ^ 2 else 0) =
        ∑ n ∈ Finset.range a, ‖G (n + 1) - G n‖ ^ 2 :=
      Finset.sum_congr rfl fun n hn => if_pos (hlow n (Finset.mem_range.mp hn))
    have hX2 : ∑ n ∈ Finset.range k,
        (if n ∉ (Finset.range k).filter (fun n => a + 1 + n ∈ D)
          then ‖G (a + 1 + (n + 1)) - G (a + 1 + n)‖ ^ 2 else 0) =
        ∑ n ∈ Finset.range k,
          (if a + 1 + n ∉ D then ‖G (a + 1 + n + 1) - G (a + 1 + n)‖ ^ 2 else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hc : a + 1 + n ∈ D
      · have h1 : n ∈ (Finset.range k).filter (fun n => a + 1 + n ∈ D) :=
          Finset.mem_filter.mpr ⟨hn, hc⟩
        rw [if_neg (not_not_intro h1), if_neg (not_not_intro hc)]
      · have h1 : n ∉ (Finset.range k).filter (fun n => a + 1 + n ∈ D) :=
          fun h => hc (Finset.mem_filter.mp h).2
        rw [if_pos h1, if_pos hc]
        rfl
    have hZ1 : ∑ n ∈ Finset.range a, ‖H (n + 1) - H n‖ ^ 2 =
        ∑ n ∈ Finset.range a, ‖H1 (n + 1) - H1 n‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : n < a := Finset.mem_range.mp hn
      rw [hHl n hn'.le, hHl (n + 1) hn']
    have hZ2 : ∑ n ∈ Finset.range k, ‖H (a + 1 + n + 1) - H (a + 1 + n)‖ ^ 2 =
        ∑ n ∈ Finset.range k, ‖H2 (n + 1) - H2 n‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro n _
      rw [hHr n, show a + 1 + n + 1 = a + 1 + (n + 1) from rfl, hHr (n + 1)]
    have hW1 : ∑ n ∈ Finset.range (a + 1), ‖G n - H n‖ ^ 2 =
        ∑ n ∈ Finset.range (a + 1), ‖G n - H1 n‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : n < a + 1 := Finset.mem_range.mp hn
      rw [hHl n (by omega)]
    have hW2 : ∑ n ∈ Finset.range (k + 1), ‖G (a + 1 + n) - H (a + 1 + n)‖ ^ 2 =
        ∑ n ∈ Finset.range (k + 1), ‖G (a + 1 + n) - H2 n‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro n _
      rw [hHr n]
    refine ⟨H, (hHl 0 (Nat.zero_le a)).trans p0, (hHr k).trans qk, ?_, ?_, ?_⟩
    · intro n hn hnm
      rcases lt_trichotomy n a with h | h | h
      · exact absurd hn (hlow n h)
      · subst h
        exact ⟨hHa, hHa1⟩
      · obtain ⟨j, rfl⟩ : ∃ j, n = a + 1 + j := ⟨n - (a + 1), by omega⟩
        have hj : j < k := by omega
        obtain ⟨h1, h2⟩ := qD j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hn⟩) hj
        exact ⟨(hHr j).trans h1, (hHr (j + 1)).trans h2⟩
    · rw [show a + 1 + k + 1 = a + 1 + (k + 1) from rfl]
      rw [Finset.sum_range_add _ (a + 1) k, Finset.sum_range_add _ (a + 1) k,
        Finset.sum_range_add _ (a + 1) (k + 1), Finset.sum_range_succ _ a,
        Finset.sum_range_succ (fun n => if n ∉ D then ‖G (n + 1) - G n‖ ^ 2 else 0) a,
        hZ1, hZ2, hX1, hHa, hHa1, sub_self, norm_zero, if_neg (not_not_intro haD)]
      rw [hX2] at qb
      have h1 := mul_le_mul_of_nonneg_left hY1 hK
      have h2 := mul_le_mul_of_nonneg_left hY2 (by positivity : 0 ≤ 2 * (C / (δ * s)))
      linarith
    · rw [show a + 1 + k + 1 = a + 1 + (k + 1) from rfl]
      rw [Finset.sum_range_add _ (a + 1) (k + 1), Finset.sum_range_add _ (a + 1) (k + 1),
        hW1, hW2]
      have h1 := mul_le_mul_of_nonneg_left hY1 hL
      have h2 := mul_le_mul_of_nonneg_left hY2 (by positivity : 0 ≤ 2 * (C * s))
      linarith
  · have hlow : ∀ n, n < m → n ∉ D := fun n hn hnD => hD ⟨n, hnD, hn⟩
    obtain ⟨H, p0, pm, pb, pc⟩ := hseg G m s δ hs hδ hδ1
    have hY : ‖G 0‖ ^ 2 + ‖G m‖ ^ 2 ≤ 2 * ∑ n ∈ Finset.range (m + 1),
        (if n = 0 ∨ n = m ∨ n ∈ D ∨ (1 ≤ n ∧ n - 1 ∈ D) then ‖G n‖ ^ 2 else 0) :=
      ps_ends (fun n => ‖G n‖ ^ 2) (fun n => by positivity) m
        (fun n => n = 0 ∨ n = m ∨ n ∈ D ∨ (1 ≤ n ∧ n - 1 ∈ D)) (Or.inl rfl) (Or.inr (Or.inl rfl))
    have hX : ∑ n ∈ Finset.range m, (if n ∉ D then ‖G (n + 1) - G n‖ ^ 2 else 0) =
        ∑ n ∈ Finset.range m, ‖G (n + 1) - G n‖ ^ 2 :=
      Finset.sum_congr rfl fun n hn => if_pos (hlow n (Finset.mem_range.mp hn))
    refine ⟨H, p0, pm, fun n hn hnm => absurd hn (hlow n hnm), ?_, ?_⟩
    · rw [hX]
      have h1 := mul_le_mul_of_nonneg_left hY hK
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hY hL
      linarith

/-- A path `{0, …, m}` with an arbitrary set `D` of dropped bonds `(n, n+1)`, `n < m`. The two ends of the path count
as ends of dropped bonds. The new function vanishes at all these sites. -/
theorem path_step : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (G : ℕ → E) (m s : ℕ) (δ : ℝ) (D : Finset ℕ), 1 ≤ s → 0 < δ → δ ≤ 1 →
    ∃ H : ℕ → E, H 0 = 0 ∧ H m = 0 ∧ (∀ n ∈ D, n < m → H n = 0 ∧ H (n + 1) = 0) ∧
      ∑ n ∈ Finset.range m, ‖H (n + 1) - H n‖ ^ 2 ≤
        (1 + δ) * ∑ n ∈ (Finset.range m).filter (· ∉ D), ‖G (n + 1) - G n‖ ^ 2 +
          C / (δ * s) * ∑ n ∈ (Finset.range (m + 1)).filter
            (fun n => n = 0 ∨ n = m ∨ n ∈ D ∨ (1 ≤ n ∧ n - 1 ∈ D)), ‖G n‖ ^ 2 ∧
      ∑ n ∈ Finset.range (m + 1), ‖G n - H n‖ ^ 2 ≤ C * s * ∑ n ∈ (Finset.range (m + 1)).filter
            (fun n => n = 0 ∨ n = m ∨ n ∈ D ∨ (1 ≤ n ∧ n - 1 ∈ D)), ‖G n‖ ^ 2 := by
  obtain ⟨C, hC, hseg⟩ := segment_step
  refine ⟨2 * C, by linarith, ?_⟩
  intro E _ _ G m s δ D hs hδ hδ1
  obtain ⟨H, h0, hm, hD, h1, h2⟩ := ps_path C hC (hseg E) s δ hs hδ hδ1 m G D
  refine ⟨H, h0, hm, hD, ?_, ?_⟩
  · rw [Finset.sum_filter, Finset.sum_filter, mul_div_assoc]
    exact h1
  · rw [Finset.sum_filter, mul_assoc 2 C (s : ℝ)]
    exact h2

end HubbardDoping.Line
