-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Summation by parts on a line (Step 3 and Step 4 in the proof of Proposition A.2)

On a good line all sites with distance more than `2b` from the walls are isolated. So the average of `m` over the sites near
the wall minus its average over all these sites is a sum of differences of neighbours, with coefficients between `0` and `1`. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open Finset

/-- Summation by parts with the weights `a - i`. -/
private theorem abelG (x : ℕ → ℂ) (a : ℂ) (N : ℕ) :
    ∑ i ∈ range N, (a - (i : ℂ)) * (x (i + 1) - x i) =
      ∑ i ∈ range (N + 1), x i - (a + 1) * x 0 + (a - (N : ℂ)) * x N := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (N + 1)]
    push_cast
    ring

/-- Summation by parts with the weights `max (0, i + 1 - d)`. -/
private theorem abelR (x : ℕ → ℂ) (d j : ℕ) :
    ∑ i ∈ range (d + j), ((i + 1 - d : ℕ) : ℂ) * (x (i + 1) - x i) =
      ((j : ℂ) + 1) * x (d + j) - ∑ i ∈ range (j + 1), x (d + i) := by
  induction j with
  | zero =>
    have h0 : ∑ i ∈ range (d + 0), ((i + 1 - d : ℕ) : ℂ) * (x (i + 1) - x i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have h1 : i + 1 - d = 0 := by
        have := Finset.mem_range.1 hi
        omega
      rw [h1, Nat.cast_zero, zero_mul]
    rw [h0]
    simp
  | succ j ih =>
    have e : d + (j + 1) = d + j + 1 := by omega
    have h1 : d + j + 1 - d = j + 1 := by omega
    have h2 : ∑ i ∈ range (d + j + 1), ((i + 1 - d : ℕ) : ℂ) * (x (i + 1) - x i) =
        ∑ i ∈ range (d + j), ((i + 1 - d : ℕ) : ℂ) * (x (i + 1) - x i) +
          ((d + j + 1 - d : ℕ) : ℂ) * (x (d + j + 1) - x (d + j)) := Finset.sum_range_succ _ _
    have h3 : ∑ i ∈ range (j + 1 + 1), x (d + i) = ∑ i ∈ range (j + 1), x (d + i) + x (d + (j + 1)) :=
      Finset.sum_range_succ (fun i => x (d + i)) (j + 1)
    rw [h3, e, h2, ih, h1]
    push_cast
    ring

/-- Summation by parts with the weights `max (0, j - i)`. -/
private theorem abelL (x : ℕ → ℂ) (j d : ℕ) :
    ∑ i ∈ range (j + d), ((j - i : ℕ) : ℂ) * (x (i + 1) - x i) =
      ∑ i ∈ range (j + 1), x i - ((j : ℂ) + 1) * x 0 := by
  induction d with
  | zero =>
    have h : ∑ i ∈ range (j + 0), ((j - i : ℕ) : ℂ) * (x (i + 1) - x i) =
        ∑ i ∈ range j, ((j : ℂ) - (i : ℂ)) * (x (i + 1) - x i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < j := Finset.mem_range.1 hi
      rw [Nat.cast_sub hi'.le]
    rw [h, abelG]
    ring
  | succ d ih =>
    have h2 : ∑ i ∈ range (j + d + 1), ((j - i : ℕ) : ℂ) * (x (i + 1) - x i) =
        ∑ i ∈ range (j + d), ((j - i : ℕ) : ℂ) * (x (i + 1) - x i) +
          ((j - (j + d) : ℕ) : ℂ) * (x (j + d + 1) - x (j + d)) := Finset.sum_range_succ _ _
    have h1 : j - (j + d) = 0 := by omega
    have e : j + (d + 1) = j + d + 1 := by omega
    rw [e, h2, ih, h1, Nat.cast_zero, zero_mul, add_zero]

private theorem sumA (N : ℕ) : ∑ i ∈ range N, ((i : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sumB (a : ℝ) (N : ℕ) :
    ∑ i ∈ range N, (a - (i : ℝ)) = a * (N : ℝ) - (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The right side with `n = d + j + 1`, `k = j + 1`. The coefficients do not depend on the function. -/
private theorem coreR (d j : ℕ) :
    ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i < d + j + 1 → c i ≤ ((i : ℝ) + 1) / ((d + j + 1 : ℕ) : ℝ)) ∧
      ∑ i ∈ range (d + j), c i ≤ (((d + j + 1 : ℕ) : ℝ) - 1) / 2 ∧
      ∀ x : ℕ → ℂ, (∑ i ∈ range (j + 1), x (d + i)) / ((j + 1 : ℕ) : ℂ) -
          (∑ i ∈ range (d + j + 1), x i) / ((d + j + 1 : ℕ) : ℂ) =
        ∑ i ∈ range (d + j), (c i : ℂ) * (x (i + 1) - x i) := by
  have hn : (0 : ℝ) < ((d + j + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have hk : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ i, c i = if i < d + j + 1 then
      ((i : ℝ) + 1) / ((d + j + 1 : ℕ) : ℝ) - ((i + 1 - d : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hc1 : ∀ i, i < d + j + 1 →
      c i = ((i : ℝ) + 1) / ((d + j + 1 : ℕ) : ℝ) - ((i + 1 - d : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) :=
    fun i hi => by rw [hc, if_pos hi]
  have hb : ∀ i, i < d + j + 1 → c i ≤ ((i : ℝ) + 1) / ((d + j + 1 : ℕ) : ℝ) := by
    intro i hi
    rw [hc1 i hi]
    exact sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hk.le)
  refine ⟨c, ?_, hb, ?_, ?_⟩
  · intro i
    by_cases h : i < d + j + 1
    · rw [hc1 i h, sub_nonneg, div_le_div_iff₀ hk hn]
      rcases Nat.lt_or_ge i d with h1 | h1
      · have h2 : i + 1 - d = 0 := by omega
        rw [h2, Nat.cast_zero, zero_mul]
        positivity
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h1
        have h2 : d + s + 1 - d = s + 1 := by omega
        have h5 : s ≤ j := by omega
        have h3 : (s : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 h5
        have h4 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        rw [h2]
        push_cast
        nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
    · have h2 : c i = 0 := by rw [hc, if_neg h]
      exact h2.ge
  · calc ∑ i ∈ range (d + j), c i
        ≤ ∑ i ∈ range (d + j), ((i : ℝ) + 1) / ((d + j + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i hi => hb i (by have := Finset.mem_range.1 hi; omega)
      _ = (((d + j + 1 : ℕ) : ℝ) - 1) / 2 := by
          rw [← Finset.sum_div, sumA, div_eq_iff hn.ne']
          push_cast
          ring
  · intro x
    have h1 := abelG x (-1) (d + j)
    have h2 := abelR x d j
    have h3 : ∑ i ∈ range (d + j), (c i : ℂ) * (x (i + 1) - x i) =
        -1 / ((d + j + 1 : ℕ) : ℂ) * ∑ i ∈ range (d + j), ((-1 : ℂ) - (i : ℂ)) * (x (i + 1) - x i) -
          1 / ((j + 1 : ℕ) : ℂ) * ∑ i ∈ range (d + j), ((i + 1 - d : ℕ) : ℂ) * (x (i + 1) - x i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hc1 i (by have := Finset.mem_range.1 hi; omega)]
      push_cast
      ring
    have e1 : ((d + j + 1 : ℕ) : ℂ) = ((d + j : ℕ) : ℂ) + 1 := Nat.cast_succ (d + j)
    have e2 : ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 := Nat.cast_succ j
    have hn' : (((d + j : ℕ) : ℂ) + 1) * (((d + j : ℕ) : ℂ) + 1)⁻¹ = 1 :=
      mul_inv_cancel₀ (Nat.cast_add_one_ne_zero (d + j))
    have hk' : ((j : ℂ) + 1) * ((j : ℂ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_add_one_ne_zero j)
    rw [h3, h1, h2, e1, e2]
    linear_combination x (d + j) * hk' - x (d + j) * hn'

/-- The left side with `n = j + d + 1`, `k = j + 1`. The coefficients do not depend on the function. -/
private theorem coreL (d j : ℕ) :
    ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧
      (∀ i, i < j + d + 1 → c i ≤ (((j + d + 1 : ℕ) : ℝ) - 1 - (i : ℝ)) / ((j + d + 1 : ℕ) : ℝ)) ∧
      ∑ i ∈ range (j + d), c i ≤ (((j + d + 1 : ℕ) : ℝ) - 1) / 2 ∧
      ∀ x : ℕ → ℂ, (∑ i ∈ range (j + 1), x i) / ((j + 1 : ℕ) : ℂ) -
          (∑ i ∈ range (j + d + 1), x i) / ((j + d + 1 : ℕ) : ℂ) =
        -∑ i ∈ range (j + d), (c i : ℂ) * (x (i + 1) - x i) := by
  have hn : (0 : ℝ) < ((j + d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have hk : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ i, c i = if i < j + d + 1 then
      (((j + d + 1 : ℕ) : ℝ) - 1 - (i : ℝ)) / ((j + d + 1 : ℕ) : ℝ) -
        ((j - i : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hc1 : ∀ i, i < j + d + 1 →
      c i = (((j + d + 1 : ℕ) : ℝ) - 1 - (i : ℝ)) / ((j + d + 1 : ℕ) : ℝ) -
        ((j - i : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) :=
    fun i hi => by rw [hc, if_pos hi]
  have hb : ∀ i, i < j + d + 1 →
      c i ≤ (((j + d + 1 : ℕ) : ℝ) - 1 - (i : ℝ)) / ((j + d + 1 : ℕ) : ℝ) := by
    intro i hi
    rw [hc1 i hi]
    exact sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hk.le)
  refine ⟨c, ?_, hb, ?_, ?_⟩
  · intro i
    by_cases h : i < j + d + 1
    · rw [hc1 i h, sub_nonneg, div_le_div_iff₀ hk hn]
      rcases Nat.le_total j i with h1 | h1
      · have h2 : j - i = 0 := by omega
        have h5 : i ≤ j + d := by omega
        have h3 : (i : ℝ) ≤ ((j + d : ℕ) : ℝ) := Nat.cast_le.2 h5
        rw [h2, Nat.cast_zero, zero_mul]
        refine mul_nonneg ?_ hk.le
        push_cast at h3 ⊢
        linarith
      · have h4 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have h5 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        rw [Nat.cast_sub h1]
        push_cast
        nlinarith [mul_nonneg h4 h5]
    · have h2 : c i = 0 := by rw [hc, if_neg h]
      exact h2.ge
  · calc ∑ i ∈ range (j + d), c i
        ≤ ∑ i ∈ range (j + d), (((j + d + 1 : ℕ) : ℝ) - 1 - (i : ℝ)) / ((j + d + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i hi => hb i (by have := Finset.mem_range.1 hi; omega)
      _ = (((j + d + 1 : ℕ) : ℝ) - 1) / 2 := by
          rw [← Finset.sum_div, sumB, div_eq_iff hn.ne']
          push_cast
          ring
  · intro x
    have h1 := abelG x ((j + d : ℕ) : ℂ) (j + d)
    have h2 := abelL x j d
    have h3 : ∑ i ∈ range (j + d), (c i : ℂ) * (x (i + 1) - x i) =
        1 / ((j + d + 1 : ℕ) : ℂ) *
            ∑ i ∈ range (j + d), (((j + d : ℕ) : ℂ) - (i : ℂ)) * (x (i + 1) - x i) -
          1 / ((j + 1 : ℕ) : ℂ) * ∑ i ∈ range (j + d), ((j - i : ℕ) : ℂ) * (x (i + 1) - x i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hc1 i (by have := Finset.mem_range.1 hi; omega)]
      push_cast
      ring
    have e1 : ((j + d + 1 : ℕ) : ℂ) = ((j + d : ℕ) : ℂ) + 1 := Nat.cast_succ (j + d)
    have e2 : ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 := Nat.cast_succ j
    have hn' : (((j + d : ℕ) : ℂ) + 1) * (((j + d : ℕ) : ℂ) + 1)⁻¹ = 1 :=
      mul_inv_cancel₀ (Nat.cast_add_one_ne_zero (j + d))
    have hk' : ((j : ℂ) + 1) * ((j : ℂ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_add_one_ne_zero j)
    rw [h3, h1, h2, e1, e2]
    linear_combination x 0 * hk' - x 0 * hn'

/-- `parts_right` with coefficients that do not depend on `m` and `p`. -/
private theorem partsR (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i < n → c i ≤ ((i : ℝ) + 1) / n) ∧
      ∑ i ∈ range (n - 1), c i ≤ ((n : ℝ) - 1) / 2 ∧
      ∀ (m : ℕ → ℂ) (p : ℕ),
        (∑ i ∈ range k, m (p + (n - k) + i)) / (k : ℂ) - (∑ i ∈ range n, m (p + i)) / (n : ℂ) =
          ∑ i ∈ range (n - 1), (c i : ℂ) * (m (p + i + 1) - m (p + i)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = d + j + 1 := ⟨n - (j + 1), by omega⟩
  have e1 : d + j + 1 - (j + 1) = d := by omega
  have e2 : d + j + 1 - 1 = d + j := by omega
  obtain ⟨c, h0, h1, h2, h3⟩ := coreR d j
  rw [e1, e2]
  refine ⟨c, h0, h1, h2, fun m p => ?_⟩
  have h := h3 (fun i => m (p + i))
  simp only [← Nat.add_assoc] at h
  exact h

/-- `parts_left` with coefficients that do not depend on `m` and `p`. -/
private theorem partsL (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i < n → c i ≤ ((n : ℝ) - 1 - i) / n) ∧
      ∑ i ∈ range (n - 1), c i ≤ ((n : ℝ) - 1) / 2 ∧
      ∀ (m : ℕ → ℂ) (p : ℕ),
        (∑ i ∈ range k, m (p + i)) / (k : ℂ) - (∑ i ∈ range n, m (p + i)) / (n : ℂ) =
          -∑ i ∈ range (n - 1), (c i : ℂ) * (m (p + i + 1) - m (p + i)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = j + d + 1 := ⟨n - (j + 1), by omega⟩
  have e2 : j + d + 1 - 1 = j + d := by omega
  obtain ⟨c, h0, h1, h2, h3⟩ := coreL d j
  rw [e2]
  refine ⟨c, h0, h1, h2, fun m p => ?_⟩
  have h := h3 (fun i => m (p + i))
  simp only [← Nat.add_assoc] at h
  exact h

/-- The average over the last `k` points of `[p, p + n)` minus the average over all points. -/
theorem parts_right (m : ℕ → ℂ) (p n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i < n → c i ≤ ((i : ℝ) + 1) / n) ∧ ∑ i ∈ range (n - 1), c i ≤ ((n : ℝ) - 1) / 2 ∧
      (∑ i ∈ range k, m (p + (n - k) + i)) / (k : ℂ) - (∑ i ∈ range n, m (p + i)) / (n : ℂ) =
        ∑ i ∈ range (n - 1), (c i : ℂ) * (m (p + i + 1) - m (p + i)) := by
  obtain ⟨c, h0, h1, h2, h3⟩ := partsR n k hk hkn
  exact ⟨c, h0, h1, h2, h3 m p⟩

/-- The average over the first `k` points of `[p, p + n)` minus the average over all points. -/
theorem parts_left (m : ℕ → ℂ) (p n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i < n → c i ≤ ((n : ℝ) - 1 - i) / n) ∧ ∑ i ∈ range (n - 1), c i ≤ ((n : ℝ) - 1) / 2 ∧
      (∑ i ∈ range k, m (p + i)) / (k : ℂ) - (∑ i ∈ range n, m (p + i)) / (n : ℂ) =
        -∑ i ∈ range (n - 1), (c i : ℂ) * (m (p + i + 1) - m (p + i)) := by
  obtain ⟨c, h0, h1, h2, h3⟩ := partsL n k hk hkn
  exact ⟨c, h0, h1, h2, h3 m p⟩

/-- The difference of two averages over the lines is the average of the differences. -/
private theorem avg_eq {ι : Type*} (G : Finset ι) (T S D : ι → ℂ) (g k n : ℂ)
    (h : ∀ c ∈ G, T c / k - S c / n = D c) :
    (∑ c ∈ G, T c) / (g * k) - (∑ c ∈ G, S c) / (g * n) = (∑ c ∈ G, D c) / g := by
  have h1 : ∑ c ∈ G, D c = (∑ c ∈ G, T c) / k - (∑ c ∈ G, S c) / n := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl h).symm
  rw [h1, sub_div, div_div, div_div, mul_comm k g, mul_comm n g]

private theorem norm_avg_le {ι : Type*} (G : Finset ι) (D : ι → ℂ) (B : ι → ℝ)
    (h : ∀ c ∈ G, ‖D c‖ ≤ B c) : ‖(∑ c ∈ G, D c) / (G.card : ℂ)‖ ≤ (∑ c ∈ G, B c) / (G.card : ℝ) := by
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le_of_le G h) (Nat.cast_nonneg _)

private theorem line_norm (s : Finset ℕ) (a : ℕ → ℝ) (D : ℕ → ℂ) (ha : ∀ i, 0 ≤ a i) :
    ‖∑ i ∈ s, (a i : ℂ) * D i‖ ≤ ∑ i ∈ s, a i * ‖D i‖ := by
  refine norm_sum_le_of_le s fun i _ => ?_
  have h : ‖(a i : ℂ) * D i‖ = a i * ‖D i‖ := by
    rw [norm_mul, Complex.norm_of_nonneg (ha i)]
  exact h.le

/-- Cauchy-Schwarz with the weights `a i`. -/
private theorem line_cs (s : Finset ℕ) (a u : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ s, a i * u i) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, a i * u i ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun i _ => ha i)
    (fun i _ => mul_nonneg (ha i) (sq_nonneg (u i))) (fun i _ => ?_)
  ring

private theorem two_cs {A B α β x y L : ℝ} (hA : A ^ 2 ≤ α * x) (hB : B ^ 2 ≤ β * y) (hL : α + β ≤ L)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y) : (A + B) ^ 2 ≤ L * (x + y) := by
  have h1 : (2 * (A * B)) ^ 2 ≤ (α * y + β * x) ^ 2 := by
    have h := mul_le_mul hA hB (sq_nonneg B) (mul_nonneg hα hx)
    nlinarith [sq_nonneg (α * y - β * x)]
  have h2 : 2 * (A * B) ≤ α * y + β * x :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq h1 (add_nonneg (mul_nonneg hα hy) (mul_nonneg hβ hx)))
  have h3 : (α + β) * (x + y) ≤ L * (x + y) := mul_le_mul_of_nonneg_right hL (add_nonneg hx hy)
  nlinarith [hA, hB, h2, h3]

/-- From the bounds on the lines to the bound on the averages. -/
private theorem combine {ι : Type*} (G : Finset ι) (hG : G.Nonempty) (z w : ℂ) (P R Q : ι → ℝ) (L : ℝ)
    (hz : ‖z‖ ≤ (∑ c ∈ G, P c) / (G.card : ℝ)) (hw : ‖w‖ ≤ (∑ c ∈ G, R c) / (G.card : ℝ))
    (h : ∀ c ∈ G, (P c + R c) ^ 2 ≤ L * Q c) :
    (‖z‖ + ‖w‖) ^ 2 ≤ L / (G.card : ℝ) * ∑ c ∈ G, Q c := by
  have hg : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.2 hG.card_pos
  have h1 : ‖z‖ + ‖w‖ ≤ (∑ c ∈ G, (P c + R c)) / (G.card : ℝ) := by
    rw [Finset.sum_add_distrib, add_div]
    exact add_le_add hz hw
  have h2 : (∑ c ∈ G, (P c + R c)) ^ 2 ≤ (G.card : ℝ) * ∑ c ∈ G, (P c + R c) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ c ∈ G, (P c + R c) ^ 2 ≤ L * ∑ c ∈ G, Q c := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h
  have h4 : (∑ c ∈ G, (P c + R c)) ^ 2 ≤ (G.card : ℝ) * (L * ∑ c ∈ G, Q c) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hg.le)
  have h5 : (‖z‖ + ‖w‖) ^ 2 ≤ ((∑ c ∈ G, (P c + R c)) / (G.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) h1 2
  have h6 : L / (G.card : ℝ) * (∑ c ∈ G, Q c) =
      (G.card : ℝ) * (L * ∑ c ∈ G, Q c) / (G.card : ℝ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hg.ne')]
    have h7 : (G.card : ℝ) * (G.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
    linear_combination ((G.card : ℝ) * L * ∑ c ∈ G, Q c) * h7
  rw [h6]
  rw [div_pow] at h5
  exact h5.trans (div_le_div_of_nonneg_right h4 (sq_nonneg _))

/-- **Step 4**: the two sides of a wall together. `G` are the good lines, `m c i` is the value at the position `i` of the line
`c`. The first cell has the positions `[p, p + n)`, the second one `[p', p' + n')`. -/
theorem two_sides {ι : Type*} (G : Finset ι) (hG : G.Nonempty) (m : ι → ℕ → ℂ) (p n p' n' k ℓ : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hkn' : k ≤ n') (hℓ : n + n' ≤ 2 * ℓ + 2) :
    (‖(∑ c ∈ G, ∑ i ∈ range k, m c (p + (n - k) + i)) / ((G.card : ℂ) * k) -
        (∑ c ∈ G, ∑ i ∈ range n, m c (p + i)) / ((G.card : ℂ) * n)‖ +
      ‖(∑ c ∈ G, ∑ i ∈ range k, m c (p' + i)) / ((G.card : ℂ) * k) -
        (∑ c ∈ G, ∑ i ∈ range n', m c (p' + i)) / ((G.card : ℂ) * n')‖) ^ 2 ≤
      (ℓ : ℝ) / G.card * ∑ c ∈ G, (∑ i ∈ range (n - 1), ((i : ℝ) + 1) / n * ‖m c (p + i + 1) - m c (p + i)‖ ^ 2 +
        ∑ i ∈ range (n' - 1), ((n' : ℝ) - 1 - i) / n' * ‖m c (p' + i + 1) - m c (p' + i)‖ ^ 2) := by
  obtain ⟨a, a0, a1, a2, a3⟩ := partsR n k hk hkn
  obtain ⟨b, b0, b1, b2, b3⟩ := partsL n' k hk hkn'
  have hL : ∑ i ∈ range (n - 1), a i + ∑ i ∈ range (n' - 1), b i ≤ (ℓ : ℝ) := by
    have h : (n : ℝ) + (n' : ℝ) ≤ 2 * (ℓ : ℝ) + 2 := by exact_mod_cast hℓ
    linarith
  have E1 := avg_eq G (fun c => ∑ i ∈ range k, m c (p + (n - k) + i)) (fun c => ∑ i ∈ range n, m c (p + i))
    (fun c => ∑ i ∈ range (n - 1), (a i : ℂ) * (m c (p + i + 1) - m c (p + i)))
    (G.card : ℂ) (k : ℂ) (n : ℂ) (fun c _ => a3 (m c) p)
  have E2 := avg_eq G (fun c => ∑ i ∈ range k, m c (p' + i)) (fun c => ∑ i ∈ range n', m c (p' + i))
    (fun c => -∑ i ∈ range (n' - 1), (b i : ℂ) * (m c (p' + i + 1) - m c (p' + i)))
    (G.card : ℂ) (k : ℂ) (n' : ℂ) (fun c _ => b3 (m c) p')
  have N1 := norm_avg_le G (fun c => ∑ i ∈ range (n - 1), (a i : ℂ) * (m c (p + i + 1) - m c (p + i)))
    (fun c => ∑ i ∈ range (n - 1), a i * ‖m c (p + i + 1) - m c (p + i)‖)
    (fun c _ => line_norm (range (n - 1)) a (fun i => m c (p + i + 1) - m c (p + i)) a0)
  have N2 := norm_avg_le G (fun c => -∑ i ∈ range (n' - 1), (b i : ℂ) * (m c (p' + i + 1) - m c (p' + i)))
    (fun c => ∑ i ∈ range (n' - 1), b i * ‖m c (p' + i + 1) - m c (p' + i)‖)
    (fun c _ => (norm_neg _).le.trans
      (line_norm (range (n' - 1)) b (fun i => m c (p' + i + 1) - m c (p' + i)) b0))
  refine combine G hG _ _ (fun c => ∑ i ∈ range (n - 1), a i * ‖m c (p + i + 1) - m c (p + i)‖)
    (fun c => ∑ i ∈ range (n' - 1), b i * ‖m c (p' + i + 1) - m c (p' + i)‖)
    (fun c => ∑ i ∈ range (n - 1), ((i : ℝ) + 1) / n * ‖m c (p + i + 1) - m c (p + i)‖ ^ 2 +
        ∑ i ∈ range (n' - 1), ((n' : ℝ) - 1 - i) / n' * ‖m c (p' + i + 1) - m c (p' + i)‖ ^ 2)
    (ℓ : ℝ) ((congrArg norm E1).le.trans N1) ((congrArg norm E2).le.trans N2) ?_
  intro c _
  have hA := line_cs (range (n - 1)) a (fun i => ‖m c (p + i + 1) - m c (p + i)‖) a0
  have hB := line_cs (range (n' - 1)) b (fun i => ‖m c (p' + i + 1) - m c (p' + i)‖) b0
  have h := two_cs hA hB hL (Finset.sum_nonneg fun i _ => a0 i) (Finset.sum_nonneg fun i _ => b0 i)
    (Finset.sum_nonneg fun i _ => mul_nonneg (a0 i) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (b0 i) (sq_nonneg _))
  have h1 : ∑ i ∈ range (n - 1), a i * ‖m c (p + i + 1) - m c (p + i)‖ ^ 2 ≤
      ∑ i ∈ range (n - 1), ((i : ℝ) + 1) / n * ‖m c (p + i + 1) - m c (p + i)‖ ^ 2 := by
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (a1 i ?_) (sq_nonneg _)
    have := Finset.mem_range.1 hi
    omega
  have h2 : ∑ i ∈ range (n' - 1), b i * ‖m c (p' + i + 1) - m c (p' + i)‖ ^ 2 ≤
      ∑ i ∈ range (n' - 1), ((n' : ℝ) - 1 - i) / n' * ‖m c (p' + i + 1) - m c (p' + i)‖ ^ 2 := by
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (b1 i ?_) (sq_nonneg _)
    have := Finset.mem_range.1 hi
    omega
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg ℓ))

end HubbardTexture
