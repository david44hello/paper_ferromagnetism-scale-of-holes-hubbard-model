-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # An average over almost all sites (the estimate of `ϱ₅` in the proof of Proposition A.2) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

private theorem norm_add_sq_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    simpa only [sq] using
      mul_le_mul h1 h1 (norm_nonneg (x + y)) (add_nonneg (norm_nonneg x) (norm_nonneg y))
  have h3 : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg (‖x‖ - ‖y‖)
  linarith [show (‖x‖ + ‖y‖) ^ 2 + (‖x‖ - ‖y‖) ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 by ring]

private theorem sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  simpa only [sq] using mul_le_mul hab hab ha (le_trans ha hab)

private theorem norm_ofReal_eq_abs (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  simp [Real.norm_eq_abs]

private theorem sq_sum_weighted_le {ι : Type*} (S : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * a i) ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * a i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexpand :
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * (a i - a j) ^ 2 =
        2 * ((∑ i ∈ S, w i) * (∑ i ∈ S, w i * a i ^ 2) - (∑ i ∈ S, w i * a i) ^ 2) := by
    have h1 :
        ∑ i ∈ S, ∑ j ∈ S, w i * w j * (a i - a j) ^ 2 =
          ∑ i ∈ S, ∑ j ∈ S,
            ((w i * a i ^ 2) * w j + w i * (w j * a j ^ 2) - 2 * ((w i * a i) * (w j * a j))) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private theorem sq_sum_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ S, a i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, a i ^ 2 := by
  have h := sq_sum_weighted_le S (fun _ => 1) a (fun _ _ => zero_le_one)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

private theorem sum_erase_eq_sum_ite {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι) (g : ι → ℝ) :
    ∑ x ∈ S.erase a, g x = ∑ x ∈ S, if x ≠ a then g x else 0 := by
  by_cases ha : a ∈ S
  · have h1 : ∑ x ∈ S, (if x ≠ a then g x else 0) =
        (if a ≠ a then g a else 0) + ∑ x ∈ S.erase a, (if x ≠ a then g x else 0) :=
      (Finset.add_sum_erase S (fun x => if x ≠ a then g x else 0) ha).symm
    rw [h1, if_neg (fun h => h rfl), zero_add]
    exact Finset.sum_congr rfl fun x hx => (if_pos (Finset.mem_erase.mp hx).1).symm
  · have hSe : S.erase a = S := by
      ext x
      constructor
      · exact fun h => (Finset.mem_erase.mp h).2
      · exact fun h => Finset.mem_erase.mpr ⟨fun hEq => ha (hEq ▸ h), h⟩
    rw [hSe]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ a := fun hEq => ha (hEq ▸ hx)
    exact (if_pos hne).symm

private theorem sum_sum_erase_comm {ι : Type*} [DecidableEq ι] (A B : Finset ι) (f : ι → ι → ℝ) :
    ∑ y ∈ A, ∑ s ∈ B.erase y, f s y = ∑ s ∈ B, ∑ y ∈ A.erase s, f s y := by
  calc
    ∑ y ∈ A, ∑ s ∈ B.erase y, f s y
        = ∑ y ∈ A, ∑ s ∈ B, if s ≠ y then f s y else 0 :=
          Finset.sum_congr rfl fun y _ => sum_erase_eq_sum_ite B y (fun s => f s y)
    _ = ∑ s ∈ B, ∑ y ∈ A, if s ≠ y then f s y else 0 := Finset.sum_comm
    _ = ∑ s ∈ B, ∑ y ∈ A, if y ≠ s then f s y else 0 :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by
            by_cases h : s = y
            · subst h; rfl
            · rw [if_pos h, if_pos (Ne.symm h)]
    _ = ∑ s ∈ B, ∑ y ∈ A.erase s, f s y :=
          Finset.sum_congr rfl fun s _ => (sum_erase_eq_sum_ite A s (fun y => f s y)).symm

/-- `D` is a cell, `U` are its sites that are not flipped, and `T` contains almost all sites. `φ s y` is the amplitude for the
flipped site `s` and the hole at `y`, and `ψ s` is the amplitude for the flipped site `s` and the hole next to it. If all sums
of `φ` over the flipped site vanish, then the average of `ψ` over `T` is small. -/
theorem mean_abs {ι : Type*} [DecidableEq ι] (U T : Finset ι) (hTU : T ⊆ U) (n : ℕ) (hUn : U.card ≤ n) (hn : 1 ≤ n) (ε : ℝ)
    (hε : ε ≤ 1 / 4) (hT : (1 - ε) * n ≤ T.card) (φ : ι → ι → ℂ) (ψ : ι → ℂ) (h0 : ∀ y ∈ U, ∑ s ∈ U, φ s y = 0)
    (hd : ∀ s ∈ U, φ s s = 0) :
    ‖(∑ s ∈ T, ψ s) / (T.card : ℂ)‖ ^ 2 ≤
      32 / (n : ℝ) ^ 2 * ∑ s ∈ T, ∑ y ∈ U.erase s, ‖ψ s - φ s y‖ ^ 2 + 32 / (n : ℝ) ^ 3 * ∑ s ∈ T, ‖ψ s‖ ^ 2 +
        32 * ε / (n : ℝ) ^ 2 * ∑ s ∈ U, ∑ y ∈ U.erase s, ‖φ s y‖ ^ 2 := by
  have hN_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have ht_le_m : (T.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hTU
  have hm_le_N : (U.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hUn
  have hε_nonneg : 0 ≤ ε := by
    have h1 : (1 - ε) * (n : ℝ) ≤ 1 * (n : ℝ) := by linarith [hT, ht_le_m, hm_le_N]
    have h2 : 1 - ε ≤ 1 := le_of_mul_le_mul_right h1 hN_pos
    linarith
  have ht_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ (T.card : ℝ) := by
    have h1 : (3 / 4 : ℝ) * (n : ℝ) ≤ (1 - ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hN_pos.le
    linarith
  have hm_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ (U.card : ℝ) := by linarith
  have ht_pos : (0 : ℝ) < (T.card : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (U.card : ℝ) := by linarith
  have ht_ne : (T.card : ℝ) ≠ 0 := ht_pos.ne'
  have hm_ne : (U.card : ℝ) ≠ 0 := hm_pos.ne'
  have hN_ne : (n : ℝ) ≠ 0 := hN_pos.ne'
  have hTnorm : ‖(T.card : ℂ)‖ = (T.card : ℝ) := by simp [Real.norm_eq_abs]
  have ht_inv_mul : (1 / (T.card : ℝ)) * (T.card : ℝ) = 1 := one_div_mul_cancel ht_ne
  have hm_inv_mul : (1 / (U.card : ℝ)) * (U.card : ℝ) = 1 := one_div_mul_cancel hm_ne
  have h_inv_le : 1 / (U.card : ℝ) ≤ 1 / (T.card : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hm_pos
    have h1 : (1 / (T.card : ℝ)) * (T.card : ℝ) ≤ (1 / (T.card : ℝ)) * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_left ht_le_m (div_nonneg zero_le_one ht_pos.le)
    linarith [ht_inv_mul, hm_inv_mul]
  let p : ι → ℝ := fun s => (if s ∈ T then 1 / (T.card : ℝ) else 0) - 1 / (U.card : ℝ)
  have hp_abs : ∀ s, |p s| = if s ∈ T then 1 / (T.card : ℝ) - 1 / (U.card : ℝ) else 1 / (U.card : ℝ) := by
    intro s
    by_cases hs : s ∈ T
    · simp only [p, if_pos hs]
      exact abs_of_nonneg (by linarith)
    · simp only [p, if_neg hs]
      have hle : 0 - 1 / (U.card : ℝ) ≤ 0 := by
        have : 0 ≤ 1 / (U.card : ℝ) := div_nonneg zero_le_one hm_pos.le
        linarith
      rw [abs_of_nonpos hle]
      ring
  have hp_le : ∀ s, |p s| ≤ 1 / (T.card : ℝ) := by
    intro s
    rw [hp_abs s]
    by_cases hs : s ∈ T
    · rw [if_pos hs]
      have : 0 ≤ 1 / (U.card : ℝ) := div_nonneg zero_le_one hm_pos.le
      linarith
    · rw [if_neg hs]
      exact h_inv_le
  have hp_sum : ∑ s ∈ U, |p s| ≤ 2 * ε := by
    have hrewrite :
        ∑ s ∈ U, |p s| =
          (∑ s ∈ U, if s ∈ T then 1 / (T.card : ℝ) - 2 * (1 / (U.card : ℝ)) else 0) +
            ∑ _s ∈ U, 1 / (U.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hp_abs s]
      by_cases hs : s ∈ T
      · rw [if_pos hs, if_pos hs]; ring
      · rw [if_neg hs, if_neg hs]; ring
    have hsub :
        ∑ s ∈ U, (if s ∈ T then 1 / (T.card : ℝ) - 2 * (1 / (U.card : ℝ)) else 0) =
          ∑ _s ∈ T, (1 / (T.card : ℝ) - 2 * (1 / (U.card : ℝ))) := by
      rw [← Finset.sum_subset hTU (fun s _ hs => if_neg hs)]
      exact Finset.sum_congr rfl fun s hs => if_pos hs
    have hval : ∑ s ∈ U, |p s| = 2 - 2 * (T.card : ℝ) * (1 / (U.card : ℝ)) := by
      rw [hrewrite, hsub, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      calc
        (T.card : ℝ) * (1 / (T.card : ℝ) - 2 * (1 / (U.card : ℝ))) + (U.card : ℝ) * (1 / (U.card : ℝ))
            = (1 / (T.card : ℝ)) * (T.card : ℝ) + (1 / (U.card : ℝ)) * (U.card : ℝ) -
                2 * (T.card : ℝ) * (1 / (U.card : ℝ)) := by ring
        _ = 2 - 2 * (T.card : ℝ) * (1 / (U.card : ℝ)) := by rw [ht_inv_mul, hm_inv_mul]; ring
    rw [hval]
    refine le_of_mul_le_mul_right ?_ hm_pos
    have hmul : (2 - 2 * (T.card : ℝ) * (1 / (U.card : ℝ))) * (U.card : ℝ) =
        2 * (U.card : ℝ) - 2 * (T.card : ℝ) := by
      calc
        (2 - 2 * (T.card : ℝ) * (1 / (U.card : ℝ))) * (U.card : ℝ)
            = 2 * (U.card : ℝ) - 2 * (T.card : ℝ) * ((1 / (U.card : ℝ)) * (U.card : ℝ)) := by ring
        _ = 2 * (U.card : ℝ) - 2 * (T.card : ℝ) := by rw [hm_inv_mul]; ring
    rw [hmul]
    have h1 : (1 - ε) * (U.card : ℝ) ≤ (1 - ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hm_le_N (by linarith)
    linarith [show (1 - ε) * (U.card : ℝ) = (U.card : ℝ) - ε * (U.card : ℝ) by ring]
  have hpoint : ∀ y ∈ U,
      ‖(∑ s ∈ T, ψ s) / (T.card : ℂ)‖ ^ 2 ≤
        4 / (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 +
          4 / (T.card : ℝ) ^ 2 * (if y ∈ T then ‖ψ y‖ ^ 2 else 0) +
            4 * ε / (T.card : ℝ) * ∑ s ∈ U.erase y, ‖φ s y‖ ^ 2 := by
    intro y hyU
    let P : ℂ := (∑ s ∈ T, (ψ s - φ s y)) / (T.card : ℂ)
    let R : ℂ := (∑ s ∈ T, φ s y) / (T.card : ℂ)
    have hA : (∑ s ∈ T, ψ s) / (T.card : ℂ) = P + R := by
      simp only [P, R]
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun s _ => (sub_add_cancel (ψ s) (φ s y)).symm
    have hP_sum_bound :
        ‖(∑ s ∈ T.erase y, (ψ s - φ s y)) / (T.card : ℂ)‖ ^ 2 ≤
          1 / (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 := by
      rw [norm_div, hTnorm, div_pow]
      have hcs1 : ‖∑ s ∈ T.erase y, (ψ s - φ s y)‖ ^ 2 ≤
          (∑ s ∈ T.erase y, ‖ψ s - φ s y‖) ^ 2 :=
        sq_le_sq_of_nonneg (norm_nonneg _) (norm_sum_le _ _)
      have hcs2 : (∑ s ∈ T.erase y, ‖ψ s - φ s y‖) ^ 2 ≤
          ((T.erase y).card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 :=
        sq_sum_le (T.erase y) (fun s => ‖ψ s - φ s y‖)
      have hcard_le : ((T.erase y).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_erase_le
      have hS_nonneg : 0 ≤ ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnum : ‖∑ s ∈ T.erase y, (ψ s - φ s y)‖ ^ 2 ≤
          (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 :=
        le_trans hcs1 (le_trans hcs2 (mul_le_mul_of_nonneg_right hcard_le hS_nonneg))
      refine le_of_mul_le_mul_right ?_ (pow_pos ht_pos 2)
      have hl : ‖∑ s ∈ T.erase y, (ψ s - φ s y)‖ ^ 2 / (T.card : ℝ) ^ 2 * (T.card : ℝ) ^ 2 =
          ‖∑ s ∈ T.erase y, (ψ s - φ s y)‖ ^ 2 := by
        calc
          ‖∑ s ∈ T.erase y, (ψ s - φ s y)‖ ^ 2 / (T.card : ℝ) ^ 2 * (T.card : ℝ) ^ 2
              = ‖∑ s ∈ T.erase y, (ψ s - φ s y)‖ ^ 2 * ((T.card : ℝ) ^ 2 / (T.card : ℝ) ^ 2) := by ring
          _ = ‖∑ s ∈ T.erase y, (ψ s - φ s y)‖ ^ 2 := by rw [div_self (pow_ne_zero 2 ht_ne), mul_one]
      have hr : 1 / (T.card : ℝ) * (∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2) * (T.card : ℝ) ^ 2 =
          (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 := by
        calc
          1 / (T.card : ℝ) * (∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2) * (T.card : ℝ) ^ 2
              = (1 / (T.card : ℝ)) * (T.card : ℝ) * ((T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2) := by ring
          _ = (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 := by rw [ht_inv_mul, one_mul]
      rw [hl, hr]
      exact hnum
    have hP : ‖P‖ ^ 2 ≤
        2 / (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 +
          2 / (T.card : ℝ) ^ 2 * (if y ∈ T then ‖ψ y‖ ^ 2 else 0) := by
      by_cases hyT : y ∈ T
      · have hP_split : P = (∑ s ∈ T.erase y, (ψ s - φ s y)) / (T.card : ℂ) + ψ y / (T.card : ℂ) := by
          simp only [P]
          rw [← add_div, ← Finset.add_sum_erase T (fun s => ψ s - φ s y) hyT, hd y hyU, sub_zero, add_comm]
        rw [hP_split, if_pos hyT]
        have htri := norm_add_sq_le ((∑ s ∈ T.erase y, (ψ s - φ s y)) / (T.card : ℂ)) (ψ y / (T.card : ℂ))
        have hterm2 : ‖ψ y / (T.card : ℂ)‖ ^ 2 = ‖ψ y‖ ^ 2 / (T.card : ℝ) ^ 2 := by
          rw [norm_div, hTnorm, div_pow]
        rw [hterm2] at htri
        have h2 : 2 * (1 / (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2) =
            2 / (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 := by ring
        have h3 : 2 * (‖ψ y‖ ^ 2 / (T.card : ℝ) ^ 2) = 2 / (T.card : ℝ) ^ 2 * ‖ψ y‖ ^ 2 := by ring
        linarith
      · have hTe : T.erase y = T := by
          ext s
          constructor
          · exact fun h => (Finset.mem_erase.mp h).2
          · exact fun h => Finset.mem_erase.mpr ⟨fun hEq => hyT (hEq ▸ h), h⟩
        rw [if_neg hyT, mul_zero, add_zero]
        have hP_eq : ‖P‖ ^ 2 = ‖(∑ s ∈ T.erase y, (ψ s - φ s y)) / (T.card : ℂ)‖ ^ 2 := by
          simp only [P, hTe]
        rw [hP_eq]
        have h0' : 0 ≤ 1 / (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 :=
          mul_nonneg (div_nonneg zero_le_one ht_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have h2 : 2 / (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 =
            2 * (1 / (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2) := by ring
        linarith
    have hR_eq : R = ∑ s ∈ U, ((p s : ℝ) : ℂ) * φ s y := by
      have hterm :
          ∑ s ∈ U, ((p s : ℝ) : ℂ) * φ s y =
            (∑ s ∈ U, if s ∈ T then (1 : ℂ) / (T.card : ℂ) * φ s y else 0) -
              ∑ s ∈ U, (1 : ℂ) / (U.card : ℂ) * φ s y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : s ∈ T
        · simp only [p, if_pos hs]
          push_cast
          ring
        · simp only [p, if_neg hs]
          push_cast
          ring
      have hsum1 :
          ∑ s ∈ U, (if s ∈ T then (1 : ℂ) / (T.card : ℂ) * φ s y else 0) =
            ∑ s ∈ T, (1 : ℂ) / (T.card : ℂ) * φ s y := by
        rw [← Finset.sum_subset hTU (fun s _ hs => if_neg hs)]
        exact Finset.sum_congr rfl fun s hs => if_pos hs
      have hsum2 : ∑ s ∈ U, (1 : ℂ) / (U.card : ℂ) * φ s y = 0 := by
        rw [← Finset.mul_sum, h0 y hyU, mul_zero]
      rw [hterm, hsum1, hsum2, sub_zero, ← Finset.mul_sum]
      simp only [R]
      ring
    have hR : ‖R‖ ^ 2 ≤ 2 * ε / (T.card : ℝ) * ∑ s ∈ U.erase y, ‖φ s y‖ ^ 2 := by
      have hnorm : ‖R‖ ≤ ∑ s ∈ U, |p s| * ‖φ s y‖ := by
        rw [hR_eq]
        refine le_trans (norm_sum_le U _) (le_of_eq ?_)
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [norm_mul, norm_ofReal_eq_abs]
      have hsq : ‖R‖ ^ 2 ≤ (∑ s ∈ U, |p s| * ‖φ s y‖) ^ 2 :=
        sq_le_sq_of_nonneg (norm_nonneg R) hnorm
      have hwcs :
          (∑ s ∈ U, |p s| * ‖φ s y‖) ^ 2 ≤
            (∑ s ∈ U, |p s|) * ∑ s ∈ U, |p s| * ‖φ s y‖ ^ 2 :=
        sq_sum_weighted_le U (fun s => |p s|) (fun s => ‖φ s y‖) (fun _ _ => abs_nonneg _)
      have hsec :
          ∑ s ∈ U, |p s| * ‖φ s y‖ ^ 2 ≤
            1 / (T.card : ℝ) * ∑ s ∈ U, ‖φ s y‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hp_le s) (sq_nonneg _)
      have hmul :
          (∑ s ∈ U, |p s|) * (∑ s ∈ U, |p s| * ‖φ s y‖ ^ 2) ≤
            (2 * ε) * (1 / (T.card : ℝ) * ∑ s ∈ U, ‖φ s y‖ ^ 2) :=
        mul_le_mul hp_sum hsec
          (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
          (by linarith)
      have herase : ∑ s ∈ U, ‖φ s y‖ ^ 2 = ∑ s ∈ U.erase y, ‖φ s y‖ ^ 2 := by
        rw [← Finset.add_sum_erase U (fun s => ‖φ s y‖ ^ 2) hyU, hd y hyU, norm_zero]
        ring
      have hcomb := le_trans hsq (le_trans hwcs hmul)
      rw [herase] at hcomb
      have hrw : (2 * ε) * (1 / (T.card : ℝ) * ∑ s ∈ U.erase y, ‖φ s y‖ ^ 2) =
          2 * ε / (T.card : ℝ) * ∑ s ∈ U.erase y, ‖φ s y‖ ^ 2 := by ring
      linarith
    rw [hA]
    have htri := norm_add_sq_le P R
    have hc1 : 2 * (2 / (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2) =
        4 / (T.card : ℝ) * ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 := by ring
    have hc2 : 2 * (2 / (T.card : ℝ) ^ 2 * (if y ∈ T then ‖ψ y‖ ^ 2 else 0)) =
        4 / (T.card : ℝ) ^ 2 * (if y ∈ T then ‖ψ y‖ ^ 2 else 0) := by ring
    have hc3 : 2 * (2 * ε / (T.card : ℝ) * ∑ s ∈ U.erase y, ‖φ s y‖ ^ 2) =
        4 * ε / (T.card : ℝ) * ∑ s ∈ U.erase y, ‖φ s y‖ ^ 2 := by ring
    linarith
  have hsum_U :
      (U.card : ℝ) * ‖(∑ s ∈ T, ψ s) / (T.card : ℂ)‖ ^ 2 ≤
        4 / (T.card : ℝ) * ∑ s ∈ T, ∑ y ∈ U.erase s, ‖ψ s - φ s y‖ ^ 2 +
          4 / (T.card : ℝ) ^ 2 * ∑ s ∈ T, ‖ψ s‖ ^ 2 +
            4 * ε / (T.card : ℝ) * ∑ s ∈ U, ∑ y ∈ U.erase s, ‖φ s y‖ ^ 2 := by
    have hle := Finset.sum_le_sum hpoint
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    have hS1 :
        ∑ y ∈ U, ∑ s ∈ T.erase y, ‖ψ s - φ s y‖ ^ 2 =
          ∑ s ∈ T, ∑ y ∈ U.erase s, ‖ψ s - φ s y‖ ^ 2 :=
      sum_sum_erase_comm U T (fun s y => ‖ψ s - φ s y‖ ^ 2)
    have hS2 : ∑ y ∈ U, (if y ∈ T then ‖ψ y‖ ^ 2 else 0) = ∑ s ∈ T, ‖ψ s‖ ^ 2 := by
      rw [← Finset.sum_subset hTU (fun y _ hy => if_neg hy)]
      exact Finset.sum_congr rfl fun y hy => if_pos hy
    have hS3 :
        ∑ y ∈ U, ∑ s ∈ U.erase y, ‖φ s y‖ ^ 2 =
          ∑ s ∈ U, ∑ y ∈ U.erase s, ‖φ s y‖ ^ 2 :=
      sum_sum_erase_comm U U (fun s y => ‖φ s y‖ ^ 2)
    rw [hS1, hS2, hS3] at hle
    exact hle
  have hmt : (9 / 16 : ℝ) * (n : ℝ) ^ 2 ≤ (U.card : ℝ) * (T.card : ℝ) := by
    have hmul := mul_le_mul hm_ge ht_ge (by linarith) hm_pos.le
    linarith [show ((3 / 4 : ℝ) * (n : ℝ)) * ((3 / 4 : ℝ) * (n : ℝ)) = (9 / 16 : ℝ) * (n : ℝ) ^ 2 by ring]
  have hmt2 : (27 / 64 : ℝ) * (n : ℝ) ^ 3 ≤ (U.card : ℝ) * (T.card : ℝ) ^ 2 := by
    have hmul := mul_le_mul hmt ht_ge (by linarith) (mul_nonneg hm_pos.le ht_pos.le)
    linarith [show ((9 / 16 : ℝ) * (n : ℝ) ^ 2) * ((3 / 4 : ℝ) * (n : ℝ)) = (27 / 64 : ℝ) * (n : ℝ) ^ 3 by ring,
      show ((U.card : ℝ) * (T.card : ℝ)) * (T.card : ℝ) = (U.card : ℝ) * (T.card : ℝ) ^ 2 by ring]
  have hcoeff1 : 4 / (T.card : ℝ) ≤ (U.card : ℝ) * (32 / (n : ℝ) ^ 2) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos ht_pos (pow_pos hN_pos 2))
    have hl : 4 / (T.card : ℝ) * ((T.card : ℝ) * (n : ℝ) ^ 2) = 4 * (n : ℝ) ^ 2 := by
      calc
        4 / (T.card : ℝ) * ((T.card : ℝ) * (n : ℝ) ^ 2)
            = 4 * ((T.card : ℝ) / (T.card : ℝ)) * (n : ℝ) ^ 2 := by ring
        _ = 4 * (n : ℝ) ^ 2 := by rw [div_self ht_ne, mul_one]
    have hr : (U.card : ℝ) * (32 / (n : ℝ) ^ 2) * ((T.card : ℝ) * (n : ℝ) ^ 2) =
        32 * ((U.card : ℝ) * (T.card : ℝ)) := by
      calc
        (U.card : ℝ) * (32 / (n : ℝ) ^ 2) * ((T.card : ℝ) * (n : ℝ) ^ 2)
            = 32 * ((U.card : ℝ) * (T.card : ℝ)) * ((n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by ring
        _ = 32 * ((U.card : ℝ) * (T.card : ℝ)) := by rw [div_self (pow_ne_zero 2 hN_ne), mul_one]
    rw [hl, hr]
    linarith [sq_nonneg (n : ℝ)]
  have hcoeff2 : 4 / (T.card : ℝ) ^ 2 ≤ (U.card : ℝ) * (32 / (n : ℝ) ^ 3) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos ht_pos 2) (pow_pos hN_pos 3))
    have hl : 4 / (T.card : ℝ) ^ 2 * ((T.card : ℝ) ^ 2 * (n : ℝ) ^ 3) = 4 * (n : ℝ) ^ 3 := by
      calc
        4 / (T.card : ℝ) ^ 2 * ((T.card : ℝ) ^ 2 * (n : ℝ) ^ 3)
            = 4 * ((T.card : ℝ) ^ 2 / (T.card : ℝ) ^ 2) * (n : ℝ) ^ 3 := by ring
        _ = 4 * (n : ℝ) ^ 3 := by rw [div_self (pow_ne_zero 2 ht_ne), mul_one]
    have hr : (U.card : ℝ) * (32 / (n : ℝ) ^ 3) * ((T.card : ℝ) ^ 2 * (n : ℝ) ^ 3) =
        32 * ((U.card : ℝ) * (T.card : ℝ) ^ 2) := by
      calc
        (U.card : ℝ) * (32 / (n : ℝ) ^ 3) * ((T.card : ℝ) ^ 2 * (n : ℝ) ^ 3)
            = 32 * ((U.card : ℝ) * (T.card : ℝ) ^ 2) * ((n : ℝ) ^ 3 / (n : ℝ) ^ 3) := by ring
        _ = 32 * ((U.card : ℝ) * (T.card : ℝ) ^ 2) := by rw [div_self (pow_ne_zero 3 hN_ne), mul_one]
    rw [hl, hr]
    have hN3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hN_pos 3
    linarith
  have hcoeff3 : 4 * ε / (T.card : ℝ) ≤ (U.card : ℝ) * (32 * ε / (n : ℝ) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hcoeff1 hε_nonneg
    have hl : ε * (4 / (T.card : ℝ)) = 4 * ε / (T.card : ℝ) := by ring
    have hr : ε * ((U.card : ℝ) * (32 / (n : ℝ) ^ 2)) = (U.card : ℝ) * (32 * ε / (n : ℝ) ^ 2) := by ring
    rw [hl, hr] at h
    exact h
  have hS1_nonneg : 0 ≤ ∑ s ∈ T, ∑ y ∈ U.erase s, ‖ψ s - φ s y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2_nonneg : 0 ≤ ∑ s ∈ T, ‖ψ s‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS3_nonneg : 0 ≤ ∑ s ∈ U, ∑ y ∈ U.erase s, ‖φ s y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_of_mul_le_mul_left ?_ hm_pos
  have h1 := mul_le_mul_of_nonneg_right hcoeff1 hS1_nonneg
  have h2 := mul_le_mul_of_nonneg_right hcoeff2 hS2_nonneg
  have h3 := mul_le_mul_of_nonneg_right hcoeff3 hS3_nonneg
  have hrhs_eq :
      (U.card : ℝ) *
          (32 / (n : ℝ) ^ 2 * ∑ s ∈ T, ∑ y ∈ U.erase s, ‖ψ s - φ s y‖ ^ 2 +
            32 / (n : ℝ) ^ 3 * ∑ s ∈ T, ‖ψ s‖ ^ 2 +
              32 * ε / (n : ℝ) ^ 2 * ∑ s ∈ U, ∑ y ∈ U.erase s, ‖φ s y‖ ^ 2) =
        (U.card : ℝ) * (32 / (n : ℝ) ^ 2) * ∑ s ∈ T, ∑ y ∈ U.erase s, ‖ψ s - φ s y‖ ^ 2 +
          (U.card : ℝ) * (32 / (n : ℝ) ^ 3) * ∑ s ∈ T, ‖ψ s‖ ^ 2 +
            (U.card : ℝ) * (32 * ε / (n : ℝ) ^ 2) * ∑ s ∈ U, ∑ y ∈ U.erase s, ‖φ s y‖ ^ 2 := by
    ring
  linarith

end HubbardTexture
