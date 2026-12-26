-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Flip.Defs

/-! # The energy of the dipoles is bounded by the free bonds -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

variable {L : ℕ} [NeZero L]

/-- A free term of the direction `d` at the site `x`. -/
private def dfG (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) (d : Fin 3) (x : T3 L) : ℝ :=
  open Classical in if freeBond l v ω d x then ‖β (x + ee d) - β x‖ ^ 2 else 0

private lemma dfG_nonneg (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) (d : Fin 3) (x : T3 L) :
    0 ≤ dfG l v ω β d x := by
  unfold dfG
  split_ifs
  · positivity
  · exact le_refl _

private lemma dfG_shift (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) (d : Fin 3) (k : T3 L) :
    ∑ y, dfG l v ω β d (y + k) = ∑ x, dfG l v ω β d x :=
  Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)

private lemma df_four (A B C D : ℂ) :
    ‖A + B + C - D‖ ^ 2 ≤ 4 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + ‖D‖ ^ 2) := by
  have h1 := norm_sub_le (A + B + C) D
  have h2 := norm_add_le (A + B) C
  have h3 := norm_add_le A B
  have h : ‖A + B + C - D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by linarith
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖A‖ - ‖B‖), sq_nonneg (‖A‖ - ‖C‖), sq_nonneg (‖A‖ - ‖D‖),
    sq_nonneg (‖B‖ - ‖C‖), sq_nonneg (‖B‖ - ‖D‖), sq_nonneg (‖C‖ - ‖D‖)]

/-- A number `±1` is not zero modulo `L`. -/
private lemma df_cast_ne (hL : 1 < L) (s : ℤ) (hs : s = 1 ∨ s = -1) : ((s : ℤ) : ZMod L) ≠ 0 := by
  haveI : Fact (1 < L) := ⟨hL⟩
  rcases hs with rfl | rfl
  · rw [Int.cast_one]
    exact one_ne_zero
  · rw [Int.cast_neg, Int.cast_one]
    exact neg_ne_zero.mpr one_ne_zero

/-- The sites around an isolated site lie in its cell and are not flipped. -/
private lemma df_site (b l : ℕ) (hb : 1 ≤ b) (hL : 1 < L) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (y : T3 L) (hy : Isolated b l v Y ω y) (z : T3 L) (u : Fin 3 → ℤ)
    (hu : ∀ j, u j = 0 ∨ u j = 1 ∨ u j = -1) (i : Fin 3) (hi : u i = 1 ∨ u i = -1)
    (hz : z = y + fun j => (u j : ZMod L)) :
    cellIdx l v z = cellIdx l v y ∧ z ∉ (ω (cellIdx l v y)).2 := by
  have hnear : Near (2 * b) y z := by
    refine ⟨u, fun j => ?_, hz⟩
    have hb' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    rw [abs_le]
    push_cast
    rcases hu j with h | h | h <;> rw [h] <;> constructor <;> linarith
  have hne : z ≠ y := by
    intro h
    have h1 := congrFun hz i
    rw [h, Pi.add_apply] at h1
    exact df_cast_ne hL (u i) hi (left_eq_add.mp h1)
  obtain ⟨hc, -, hf⟩ := hy z hnear
  refine ⟨hc, fun hm => hf hne ?_⟩
  unfold Flipped
  rw [hc]
  exact hm

/-- A bond between two such sites is free. -/
private lemma df_bond (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) (y x z : T3 L) (d : Fin 3)
    (hz : x + ee d = z)
    (hx : cellIdx l v x = cellIdx l v y ∧ x ∉ (ω (cellIdx l v y)).2)
    (hx' : cellIdx l v z = cellIdx l v y ∧ z ∉ (ω (cellIdx l v y)).2) :
    dfG l v ω β d x = ‖β z - β x‖ ^ 2 := by
  subst hz
  have hfree : freeBond l v ω d x := by
    refine ⟨hx.1.trans hx'.1.symm, ?_, ?_⟩
    · rw [hx.1]
      exact hx.2
    · rw [hx.1]
      exact hx'.2
  unfold dfG
  rw [if_pos hfree]

/-- The way around the site `y` in four steps. -/
private lemma df_path (b l : ℕ) (hb : 1 ≤ b) (hL : 1 < L) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) (y : T3 L) (hy : Isolated b l v Y ω y) (a c : Fin 3) (hac : a ≠ c) :
    ‖β (y + ee a) - β (y - ee a)‖ ^ 2 ≤
      4 * (dfG l v ω β c (y + -ee a) + dfG l v ω β a (y + (-ee a + ee c)) + dfG l v ω β a (y + ee c) +
        dfG l v ω β c (y + ee a)) := by
  have key : ∀ (s t : ℤ), (s = 0 ∨ s = 1 ∨ s = -1) → (t = 0 ∨ t = 1 ∨ t = -1) →
      ((s = 1 ∨ s = -1) ∨ (t = 1 ∨ t = -1)) → ∀ z : T3 L,
      (z = y + fun j => ((if j = a then s else if j = c then t else 0 : ℤ) : ZMod L)) →
      cellIdx l v z = cellIdx l v y ∧ z ∉ (ω (cellIdx l v y)).2 := by
    intro s t hs ht hst z hz
    have hu : ∀ j : Fin 3, (if j = a then s else if j = c then t else 0) = 0 ∨
        (if j = a then s else if j = c then t else 0) = 1 ∨
        (if j = a then s else if j = c then t else 0) = -1 := by
      intro j
      split_ifs
      · exact hs
      · exact ht
      · exact Or.inl rfl
    rcases hst with h | h
    · refine df_site b l hb hL v Y ω y hy z (fun j => if j = a then s else if j = c then t else 0) hu a ?_ hz
      simpa using h
    · refine df_site b l hb hL v Y ω y hy z (fun j => if j = a then s else if j = c then t else 0) hu c ?_ hz
      simpa [hac.symm] using h
  have p0 := key (-1) 0 (by norm_num) (by norm_num) (by norm_num) (y + -ee a) (by
    funext j
    by_cases h1 : j = a
    · subst h1
      simp
    · by_cases h2 : j = c
      · subst h2
        simp [h1]
      · simp [h1, h2])
  have p1 := key (-1) 1 (by norm_num) (by norm_num) (by norm_num) (y + (-ee a + ee c)) (by
    funext j
    by_cases h1 : j = a
    · subst h1
      simp [hac]
    · by_cases h2 : j = c
      · subst h2
        simp [h1]
      · simp [h1, h2])
  have p2 := key 0 1 (by norm_num) (by norm_num) (by norm_num) (y + ee c) (by
    funext j
    by_cases h1 : j = a
    · subst h1
      simp [hac]
    · by_cases h2 : j = c
      · subst h2
        simp [h1]
      · simp [h1, h2])
  have p3 := key 1 1 (by norm_num) (by norm_num) (by norm_num) (y + (ee a + ee c)) (by
    funext j
    by_cases h1 : j = a
    · subst h1
      simp [hac]
    · by_cases h2 : j = c
      · subst h2
        simp [h1]
      · simp [h1, h2])
  have p4 := key 1 0 (by norm_num) (by norm_num) (by norm_num) (y + ee a) (by
    funext j
    by_cases h1 : j = a
    · subst h1
      simp
    · by_cases h2 : j = c <;> simp [h1, h2, Pi.single_apply])
  rw [df_bond l v ω β y _ (y + (-ee a + ee c)) c (by abel) p0 p1,
    df_bond l v ω β y _ (y + ee c) a (by abel) p1 p2,
    df_bond l v ω β y _ (y + (ee a + ee c)) a (by abel) p2 p3,
    df_bond l v ω β y _ (y + (ee a + ee c)) c (by abel) p4 p3, sub_eq_add_neg y (ee a)]
  have h := df_four (β (y + (-ee a + ee c)) - β (y + -ee a)) (β (y + ee c) - β (y + (-ee a + ee c)))
    (β (y + (ee a + ee c)) - β (y + ee c)) (β (y + (ee a + ee c)) - β (y + ee a))
  have e : β (y + (-ee a + ee c)) - β (y + -ee a) + (β (y + ee c) - β (y + (-ee a + ee c))) +
      (β (y + (ee a + ee c)) - β (y + ee c)) - (β (y + (ee a + ee c)) - β (y + ee a)) =
      β (y + ee a) - β (y + -ee a) := by abel
  rw [e] at h
  exact h

/-- For every `b ≥ 1` the hole can go around an isolated flipped site in four steps. So the differences across the flipped
sites are bounded by the free bonds. -/
theorem dipE_le_freeE (b l : ℕ) (hb : 1 ≤ b) (hL : 8 * b + 4 ≤ L) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) : dipE b l v Y ω β ≤ 48 * freeE l v ω β := by
  have hL1 : 1 < L := by omega
  have hfree : freeE l v ω β = ∑ d, ∑ x, dfG l v ω β d x := rfl
  have hS : ∀ d, 0 ≤ ∑ x, dfG l v ω β d x := fun d => Finset.sum_nonneg fun x _ => dfG_nonneg l v ω β d x
  have hac : ∀ a : Fin 3, a ≠ a + 1 := by decide
  have hstep : dipE b l v Y ω β ≤ ∑ y, ∑ a : Fin 3,
      4 * (dfG l v ω β (a + 1) (y + -ee a) + dfG l v ω β a (y + (-ee a + ee (a + 1))) +
        dfG l v ω β a (y + ee (a + 1)) + dfG l v ω β (a + 1) (y + ee a)) := by
    unfold dipE
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h
    · exact Finset.sum_le_sum fun a _ => df_path b l hb hL1 v Y ω β y h.2 a (a + 1) (hac a)
    · refine Finset.sum_nonneg fun a _ => ?_
      have h1 := dfG_nonneg l v ω β (a + 1) (y + -ee a)
      have h2 := dfG_nonneg l v ω β a (y + (-ee a + ee (a + 1)))
      have h3 := dfG_nonneg l v ω β a (y + ee (a + 1))
      have h4 := dfG_nonneg l v ω β (a + 1) (y + ee a)
      linarith
  have hsum : ∀ a : Fin 3, ∑ y, 4 * (dfG l v ω β (a + 1) (y + -ee a) + dfG l v ω β a (y + (-ee a + ee (a + 1))) +
        dfG l v ω β a (y + ee (a + 1)) + dfG l v ω β (a + 1) (y + ee a)) ≤ 16 * freeE l v ω β := by
    intro a
    have hle : ∀ d, ∑ x, dfG l v ω β d x ≤ freeE l v ω β := by
      intro d
      rw [hfree]
      exact Finset.single_le_sum (f := fun d => ∑ x, dfG l v ω β d x) (fun d _ => hS d) (Finset.mem_univ d)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      dfG_shift, dfG_shift, dfG_shift, dfG_shift]
    have h1 := hle a
    have h2 := hle (a + 1)
    linarith
  rw [Finset.sum_comm] at hstep
  have htot := Finset.sum_le_sum fun (a : Fin 3) (_ : a ∈ Finset.univ) => hsum a
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  push_cast at htot
  linarith

end HubbardTexture
