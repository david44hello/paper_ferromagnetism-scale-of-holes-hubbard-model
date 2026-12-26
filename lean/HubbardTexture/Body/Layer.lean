-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Flip.Cube

/-! # Poincaré's inequality on a cube without its centre -/

@[expose] public section

noncomputable section

namespace HubbardTexture

private lemma mem_box {b : ℕ} {x : Z3} : x ∈ box b ↔ ∀ j, -(b : ℤ) ≤ x j ∧ x j ≤ b := by
  simp only [box, Finset.mem_Icc, Pi.le_def]
  exact forall_and.symm

private lemma ez_apply (a k : Fin 3) : ez a k = if k = a then 1 else 0 := by
  simp [ez, stepZ, Pi.single_apply]

private lemma boxE'_nonneg (b : ℕ) (β : Z3 → ℂ) : 0 ≤ boxE' b β :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => by split_ifs <;> positivity

/-- `|β(x) - β(x')|²` is bounded by the energy, with a constant that does not depend on `β`. -/
private def Good (b : ℕ) (x x' : Z3) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ β : Z3 → ℂ, ‖β x - β x'‖ ^ 2 ≤ C * boxE' b β

private lemma Good.trans {b : ℕ} {x y z : Z3} (h : Good b x y) (h' : Good b y z) : Good b x z := by
  obtain ⟨C, hC, h1⟩ := h
  obtain ⟨C', hC', h2⟩ := h'
  refine ⟨2 * C + 2 * C', by positivity, fun β => ?_⟩
  have h3 : ‖β x - β z‖ ≤ ‖β x - β y‖ + ‖β y - β z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [h1 β, h2 β, sq_nonneg (‖β x - β y‖ - ‖β y - β z‖)]

private lemma good_step {b : ℕ} {x : Z3} (hx : x ∈ box b) (a : Fin 3) (hx' : x + ez a ∈ box b) (h0 : x ≠ 0)
    (h0' : x + ez a ≠ 0) : Good b x (x + ez a) := by
  classical
  refine ⟨1, zero_le_one, fun β => ?_⟩
  rw [one_mul, norm_sub_rev]
  have h1 : ∀ a', 0 ≤ ∑ x ∈ box b, (if x + ez a' ∈ box b ∧ x ≠ 0 ∧ x + ez a' ≠ 0 then ‖β (x + ez a') - β x‖ ^ 2 else 0) :=
    fun a' => Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  unfold boxE'
  refine le_trans ?_ (Finset.single_le_sum (fun a' _ => ?_) (Finset.mem_univ a))
  · refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun x' _ => ?_) hx)
    · rw [ite_eq_left ⟨hx', h0, h0'⟩]
    · split_ifs <;> positivity
  · exact Finset.sum_nonneg fun x _ => by split_ifs <;> positivity

private lemma good_up (b : ℕ) (i j : Fin 3) (hij : j ≠ i) : ∀ (n : ℕ) (x : Z3), x ∈ box b → x j ≠ 0 →
    ((b : ℤ) - x i).toNat = n → Good b x (Function.update x i (b : ℤ)) := by
  intro n
  induction n with
  | zero =>
    intro x hx _ hn
    have h1 : x i = b := by
      have := (mem_box.1 hx i).2
      omega
    have e : Function.update x i (b : ℤ) = x := by
      funext k
      by_cases hk : k = i
      · subst hk; rw [Function.update_self, h1]
      · rw [Function.update_of_ne hk]
    rw [e]
    exact ⟨0, le_rfl, fun β => by simp⟩
  | succ n ih =>
    intro x hx hj hn
    have h1 := mem_box.1 hx
    have h2 : ∀ k, (x + ez i) k = x k + if k = i then 1 else 0 := fun k => by rw [Pi.add_apply, ez_apply]
    have hx' : x + ez i ∈ box b := by
      refine mem_box.2 fun k => ?_
      rw [h2]
      have h3 := h1 k
      by_cases hk : k = i
      · subst hk
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right hk]
        omega
    have hj' : (x + ez i) j ≠ 0 := by rw [h2, ite_eq_right hij, add_zero]; exact hj
    have e : Function.update (x + ez i) i (b : ℤ) = Function.update x i (b : ℤ) := by
      funext k
      by_cases hk : k = i
      · subst hk; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, h2, ite_eq_right hk, add_zero]
    have h4 := ih (x + ez i) hx' hj' (by rw [h2, ite_eq_left rfl]; omega)
    rw [e] at h4
    exact (good_step hx i hx' (fun h => hj (by rw [h]; rfl)) (fun h => hj' (by rw [h]; rfl))).trans h4

private lemma update_mem {b : ℕ} {x : Z3} (hx : x ∈ box b) (i : Fin 3) : Function.update x i (b : ℤ) ∈ box b := by
  refine mem_box.2 fun k => ?_
  by_cases hk : k = i
  · subst hk; rw [Function.update_self]; omega
  · rw [Function.update_of_ne hk]; exact mem_box.1 hx k

private lemma good_corner {b : ℕ} (hb : 1 ≤ b) {x : Z3} (hx : x ∈ box b) (h0 : x ≠ 0) : Good b x fun _ => (b : ℤ) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.1 h0
  obtain ⟨i, i', h1, h2, h3, h4⟩ : ∃ i i' : Fin 3, i ≠ j ∧ i' ≠ j ∧ i ≠ i' ∧ ∀ k, k = j ∨ k = i ∨ k = i' := by
    clear hj
    revert j
    decide
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have g1 := good_up b i j h1.symm _ x hx hj rfl
  have m1 := update_mem hx i
  have g2 := good_up b i' j h2.symm _ _ m1 (by rw [Function.update_of_ne h1.symm]; exact hj) rfl
  have m2 := update_mem m1 i'
  have g3 := good_up b j i h1 _ _ m2 (by rw [Function.update_of_ne h3, Function.update_self]; exact hbz) rfl
  have e : Function.update (Function.update (Function.update x i (b : ℤ)) i' (b : ℤ)) j (b : ℤ) = fun _ => (b : ℤ) := by
    funext k
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]
    · rw [Function.update_of_ne hk]
      by_cases hk' : k = i'
      · subst hk'; rw [Function.update_self]
      · rw [Function.update_of_ne hk']
        have : k = i := by
          rcases h4 k with h | h | h
          · exact absurd h hk
          · exact h
          · exact absurd h hk'
        subst this
        rw [Function.update_self]
  rw [e] at g3
  exact (g1.trans g2).trans g3

private lemma paths (b : ℕ) (hb : 1 ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ β : Z3 → ℂ, ∀ x ∈ box b, x ≠ 0 → ∀ x' ∈ box b, x' ≠ 0 →
    ‖β x - β x'‖ ^ 2 ≤ C * boxE' b β := by
  have h1 : ∀ x : Z3, ∃ C : ℝ, 0 ≤ C ∧ (x ∈ box b → x ≠ 0 → ∀ β : Z3 → ℂ, ‖β x - β fun _ => (b : ℤ)‖ ^ 2 ≤ C * boxE' b β) := by
    intro x
    by_cases h : x ∈ box b ∧ x ≠ 0
    · obtain ⟨C, hC, h2⟩ := good_corner hb h.1 h.2
      exact ⟨C, hC, fun _ _ => h2⟩
    · exact ⟨0, le_rfl, fun h2 h3 => absurd ⟨h2, h3⟩ h⟩
  choose C hC hC2 using h1
  have hS : ∀ x ∈ box b, C x ≤ ∑ x' ∈ box b, C x' := fun x hx => Finset.single_le_sum (fun x' _ => hC x') hx
  have hS0 : 0 ≤ ∑ x' ∈ box b, C x' := Finset.sum_nonneg fun x' _ => hC x'
  refine ⟨4 * ∑ x' ∈ box b, C x' + 1, by positivity, fun β x hx h0 x' hx' h0' => ?_⟩
  have hE := boxE'_nonneg b β
  have h3 := (hC2 x hx h0 β).trans (mul_le_mul_of_nonneg_right (hS x hx) hE)
  have h4 := (hC2 x' hx' h0' β).trans (mul_le_mul_of_nonneg_right (hS x' hx') hE)
  rw [norm_sub_rev] at h4
  have h5 : ‖β x - β x'‖ ≤ ‖β x - β fun _ => (b : ℤ)‖ + ‖(β fun _ => (b : ℤ)) - β x'‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  nlinarith [sq_nonneg (‖β x - β fun _ => (b : ℤ)‖ - ‖(β fun _ => (b : ℤ)) - β x'‖)]

private lemma card_box (b : ℕ) : (box b).card = (2 * b + 1) ^ 3 := by
  have h1 : ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 := by omega
  rw [box, Pi.card_Icc]
  simp only [Int.card_Icc, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

open Classical in
private lemma card_layer (b : ℕ) (a : Fin 3) (k : ℤ) (hk : |k| ≤ b) :
    ((box b).filter fun x => x a = k).card = (2 * b + 1) ^ 2 := by
  have h1 : ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 := by omega
  have h2 : (box b).filter (fun x => x a = k) =
      Fintype.piFinset fun j => if j = a then ({k} : Finset ℤ) else Finset.Icc (-(b : ℤ)) b := by
    ext x
    rw [Finset.mem_filter, mem_box, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h3, h4⟩ j
      by_cases hj : j = a
      · subst hj; rw [ite_eq_left rfl]; exact Finset.mem_singleton.2 h4
      · rw [ite_eq_right hj]; exact Finset.mem_Icc.2 (h3 j)
    · intro h3
      have h4 : x a = k := by
        have := h3 a
        rw [ite_eq_left rfl] at this
        exact Finset.mem_singleton.1 this
      refine ⟨fun j => ?_, h4⟩
      by_cases hj : j = a
      · subst hj; rw [h4]; exact abs_le.1 hk
      · have := h3 j
        rw [ite_eq_right hj] at this
        exact Finset.mem_Icc.1 this
  have h3 : ∀ j, (if j = a then ({k} : Finset ℤ) else Finset.Icc (-(b : ℤ)) b).card = if j = a then 1 else 2 * b + 1 := by
    intro j
    split_ifs
    · rfl
    · rw [Int.card_Icc, h1]
  rw [h2, Fintype.card_piFinset, Finset.prod_congr rfl fun j _ => h3 j, Fin.prod_univ_three]
  fin_cases a <;> simp <;> ring

open Classical in
/-- The sum over a cube is bounded by `16 b` times the sum over one layer and the energy on the bonds that do not touch `0`. -/
theorem layer_poincare (b : ℕ) (hb : 1 ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ β : Z3 → ℂ, β 0 = 0 → ∀ (a : Fin 3) (k : ℤ), |k| ≤ b →
    ∑ x ∈ box b, ‖β x‖ ^ 2 ≤ 16 * b * ∑ x ∈ (box b).filter (fun x => x a = k), ‖β x‖ ^ 2 + C * boxE' b β := by
  obtain ⟨C, hC, hp⟩ := paths b hb
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨2 * (2 * b + 1) ^ 3 * C, by positivity, fun β hβ a k hk => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset Z3, S = (box b).filter fun x => x a = k := ⟨_, rfl⟩
  have hSc : S.card = (2 * b + 1) ^ 2 := by rw [hS]; exact card_layer b a k hk
  have hE := boxE'_nonneg b β
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (S.erase 0).card := ⟨_, rfl⟩
  have hn1 : 4 * (b : ℝ) * (b + 1) ≤ n := by
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := (0 : Z3))
    rw [hSc, ← hn] at h1
    have h2 : (2 * b + 1) ^ 2 ≤ n + 1 := by omega
    have h3 : ((2 * b + 1 : ℕ) : ℝ) ^ 2 ≤ n + 1 := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hSig : ∑ x ∈ S.erase 0, ‖β x‖ ^ 2 ≤ ∑ x ∈ S, ‖β x‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun x _ _ => sq_nonneg _
  have hx : ∀ x ∈ box b, ‖β x‖ ^ 2 ≤ 2 / n * ∑ x ∈ S, ‖β x‖ ^ 2 + 2 * C * boxE' b β := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, hβ, norm_zero, zero_pow two_ne_zero]
      positivity
    · have h1 : ∀ x' ∈ S.erase 0, ‖β x‖ ^ 2 ≤ 2 * ‖β x'‖ ^ 2 + 2 * C * boxE' b β := by
        intro x' hx'
        obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hx'
        rw [hS] at h3
        have h4 := hp β x hx h0 x' (Finset.mem_filter.1 h3).1 h2
        have h5 : ‖β x‖ ≤ ‖β x'‖ + ‖β x - β x'‖ := by
          calc ‖β x‖ = ‖β x' + (β x - β x')‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        nlinarith [sq_nonneg (‖β x'‖ - ‖β x - β x'‖)]
      have h2 := Finset.sum_le_sum h1
      rw [Finset.sum_const, ← hn, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, ← hn,
        nsmul_eq_mul] at h2
      have h3 : (n : ℝ) * ‖β x‖ ^ 2 ≤ n * (2 / n * ∑ x ∈ S, ‖β x‖ ^ 2 + 2 * C * boxE' b β) := by
        have h4 : (n : ℝ) * (2 / n * ∑ x ∈ S, ‖β x‖ ^ 2 + 2 * C * boxE' b β) =
            2 * ∑ x ∈ S, ‖β x‖ ^ 2 + n * (2 * C * boxE' b β) := by field_simp
        rw [h4]
        linarith
      exact le_of_mul_le_mul_left h3 hn0
  have h1 := Finset.sum_le_sum hx
  rw [Finset.sum_const, card_box, nsmul_eq_mul] at h1
  push_cast at h1
  have hSig0 : 0 ≤ ∑ x ∈ S, ‖β x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have h2 : (2 * (b : ℝ) + 1) ^ 3 * (2 / n) ≤ 16 * b := by
    rw [mul_div_assoc', div_le_iff₀ hn0]
    have h3 := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ 16 * (b : ℝ))
    nlinarith [mul_nonneg (by positivity : 0 ≤ (b : ℝ)) (sub_nonneg.2 hbr), pow_pos (by linarith : (0 : ℝ) < b) 3]
  have h3 := mul_le_mul_of_nonneg_right h2 hSig0
  rw [← hS]
  linarith

end HubbardTexture
