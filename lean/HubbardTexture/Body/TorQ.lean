-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Body.Vec
public import HubbardTexture.Flip.Defs

/-! # The bounded form on the torus -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open scoped ComplexConjugate
open HubbardDoping.Spin (ip)

variable {L : ℕ} [NeZero L]

/-- `𝒬_{s,a}[F]` on the torus, with `A(x) = α + θ |χ(x)⟩⟨χ(x)|`. -/
def torQ (χ F : T3 L → Fin 2 → ℂ) (a : Fin 3) (s : ℕ) : ℝ :=
  1 / (2 * (s : ℝ) ^ 2) * ∑ x, (formA (χ x) (F (x + Pi.single a (s : ZMod L)) - F x) +
    formA (χ (x + Pi.single a (s : ZMod L))) (F (x + Pi.single a (s : ZMod L)) - F x))

/-- `𝒬̄[F] = ∑_a ∫ 𝒬_{s,a}[F] dν(s)` on the torus. -/
def torQbar (n₀ s₀ : ℕ) (χ F : T3 L → Fin 2 → ℂ) : ℝ := ∑ a, scaleAvg n₀ s₀ (torQ χ F a)

theorem torQ_nonneg (χ F : T3 L → Fin 2 → ℂ) (a : Fin 3) (s : ℕ) : 0 ≤ torQ χ F a s :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => add_nonneg (formA_nonneg _ _) (formA_nonneg _ _))

/-! ### Means over the scales -/

theorem scaleAvg_mono (n₀ s₀ : ℕ) {φ ψ : ℕ → ℝ} (h : ∀ s, s₀ ≤ s → s < 2 ^ n₀ * s₀ → φ s ≤ ψ s) :
    scaleAvg n₀ s₀ φ ≤ scaleAvg n₀ s₀ ψ := by
  unfold scaleAvg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun s hs => ?_) (by positivity)) (by positivity)
  rw [Finset.mem_Ico] at hs
  have hi' : i + 1 ≤ n₀ := Finset.mem_range.1 hi
  have h2 : 2 ^ (i + 1) ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by norm_num) hi'
  exact h s (le_trans (Nat.le_mul_of_pos_left s₀ (by positivity)) hs.1) (hs.2.trans_le (Nat.mul_le_mul_right s₀ h2))

theorem scaleAvg_affine (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (φ : ℕ → ℝ) (A B : ℝ) :
    scaleAvg n₀ s₀ (fun s => A * φ s + B) = A * scaleAvg n₀ s₀ φ + B := by
  have hn0 : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : n₀ ≠ 0)
  have hs0 : (s₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : s₀ ≠ 0)
  have h1 : ∀ i : ℕ, 1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), (A * φ s + B) =
      A * (1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), φ s) + B := by
    intro i
    have hc : 2 ^ (i + 1) * s₀ - 2 ^ i * s₀ = 2 ^ i * s₀ := by
      rw [show 2 ^ (i + 1) * s₀ = 2 ^ i * s₀ + 2 ^ i * s₀ by ring, Nat.add_sub_cancel]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, hc, nsmul_eq_mul]
    push_cast
    field_simp
  unfold scaleAvg
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have h2 : ∀ X : ℝ, 1 / (n₀ : ℝ) * (A * X + n₀ * B) = A * (1 / (n₀ : ℝ) * X) + B := fun X => by field_simp
  exact h2 _

theorem scaleAvg_sum (n₀ s₀ : ℕ) {ι : Type*} (I : Finset ι) (φ : ι → ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun s => ∑ i ∈ I, φ i s) = ∑ i ∈ I, scaleAvg n₀ s₀ (φ i) := by
  unfold scaleAvg
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (fun t => 1 / (n₀ : ℝ) * t) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]

theorem scaleAvg_nonneg (n₀ s₀ : ℕ) {φ : ℕ → ℝ} (h : ∀ s, 0 ≤ φ s) : 0 ≤ scaleAvg n₀ s₀ φ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => h s))

/-! ### Changes of `F` and of `χ` -/

private lemma shift_sum (S : T3 L) (f : T3 L → ℝ) : ∑ x, f (x + S) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight S) f

private lemma sq2_sub_le (u w : Fin 2 → ℂ) : sq2 (u - w) ≤ 2 * sq2 u + 2 * sq2 w := by
  unfold sq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(u - w) i‖ ≤ ‖u i‖ + ‖w i‖ := norm_sub_le _ _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u i‖ - ‖w i‖)]

private lemma sq2_add_le (u w : Fin 2 → ℂ) : sq2 (u + w) ≤ 2 * sq2 u + 2 * sq2 w := by
  have h := sq2_sub_le u (-w)
  have e : sq2 (-w) = sq2 w := by simp [sq2]
  rwa [sub_neg_eq_add, e] at h

private lemma sq2_mul (c : ℂ) (u : Fin 2 → ℂ) : sq2 (fun i => u i * c) = sq2 u * ‖c‖ ^ 2 := by
  simp only [sq2, norm_mul, mul_pow, Finset.sum_mul]

private lemma sq2_of_unit {χ : Fin 2 → ℂ} (h : ip χ χ = 1) : sq2 χ = 1 := by
  have e : ip χ χ = ((sq2 χ : ℝ) : ℂ) := by
    simp only [ip, sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast
    ring
  rw [e] at h
  exact_mod_cast h

/-- A change of `F` by `R`. -/
theorem torQ_add_le (χ F R : T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 3) (s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    torQ χ (fun x => F x + R x) a s ≤ (1 + δ) * torQ χ F a s + (1 + 1 / δ) * (4 / (s : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  unfold torQ
  generalize (Pi.single a (s : ZMod L) : T3 L) = S
  have h1 : ∀ ψ : Fin 2 → ℂ, ip ψ ψ = 1 → ∀ x, formA ψ (F (x + S) + R (x + S) - (F x + R x)) ≤
      (1 + δ) * formA ψ (F (x + S) - F x) + (1 + 1 / δ) * (2 * sq2 (R (x + S)) + 2 * sq2 (R x)) := by
    intro ψ hψ x
    have e : F (x + S) + R (x + S) - (F x + R x) = (F (x + S) - F x) + (R (x + S) - R x) := by abel
    rw [e]
    refine (formA_add_le ψ _ _ hδ).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left ((formA_le hψ _).trans (sq2_sub_le _ _)) (by positivity)
  have h2 : ∑ x, (formA (χ x) (F (x + S) + R (x + S) - (F x + R x)) + formA (χ (x + S)) (F (x + S) + R (x + S) - (F x + R x))) ≤
      (1 + δ) * ∑ x, (formA (χ x) (F (x + S) - F x) + formA (χ (x + S)) (F (x + S) - F x)) +
        (1 + 1 / δ) * (8 * ∑ x, sq2 (R x)) := by
    have h3 := shift_sum S fun x => sq2 (R x)
    have h4 : (1 + 1 / δ) * (8 * ∑ x, sq2 (R x)) = ∑ x, (1 + 1 / δ) * (4 * sq2 (R (x + S)) + 4 * sq2 (R x)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]
      ring
    rw [h4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h5 := h1 _ (hχ x) x
    have h6 := h1 _ (hχ (x + S)) x
    linarith
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  ring

/-- A change of the directions. -/
theorem torQ_change (χ χ' F : T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (hχ' : ∀ x, ip (χ' x) (χ' x) = 1) {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ x, sq2 (χ x - χ' x) ≤ k ^ 2) (a : Fin 3) (s : ℕ) : torQ χ F a s ≤ (1 + 2 * k) * torQ χ' F a s := by
  unfold torQ
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_add]
  exact add_le_add (formA_change (hχ _) (hχ' _) hk (h _) _) (formA_change (hχ _) (hχ' _) hk (h _) _)

/-- The same for the mean over the scales. -/
theorem avg_add_le (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ F R : T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1)
    (a : Fin 3) {δ : ℝ} (hδ : 0 < δ) :
    scaleAvg n₀ s₀ (torQ χ (fun x => F x + R x) a) ≤
      (1 + δ) * scaleAvg n₀ s₀ (torQ χ F a) + (1 + 1 / δ) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  rw [← scaleAvg_affine n₀ s₀ hn hs]
  refine scaleAvg_mono n₀ s₀ fun s h _ => (torQ_add_le χ F R hχ a s hδ).trans (add_le_add le_rfl ?_)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs
  have h1 : (s₀ : ℝ) ≤ s := by exact_mod_cast h
  have h2 : 4 / (s : ℝ) ^ 2 ≤ 4 / (s₀ : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hs0.le h1 2)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (Finset.sum_nonneg fun x _ => sq2_nonneg _)

/-- The comparison of Step 2: `F = χ β` with the directions `χ` of the cells, and `χ̃ h` on the lines in the direction `a`. -/
theorem avg_compare (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ χt : T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1)
    (hχt : ∀ x, ip (χt x) (χt x) = 1) {κ δ : ℝ} (hκ : 0 ≤ κ) (hκδ : κ ≤ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ x, sq2 (χ x - χt x) ≤ 4 * κ ^ 2) (a : Fin 3) (β g h' : T3 L → ℂ) :
    scaleAvg n₀ s₀ (torQ χ (fun x i => χ x i * β x) a) ≤
      (1 + 12 * δ) * scaleAvg n₀ s₀ (torQ χt (fun x i => χt x i * h' x) a) +
        500 / δ * (1 / (s₀ : ℝ) ^ 2) * (∑ x, ‖g x - h' x‖ ^ 2 + ∑ x, ‖g x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2) := by
  obtain ⟨R, hR⟩ : ∃ R : T3 L → Fin 2 → ℂ, ∀ x, R x = (fun i => χt x i * (β x - h' x)) + fun i => (χ x - χt x) i * β x :=
    ⟨_, fun _ => rfl⟩
  have hF : (fun x i => χ x i * β x) = fun x => (fun i => χt x i * h' x) + R x := by
    funext x i
    rw [hR]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have h1 : scaleAvg n₀ s₀ (torQ χ (fun x i => χ x i * β x) a) ≤
      (1 + 4 * κ) * scaleAvg n₀ s₀ (torQ χt (fun x i => χ x i * β x) a) := by
    have h2 := scaleAvg_affine n₀ s₀ hn hs (torQ χt (fun x i => χ x i * β x) a) (1 + 4 * κ) 0
    rw [add_zero] at h2
    rw [← h2]
    refine scaleAvg_mono n₀ s₀ fun s _ _ => ?_
    have h3 := torQ_change χ χt (fun x i => χ x i * β x) hχ hχt (by linarith : 0 ≤ 2 * κ)
      (fun x => (h x).trans (le_of_eq (by ring))) a s
    linarith
  have h2 := avg_add_le n₀ s₀ hn hs χt (fun x i => χt x i * h' x) R hχt a hδ
  rw [← hF] at h2
  have h3 : ∑ x, sq2 (R x) ≤ 8 * (∑ x, ‖g x - h' x‖ ^ 2 + ∑ x, ‖g x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hR]
    refine (sq2_add_le _ _).trans ?_
    rw [sq2_mul, sq2_mul, sq2_of_unit (hχt x), one_mul]
    have h4 := mul_le_mul_of_nonneg_right (h x) (sq_nonneg ‖β x‖)
    have h5 : ‖β x - h' x‖ ≤ ‖g x - h' x‖ + ‖g x - β x‖ := by
      calc ‖β x - h' x‖ = ‖(g x - h' x) - (g x - β x)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith [sq_nonneg (‖g x - h' x‖ - ‖g x - β x‖), sq_nonneg ‖g x - h' x‖, sq_nonneg ‖g x - β x‖]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ x, ‖g x - h' x‖ ^ 2 + ∑ x, ‖g x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  rw [← hT] at h3 ⊢
  have hU : 0 ≤ scaleAvg n₀ s₀ (torQ χt (fun x i => χt x i * h' x) a) := scaleAvg_nonneg n₀ s₀ fun s => torQ_nonneg _ _ _ _
  have h7 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + 4 * κ)
  have h8 : (1 + 4 * κ) * (1 + δ) ≤ 1 + 12 * δ := by nlinarith
  have h9 := mul_le_mul_of_nonneg_right h8 hU
  have hs2 : 0 ≤ 1 / (s₀ : ℝ) ^ 2 := by positivity
  have h10 : (1 + 4 * κ) * (1 + 1 / δ) ≤ 10 / δ := by
    have h11 : 1 + 1 / δ ≤ 2 / δ := by
      rw [show 2 / δ = 1 / δ + 1 / δ by ring]
      have : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
      linarith
    have h12 := mul_le_mul (by linarith : 1 + 4 * κ ≤ 5) h11 (by positivity) (by norm_num)
    exact h12.trans (le_of_eq (by ring))
  have h13 : (1 + 4 * κ) * ((1 + 1 / δ) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x)) ≤ 500 / δ * (1 / (s₀ : ℝ) ^ 2) * T := by
    have h14 : (1 + 4 * κ) * (1 + 1 / δ) * (4 * (1 / (s₀ : ℝ) ^ 2)) * ∑ x, sq2 (R x) ≤ 10 / δ * (4 * (1 / (s₀ : ℝ) ^ 2)) * (8 * T) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h10 (by positivity)) h3 (Finset.sum_nonneg fun x _ => sq2_nonneg _) (by positivity)
    have h15 : 0 ≤ 1 / δ * (1 / (s₀ : ℝ) ^ 2) * T := by positivity
    calc _ = (1 + 4 * κ) * (1 + 1 / δ) * (4 * (1 / (s₀ : ℝ) ^ 2)) * ∑ x, sq2 (R x) := by ring
      _ ≤ _ := h14
      _ = 320 * (1 / δ * (1 / (s₀ : ℝ) ^ 2) * T) := by ring
      _ ≤ 500 * (1 / δ * (1 / (s₀ : ℝ) ^ 2) * T) := by linarith
      _ = _ := by ring
  linarith

end HubbardTexture
