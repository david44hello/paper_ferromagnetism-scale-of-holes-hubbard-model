-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Body.TorQ
public import HubbardTexture.Line.Scales
public import HubbardTexture.Line.Potential

/-! # All lines in one direction of the torus (Appendix A, Step 2) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin (ip)

private lemma up_add {L : ℕ} (y : T3 L) (a : Fin 3) (n c : ZMod L) :
    Function.update y a n + Pi.single a c = Function.update y a (n + c) := by
  funext j
  by_cases hj : j = a <;> simp [hj]

private lemma up_sub {L : ℕ} (y : T3 L) (a : Fin 3) (n c : ZMod L) :
    Function.update y a n - Pi.single a c = Function.update y a (n - c) := by
  funext j
  by_cases hj : j = a <;> simp [hj]

private lemma smul_ee {L : ℕ} (a : Fin 3) (c : ZMod L) : c • (ee a : T3 L) = Pi.single a c := by
  funext j
  by_cases hj : j = a <;> simp [hj]

/-- The sum over all lines and over the points of a line. -/
private lemma sum_lines {L : ℕ} [NeZero L] (a : Fin 3) (f : T3 L → ℝ) :
    ∑ y : T3 L, ∑ n : ZMod L, f (Function.update y a n) = (L : ℝ) * ∑ x, f x := by
  have hi : Function.Involutive (fun q : T3 L × ZMod L => ((Function.update q.1 a q.2 : T3 L), q.1 a)) := by
    rintro ⟨y, n⟩
    simp
  have h1 : ∑ q : T3 L × ZMod L, f (Function.update q.1 a q.2) = ∑ q : T3 L × ZMod L, f q.1 :=
    Fintype.sum_equiv hi.toPerm _ _ (fun q => rfl)
  simp only [Fintype.sum_prod_type] at h1
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

open Classical in
private lemma weights {ι : Type*} [Fintype ι] [DecidableEq ι] (W D : ι → Prop) (w : ℝ) (X : ι → ℝ) :
    ∑ n ∈ (Finset.univ.filter W ∪ Finset.univ.filter D)ᶜ, X n + w * ∑ n ∈ Finset.univ.filter W, X n =
      ∑ n, (if W n then w else if D n then 0 else 1) * X n := by
  have e : (Finset.univ.filter W ∪ Finset.univ.filter D)ᶜ = Finset.univ.filter (fun n => ¬W n ∧ ¬D n) := by
    ext n
    simp
  rw [e, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hW : W n <;> by_cases hD : D n <;> simp [hW, hD]

private lemma ip_norm_le {u w : Fin 2 → ℂ} (hu : ip u u = 1) (hw : ip w w = 1) : ‖ip u w‖ ≤ 1 := by
  have e1 : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul'] at hu
    exact_mod_cast hu
  have e2 : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul'] at hw
    exact_mod_cast hw
  have e3 : ‖ip u w‖ ^ 2 + ‖u 0 * w 1 - u 1 * w 0‖ ^ 2 = (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [e1, e2] at e3
  have h1 : 0 ≤ ‖u 0 * w 1 - u 1 * w 0‖ ^ 2 := sq_nonneg _
  have h2 := norm_nonneg (ip u w)
  nlinarith

private lemma ip_norm_symm (u w : Fin 2 → ℂ) : ‖ip u w‖ = ‖ip w u‖ := by
  have e : ip u w = (starRingEnd ℂ) (ip w u) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, map_add, map_mul, Complex.conj_conj]
    ring
  rw [e, RCLike.norm_conj]

open HubbardDoping.Line (dif ends Separated) in
open Classical in
/-- Lemmas A.5 and A.6 on one cycle. -/
private lemma cycle_step : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (L : ℕ) [NeZero L] (s₀ l : ℕ) (π g : ZMod L → ℂ) (W D : ZMod L → Prop) (χ : ZMod L → Fin 2 → ℂ)
      (ϑ V : ZMod L → ℝ) (κ w β Λ₀ : ℝ), 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L → (∀ n, ‖π n‖ = 1) → 2 ≤ l → 4 * l ≤ L → 0 ≤ κ →
      2 * κ ≤ δ → 0 < w → w ≤ 1 → 0 < β → 0 < Λ₀ → Λ₀ ≤ 1 → (∀ n, ¬(W n ∧ D n)) →
      (∀ m n (i : ℕ), W m → W n → i < l → n = m + (i : ZMod L) → n = m) →
      C / δ ^ 2 ≤ w * l → Λ₀ * (l : ℝ) ^ 2 ≤ 1 → C / δ ^ 2 * Real.sqrt Λ₀ ≤ β → (∀ n, ip (χ n) (χ n) = 1) →
      (∀ n, ¬D n → 0 ≤ ϑ n ∧ ϑ n ≤ 2 * κ / l ∧ ip (χ (n + 1)) (χ n) = (Real.cos (ϑ n) : ℂ) * π n) →
      (∀ n, 0 ≤ V n ∧ V n ≤ 4 * κ ^ 2 / (l : ℝ) ^ 2) → (∀ n, ¬D n → alpha0 * ϑ n ^ 2 ≤ V (n + 1)) →
      ∃ h : ZMod L → ℂ, scaleAvg n₀ s₀ (lineQ χ (lineF χ h)) + Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 ≤
        (1 + C * δ) * (∑ n, (if W n then w else if D n then 0 else 1) * ‖g (n + 1) - π n * g n‖ ^ 2 +
          β * (∑ n, if D n ∨ D (n - 1) then ‖g n‖ ^ 2 else 0) + ∑ n, V n * ‖g n‖ ^ 2) := by
  obtain ⟨C₀, hC₀, H2⟩ := lemma_A_6
  obtain ⟨C₁, hC₁, H1⟩ := lemma_A_5
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = C₀ + (C₁ + 1) + C₀ * (C₁ + 1) := ⟨_, rfl⟩
  have hCC : C₀ ≤ C := by
    have : 0 ≤ C₀ * (C₁ + 1) := by positivity
    linarith
  refine ⟨C, by linarith, ?_⟩
  intro δ hδ hδ8
  obtain ⟨Cδ, hCδ, H1⟩ := H1 δ hδ hδ8
  obtain ⟨n₀, hn₀, hnδ⟩ : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ Cδ / n₀ ≤ δ := by
    refine ⟨⌈Cδ / δ⌉₊, Nat.one_le_ceil_iff.2 (by positivity), ?_⟩
    have h1 : 0 < (⌈Cδ / δ⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.2 (by positivity : 0 < Cδ / δ)
    rw [div_le_iff₀ h1]
    have h2 := Nat.le_ceil (Cδ / δ)
    rw [div_le_iff₀ hδ] at h2
    linarith
  refine ⟨n₀, hn₀, ?_⟩
  intro L _ s₀ l π g W D χ ϑ V κ w β Λ₀ hs₀ hL hπ hl hlL hκ hκδ hw hw1 hβ hΛ hΛ1 hWD hsep h1 h2 h3 hχ hϑ hV hαV
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hdd : C₀ / δ ^ 2 ≤ C / δ ^ 2 := div_le_div_of_nonneg_right hCC hδ2.le
  have hl0 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hD : ∀ n, n ∉ Finset.univ.filter D → ¬D n := fun n hn h => hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨h, hh0, hh⟩ := H2 L π g (Finset.univ.filter W) (Finset.univ.filter D) χ ϑ V l δ κ w β Λ₀ hπ hl hlL hδ hδ8 hκ
    (by linarith) hw hw1 hβ hΛ hΛ1 (by
      rw [Finset.disjoint_left]
      intro n hn hn'
      exact hWD n ⟨(Finset.mem_filter.1 hn).2, (Finset.mem_filter.1 hn').2⟩)
    (fun m hm n hn i hi hnm => hsep m n i (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hn).2 hi hnm) (hdd.trans h1) h2
    ((mul_le_mul_of_nonneg_right hdd (Real.sqrt_nonneg _)).trans h3) hχ (fun n hn => hϑ n (hD n hn)) hV
    (fun n hn => hαV n (hD n hn))
  refine ⟨h, ?_⟩
  have hends : ∀ n, D n ∨ D (n - 1) → h n = 0 := fun n hn => hh0 n (by
    simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hn)
  have hscale := H1 L n₀ s₀ χ (fun n => Real.arccos ‖ip (χ n) (χ (n + 1))‖) h hn₀ hs₀ hL hχ
    (fun n => ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (norm_nonneg _),
      (Real.cos_arccos (by linarith [norm_nonneg (ip (χ n) (χ (n + 1)))]) (ip_norm_le (hχ _) (hχ _))).symm⟩)
    (fun n => by
      by_cases hn : D n
      · exact Or.inr ⟨hends n (Or.inl hn), hends (n + 1) (Or.inr (by rwa [add_sub_cancel_right]))⟩
      · left
        obtain ⟨h4, h5, h6⟩ := hϑ n hn
        have h7 : ϑ n ≤ δ := by
          refine h5.trans ((div_le_self (by linarith) (by linarith)).trans hκδ)
        have h8 : 0 ≤ Real.cos (ϑ n) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos])
          (by linarith [Real.pi_gt_three])
        have h9 : ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n) := by
          rw [ip_norm_symm, h6, norm_mul, hπ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h8]
        show Real.arccos ‖ip (χ n) (χ (n + 1))‖ ≤ δ
        rw [h9, Real.arccos_cos h4 (by linarith [Real.pi_gt_three])]
        exact h7)
  have hX : 0 ≤ lineX χ h := Finset.sum_nonneg fun n _ => formA_nonneg _ _
  have e1 : ∑ n ∈ (Finset.univ.filter W ∪ Finset.univ.filter D)ᶜ, ‖dif π g n‖ ^ 2 + w * ∑ n ∈ Finset.univ.filter W, ‖dif π g n‖ ^ 2 =
      ∑ n, (if W n then w else if D n then 0 else 1) * ‖g (n + 1) - π n * g n‖ ^ 2 := weights W D w fun n => ‖dif π g n‖ ^ 2
  have e2 : ∑ n ∈ ends (Finset.univ.filter D), ‖g n‖ ^ 2 = ∑ n, if D n ∨ D (n - 1) then ‖g n‖ ^ 2 else 0 := by
    rw [ends, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [e1, e2] at hh
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ n, (if W n then w else if D n then 0 else 1) * ‖g (n + 1) - π n * g n‖ ^ 2 +
    β * (∑ n, if D n ∨ D (n - 1) then ‖g n‖ ^ 2 else 0) + ∑ n, V n * ‖g n‖ ^ 2 := ⟨_, rfl⟩
  rw [← hB] at hh ⊢
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  rw [← hJ] at hh ⊢
  have hB0 : 0 ≤ B := by
    have h4 : 0 ≤ (1 + C₀ * δ) * B := le_trans (add_nonneg hX hJ0) hh
    exact nonneg_of_mul_nonneg_right h4 (by positivity)
  have h5 : (1 + C₁ * δ + Cδ / n₀) * lineX χ h ≤ (1 + (C₁ + 1) * δ) * lineX χ h :=
    mul_le_mul_of_nonneg_right (by linarith) hX
  have h6 : J ≤ (1 + (C₁ + 1) * δ) * J := le_mul_of_one_le_left hJ0 (by nlinarith [mul_pos hC₁ hδ])
  have h7 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 + (C₁ + 1) * δ)
  have h8 : (1 + (C₁ + 1) * δ) * (1 + C₀ * δ) ≤ 1 + C * δ := by
    have h9 : δ * δ ≤ δ := by nlinarith
    have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ C₀ * (C₁ + 1))
    rw [hC]
    linarith
  have h9 := mul_le_mul_of_nonneg_right h8 hB0
  linarith

open Classical in
/-- Lemmas A.5 and A.6 on all lines in the direction `a`. -/
theorem dir_step : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (L : ℕ) [NeZero L] (a : Fin 3) (s₀ l : ℕ) (π g : T3 L → ℂ) (W D : T3 L → Prop) (χt : T3 L → Fin 2 → ℂ)
      (ϑ V : T3 L → ℝ) (κ w β Λ₀ : ℝ), 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L → (∀ x, ‖π x‖ = 1) → 2 ≤ l → 4 * l ≤ L → 0 ≤ κ →
      2 * κ ≤ δ → 0 < w → w ≤ 1 → 0 < β → 0 < Λ₀ → Λ₀ ≤ 1 → (∀ x, ¬(W x ∧ D x)) →
      (∀ x (i : ℕ), i < l → W x → W (x + (i : ZMod L) • ee a) → (i : ZMod L) • (ee a : T3 L) = 0) →
      C / δ ^ 2 ≤ w * l → Λ₀ * (l : ℝ) ^ 2 ≤ 1 → C / δ ^ 2 * Real.sqrt Λ₀ ≤ β → (∀ x, ip (χt x) (χt x) = 1) →
      (∀ x, ¬D x → 0 ≤ ϑ x ∧ ϑ x ≤ 2 * κ / l ∧ ip (χt (x + ee a)) (χt x) = (Real.cos (ϑ x) : ℂ) * π x) →
      (∀ x, 0 ≤ V x ∧ V x ≤ 4 * κ ^ 2 / (l : ℝ) ^ 2) → (∀ x, ¬D x → alpha0 * ϑ x ^ 2 ≤ V (x + ee a)) →
      ∃ h : T3 L → ℂ, scaleAvg n₀ s₀ (torQ χt (fun x i => χt x i * h x) a) + Λ₀ * ∑ x, ‖g x - h x‖ ^ 2 ≤
        (1 + C * δ) * (∑ x, (if W x then w else if D x then 0 else 1) * ‖g (x + ee a) - π x * g x‖ ^ 2 +
          β * (∑ x, if D x ∨ D (x - ee a) then ‖g x‖ ^ 2 else 0) + ∑ x, V x * ‖g x‖ ^ 2) := by
  obtain ⟨C, hC, H⟩ := cycle_step
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδ8
  obtain ⟨n₀, hn₀, H⟩ := H δ hδ hδ8
  refine ⟨n₀, hn₀, ?_⟩
  intro L _ a s₀ l π g W D χt ϑ V κ w β Λ₀ hs₀ hL hπ hl hlL hκ hκδ hw hw1 hβ hΛ hΛ1 hWD hsep h1 h2 h3 hχ hϑ hV hαV
  have key : ∀ y : T3 L, ∃ h : ZMod L → ℂ, _ := fun y => H L s₀ l (fun n => π (Function.update y a n))
    (fun n => g (Function.update y a n)) (fun n => W (Function.update y a n)) (fun n => D (Function.update y a n))
    (fun n => χt (Function.update y a n)) (fun n => ϑ (Function.update y a n)) (fun n => V (Function.update y a n)) κ w β Λ₀
    hs₀ hL (fun n => hπ _) hl hlL hκ hκδ hw hw1 hβ hΛ hΛ1 (fun n => hWD _)
    (fun m n i hm hn hi hnm => by
      have h4 := hsep (Function.update y a m) i hi hm (by
        rw [smul_ee, up_add, ← hnm]
        exact hn)
      rw [smul_ee] at h4
      have h0 := congrFun h4 a
      rw [Pi.single_eq_same, Pi.zero_apply] at h0
      rw [hnm, h0, add_zero])
    h1 h2 h3 (fun n => hχ _)
    (fun n hn => by
      have h4 := hϑ _ hn
      rwa [ee, up_add] at h4)
    (fun n => hV _)
    (fun n hn => by
      have h4 := hαV _ hn
      rwa [ee, up_add] at h4)
  choose Hf hHf using key
  obtain ⟨h, hh⟩ : ∃ h : T3 L → ℂ, ∀ y n, h (Function.update y a n) = Hf (Function.update y a 0) n :=
    ⟨fun x => Hf (Function.update x a 0) (x a), fun y n => by simp⟩
  refine ⟨h, ?_⟩
  obtain ⟨F1, hF1⟩ : ∃ F1 : T3 L → ℝ, ∀ x, F1 x = ‖g x - h x‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : T3 L → ℝ, ∀ x, F2 x = (if W x then w else if D x then 0 else 1) * ‖g (x + ee a) - π x * g x‖ ^ 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F3 : T3 L → ℝ, ∀ x, F3 x = if D x ∨ D (x - ee a) then ‖g x‖ ^ 2 else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F4 : T3 L → ℝ, ∀ x, F4 x = V x * ‖g x‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → T3 L → ℝ, ∀ s x, Φ s x = formA (χt x) ((fun i => χt (x + Pi.single a (s : ZMod L)) i *
      h (x + Pi.single a (s : ZMod L))) - fun i => χt x i * h x) + formA (χt (x + Pi.single a (s : ZMod L)))
      ((fun i => χt (x + Pi.single a (s : ZMod L)) i * h (x + Pi.single a (s : ZMod L))) - fun i => χt x i * h x) :=
    ⟨_, fun _ _ => rfl⟩
  have hy : ∀ y : T3 L, scaleAvg n₀ s₀ (fun s => 1 / (2 * (s : ℝ) ^ 2) * ∑ n : ZMod L, Φ s (Function.update y a n)) +
      Λ₀ * ∑ n : ZMod L, F1 (Function.update y a n) ≤ (1 + C * δ) * (∑ n : ZMod L, F2 (Function.update y a n) +
        β * ∑ n : ZMod L, F3 (Function.update y a n) + ∑ n : ZMod L, F4 (Function.update y a n)) := by
    intro y
    have h4 := hHf (Function.update y a 0)
    simp only [Function.update_idem] at h4
    simp only [hF1, hF2, hF3, hF4, hΦ, ee, up_add, up_sub, hh]
    exact h4
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (T3 L))) fun y _ => hy y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← scaleAvg_sum, sum_lines, sum_lines, sum_lines, sum_lines] at hsum
  have hQ : (fun s : ℕ => ∑ y : T3 L, 1 / (2 * (s : ℝ) ^ 2) * ∑ n : ZMod L, Φ s (Function.update y a n)) =
      fun s => (L : ℝ) * torQ χt (fun x i => χt x i * h x) a s + 0 := by
    funext s
    rw [← Finset.mul_sum, sum_lines, add_zero]
    unfold torQ
    rw [mul_left_comm]
    refine congrArg (fun t => (L : ℝ) * (1 / (2 * (s : ℝ) ^ 2) * t)) (Finset.sum_congr rfl fun x _ => ?_)
    rw [hΦ]
  rw [hQ, scaleAvg_affine n₀ s₀ hn₀ hs₀, add_zero] at hsum
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hfin : scaleAvg n₀ s₀ (torQ χt (fun x i => χt x i * h x) a) + Λ₀ * ∑ x, F1 x ≤
      (1 + C * δ) * (∑ x, F2 x + β * ∑ x, F3 x + ∑ x, F4 x) := by
    refine le_of_mul_le_mul_left ?_ hL0
    linarith
  simpa only [hF1, hF2, hF3, hF4] using hfin

end HubbardTexture
