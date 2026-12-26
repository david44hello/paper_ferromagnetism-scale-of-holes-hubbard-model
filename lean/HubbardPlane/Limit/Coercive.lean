-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Weight

/-! # The weight is large outside of a ball (Lemma B.1 (a), lower bound) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardTexture (TorMom)

theorem sin_shift (a b : ℝ) : 1 / 2 * Real.sin (b / 2) ^ 2 ≤ Real.sin (a / 2) ^ 2 + Real.sin ((a + b) / 2) ^ 2 := by
  have h : Real.sin (b / 2) = Real.sin ((a + b) / 2) * Real.cos (a / 2) - Real.cos ((a + b) / 2) * Real.sin (a / 2) := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [h]
  have h1 : (Real.sin ((a + b) / 2) * Real.cos (a / 2)) ^ 2 ≤ Real.sin ((a + b) / 2) ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
  have h2 : (Real.cos ((a + b) / 2) * Real.sin (a / 2)) ^ 2 ≤ Real.sin (a / 2) ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (Real.cos_sq_le_one _)
  nlinarith [sq_nonneg (Real.sin ((a + b) / 2) * Real.cos (a / 2) + Real.cos ((a + b) / 2) * Real.sin (a / 2))]

theorem two_sub_cos (y : ℝ) : 2 - 2 * Real.cos y = 4 * Real.sin (y / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub (y / 2)
  rw [show 2 * (y / 2) = y by ring] at h
  rw [h]; ring

/-- Two values at distance `l` cannot both be small, if `sin (l u / 2)` is not small. -/
theorem sum_cos_ge (N l : ℕ) (u : ℝ) (hl : 2 * l ≤ N) :
    (N : ℝ) / 2 * Real.sin (l * u / 2) ^ 2 ≤ ∑ s ∈ Finset.Ico N (2 * N), (2 - 2 * Real.cos (s * u)) := by
  set f : ℕ → ℝ := fun s => Real.sin (s * u / 2) ^ 2 with hf
  have h0 : ∀ s, 0 ≤ f s := fun s => sq_nonneg _
  have h1 : ∑ s ∈ Finset.Ico N (2 * N), (2 - 2 * Real.cos (s * u)) = 4 * ∑ s ∈ Finset.Ico N (2 * N), f s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => two_sub_cos _
  have h2 : ∑ s ∈ Finset.Ico N (2 * N - l), f s ≤ ∑ s ∈ Finset.Ico N (2 * N), f s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (Nat.sub_le _ _)) fun s _ _ => h0 s
  have h3 : ∑ s ∈ Finset.Ico N (2 * N - l), f (s + l) ≤ ∑ s ∈ Finset.Ico N (2 * N), f s := by
    rw [Finset.sum_Ico_add']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.le_add_right _ _) (by omega)) fun s _ _ => h0 s
  have h4 : ∑ s ∈ Finset.Ico N (2 * N - l), (1 / 2 * Real.sin (l * u / 2) ^ 2) ≤
      ∑ s ∈ Finset.Ico N (2 * N - l), (f s + f (s + l)) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have := sin_shift (s * u) (l * u)
    rw [← add_mul] at this
    simpa [hf] using this
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Finset.sum_add_distrib] at h4
  have h5 : (N : ℝ) / 2 ≤ ((2 * N - l - N : ℕ) : ℝ) := by
    have : N ≤ 2 * (2 * N - l - N) := by omega
    have : (N : ℝ) ≤ 2 * ((2 * N - l - N : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 1 / 2 * Real.sin (l * u / 2) ^ 2)
  rw [h1]
  linarith

/-- The choice of the distance `l`. -/
theorem exists_shift (N : ℕ) (u : ℝ) (hN : 2 ≤ N) (hu : 0 ≤ u) (hu' : u ≤ Real.pi) :
    ∃ l : ℕ, 2 * l ≤ N ∧ 1 / (9 * Real.pi ^ 2) * min ((N * u) ^ 2) 1 ≤ Real.sin (l * u / 2) ^ 2 := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hl0 : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
    have : N ≤ 3 * (N / 2) := by omega
    have : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  by_cases h : ((N / 2 : ℕ) : ℝ) * u ≤ Real.pi
  · refine ⟨N / 2, Nat.mul_div_le N 2, ?_⟩
    have h1 := Real.mul_le_sin (x := ((N / 2 : ℕ) : ℝ) * u / 2) (by positivity) (by linarith)
    have h2 : N * u / (3 * Real.pi) ≤ Real.sin (((N / 2 : ℕ) : ℝ) * u / 2) := by
      refine le_trans ?_ h1
      have h3 := mul_le_mul_of_nonneg_right hl0 hu
      rw [div_le_iff₀ (by positivity)]
      have h4 : 2 / Real.pi * (((N / 2 : ℕ) : ℝ) * u / 2) * (3 * Real.pi) = 3 * (((N / 2 : ℕ) : ℝ) * u) := by field_simp
      rw [h4]; linarith
    have h5 := pow_le_pow_left₀ (by positivity) h2 2
    refine le_trans ?_ h5
    have h6 : (N * u / (3 * Real.pi)) ^ 2 = 1 / (9 * Real.pi ^ 2) * (N * u) ^ 2 := by field_simp; ring
    rw [h6]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  · push Not at h
    have hu0 : 0 < u := by
      rcases hu.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at h; linarith
      · exact h0
    refine ⟨⌈Real.pi / 2 / u⌉₊, ?_, ?_⟩
    · have : ⌈Real.pi / 2 / u⌉₊ ≤ N / 2 := by
        rw [Nat.ceil_le, div_le_iff₀ hu0]; linarith
      omega
    · have h1 : Real.pi / 2 ≤ (⌈Real.pi / 2 / u⌉₊ : ℝ) * u := by
        rw [← div_le_iff₀ hu0]; exact Nat.le_ceil _
      have h2 : (⌈Real.pi / 2 / u⌉₊ : ℝ) * u ≤ Real.pi + Real.pi / 2 := by
        have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.pi / 2 / u)).le
        have h3 := mul_le_mul_of_nonneg_right this hu
        rw [add_mul, div_mul_cancel₀ _ hu0.ne'] at h3
        linarith
      have h3 := Real.cos_nonpos_of_pi_div_two_le_of_le h1 h2
      have h4 := two_sub_cos ((⌈Real.pi / 2 / u⌉₊ : ℝ) * u)
      have h5 : 1 / (9 * Real.pi ^ 2) * min ((N * u) ^ 2) 1 ≤ 1 / (9 * Real.pi ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have h6 : 1 / (9 * Real.pi ^ 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith

/-- The mean of `2 - 2 cos(s u)` over `N ≤ s < 2 N` is at least of the order `min((N u)², 1)`. -/
theorem mean_cos_lower : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (u : ℝ), 2 ≤ N → |u| ≤ Real.pi →
    c * min ((N * u) ^ 2) 1 ≤ 1 / (N : ℝ) * ∑ s ∈ Finset.Ico N (2 * N), (2 - 2 * Real.cos (s * u)) := by
  refine ⟨1 / (18 * Real.pi ^ 2), by positivity, fun N u hN hu => ?_⟩
  obtain ⟨l, hl, h1⟩ := exists_shift N |u| hN (abs_nonneg u) hu
  have h2 := sum_cos_ge N l |u| hl
  have h3 : ∀ s : ℕ, Real.cos (s * |u|) = Real.cos (s * u) := by
    intro s
    rcases abs_choice u with h | h
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  simp only [h3] at h2
  rw [mul_pow, sq_abs, ← mul_pow] at h1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [one_div_mul_eq_div (N : ℝ), le_div_iff₀ hN0]
  refine le_trans ?_ h2
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (N : ℝ) / 2)
  refine le_trans (le_of_eq ?_) h4
  field_simp
  ring

/-- The terms of the weight in the coordinates `x`. -/
theorem norm_mFourier_step {μ : ℝ} (hμ : 0 < μ) (t : TorMom 2) (s : ℕ) (a : Fin 2) :
    ‖(UnitAddTorus.mFourier (stepZ s a) t : ℂ) - 1‖ ^ 2 = 2 - 2 * Real.cos (s * (Real.sqrt μ * tx μ t a)) := by
  have h1 : (UnitAddTorus.mFourier (stepZ s a) t : ℂ) = fourier (s : ℤ) (t a) := by
    change ∏ i, fourier (stepZ s a i) (t i) = _
    rw [Finset.prod_eq_single a]
    · simp [stepZ]
    · intro b _ hb
      simp [stepZ, hb]
    · simp
  have h2 : (fourier (s : ℤ) (t a) : ℂ) = Complex.exp ((s * (Real.sqrt μ * tx μ t a) : ℝ) * Complex.I) := by
    rw [← coe_tx hμ t a, fourier_coe_apply]
    congr 1
    have := Real.pi_pos.ne'
    push_cast
    field_simp
  rw [h1, h2, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re,
    Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq (s * (Real.sqrt μ * tx μ t a))]

/-- One coordinate and the last block of scales already give a lower bound. -/
theorem latW_block (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (t : TorMom 2) (a : Fin 2) :
    1 / (n₀ : ℝ) * (1 / ((2 ^ (n₀ - 1) * s₀ : ℕ) : ℝ) *
      ∑ s ∈ Finset.Ico (2 ^ (n₀ - 1) * s₀) (2 * (2 ^ (n₀ - 1) * s₀)),
        ‖(UnitAddTorus.mFourier (stepZ s a) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) ≤ latW n₀ s₀ t := by
  have hnn : ∀ b : Fin 2, ∀ i ∈ Finset.range n₀, 0 ≤ 1 / ((2 : ℝ) ^ i * s₀) *
      ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), ‖(UnitAddTorus.mFourier (stepZ s b) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 :=
    fun b i _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => by positivity)
  have h1 : scaleAvg n₀ s₀ (fun s => ‖(UnitAddTorus.mFourier (stepZ s a) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) ≤ latW n₀ s₀ t := by
    unfold latW
    exact Finset.single_le_sum (f := fun b => scaleAvg n₀ s₀
      (fun s => ‖(UnitAddTorus.mFourier (stepZ s b) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2))
      (fun b _ => mul_nonneg (by positivity) (Finset.sum_nonneg (hnn b))) (Finset.mem_univ a)
  refine le_trans ?_ h1
  unfold scaleAvg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 := Finset.single_le_sum (hnn a) (Finset.mem_range.2 (by omega : n₀ - 1 < n₀))
  refine le_trans (le_of_eq ?_) h2
  have h3 : 2 ^ (n₀ - 1 + 1) * s₀ = 2 * (2 ^ (n₀ - 1) * s₀) := by rw [pow_succ]; ring
  rw [h3]
  push_cast
  rfl

/-- For every `M` there is `R` with `w(p) ≥ M` for `|p| ≥ R`, for all small `η` and `μ`. -/
theorem wS_coercive (n₀ : ℕ) (hn : 1 ≤ n₀) (M : ℝ) : ∃ R : ℝ, 1 ≤ R ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
      η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
      ∀ t : TorMom 2, R ≤ ‖tx μ t‖ → M ≤ wS n₀ s₀ μ t := by
  obtain ⟨c, hc, Hc⟩ := mean_cos_lower
  have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn
  set M' := max M 1 with hM'
  have hM1 : 1 ≤ M' := le_max_right _ _
  have hM0 : 0 < M' := by linarith
  refine ⟨1 + 12 * M' * n₀ / c, by linarith [show 0 < 12 * M' * n₀ / c by positivity], min 1 (c / (n₀ * M')), by positivity,
    fun η hη hηη => ⟨(η / 8) ^ 2, by positivity, fun μ s₀ hμ hμμ hs l1 l2 t ht => ?_⟩⟩
  set N := 2 ^ (n₀ - 1) * s₀ with hN
  have h2N : (2 : ℝ) ^ n₀ * s₀ = 2 * N := by
    have : 2 ^ n₀ * s₀ = 2 * N := by
      rw [hN, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    exact_mod_cast this
  rw [h2N] at l1 l2
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hsq2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hsqle : Real.sqrt μ ≤ η / 8 := by rw [Real.sqrt_le_left (by positivity)]; exact hμμ
  have hN2' : (2 : ℝ) ≤ N := by
    by_contra hcon
    push Not at hcon
    have h1 : Real.sqrt μ * (2 * N) ≤ η / 8 * (2 * N) := mul_le_mul_of_nonneg_right hsqle (by positivity)
    nlinarith
  have hN2 : 2 ≤ N := by exact_mod_cast hN2'
  have hN0 : (0 : ℝ) < N := by linarith
  -- the largest coordinate
  obtain ⟨a, ha⟩ : ∃ a, ‖tx μ t‖ ^ 2 ≤ 3 * tx μ t a ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h1 := EuclideanSpace.real_norm_sq_eq (tx μ t)
    rw [Fin.sum_univ_two] at h1
    linarith [hcon 0, hcon 1, sq_nonneg (tx μ t 0), sq_nonneg (tx μ t 1)]
  set x := tx μ t a with hx
  have hu : |Real.sqrt μ * x| ≤ Real.pi := by
    have h1 := tx_mem_boxS hμ t a
    have h2 : |x| ≤ Real.pi / Real.sqrt μ := abs_le.2 ⟨h1.1.le, h1.2⟩
    rw [abs_mul, abs_of_pos hsq]
    rw [le_div_iff₀ hsq] at h2
    linarith
  have key := Hc N (Real.sqrt μ * x) hN2 hu
  -- the block
  have hblock := latW_block n₀ s₀ hn hs t a
  rw [← hN] at hblock
  have hsum : 1 / (4 * (N : ℝ) ^ 2) * ∑ s ∈ Finset.Ico N (2 * N), (2 - 2 * Real.cos (s * (Real.sqrt μ * x))) ≤
      ∑ s ∈ Finset.Ico N (2 * N), ‖(UnitAddTorus.mFourier (stepZ s a) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs' => ?_
    rw [Finset.mem_Ico] at hs'
    have hs1 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hs2 : (s : ℝ) ≤ 2 * N := by exact_mod_cast hs'.2.le
    rw [norm_mFourier_step hμ t s a, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_left ?_ (by positivity) ?_
    · rw [two_sub_cos]; positivity
    · nlinarith
  have hW : 1 / (n₀ : ℝ) * (1 / (4 * (N : ℝ) ^ 2) * (c * min ((N * (Real.sqrt μ * x)) ^ 2) 1)) ≤ latW n₀ s₀ t := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hblock
    have h1 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 1 / (4 * (N : ℝ) ^ 2))
    have h2 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (N : ℝ))
    refine (h1.trans (le_of_eq ?_)).trans h2
    ring
  refine (le_max_left M 1).trans ?_
  rw [← hM', wS, le_div_iff₀ hμ]
  refine le_trans ?_ hW
  have hden : 4 * (N : ℝ) ^ 2 * μ ≤ η ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) l2 2
    rw [mul_pow, hsq2] at h1
    linarith
  have hgoal : M' * n₀ * (4 * (N : ℝ) ^ 2 * μ) ≤ c * min ((N * (Real.sqrt μ * x)) ^ 2) 1 := by
    rcases min_choice ((N * (Real.sqrt μ * x)) ^ 2) 1 with h | h
    · rw [h]
      have h1 : 12 * M' * n₀ / c ≤ ‖tx μ t‖ ^ 2 := by
        have h2 : 0 < 12 * M' * n₀ / c := by positivity
        nlinarith
      rw [div_le_iff₀ hc] at h1
      have h3 : (N * (Real.sqrt μ * x)) ^ 2 = (N : ℝ) ^ 2 * μ * x ^ 2 := by rw [mul_pow, mul_pow, hsq2]; ring
      rw [h3]
      have h4 : 4 * (M' * n₀) ≤ c * x ^ 2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (N : ℝ) ^ 2 * μ)
      linarith
    · rw [h, mul_one]
      have h1 : η ^ 2 ≤ c / (n₀ * M') := by
        have h2 := hηη.trans (min_le_left _ _)
        have h3 := hηη.trans (min_le_right _ _)
        nlinarith
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ M' * n₀)
      linarith
  have e : 1 / (n₀ : ℝ) * (1 / (4 * (N : ℝ) ^ 2) * (c * min ((N * (Real.sqrt μ * x)) ^ 2) 1)) =
      c * min ((N * (Real.sqrt μ * x)) ^ 2) 1 / (n₀ * (4 * (N : ℝ) ^ 2)) := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

end HubbardPlane
