-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.Coord
public import HubbardTexture.Limit.Defs

/-! # The momentum map of the bounded form, in units of `μ^{1/2}` (Lemma B.1) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory

/-- The weight `w / μ`. -/
def wS (n₀ s₀ : ℕ) (μ : ℝ) (t : TorMom 3) : ℝ := latW n₀ s₀ t / μ

/-- The pairs of a block and a distance `s` in this block. -/
def scaleSet (n₀ s₀ : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range n₀).sigma fun i => Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀)

/-- The weight of a distance in the block `i`. -/
def scaleC (n₀ s₀ : ℕ) (i : ℕ) : ℝ := 1 / (n₀ : ℝ) * (1 / ((2 : ℝ) ^ i * s₀))

theorem scaleC_nonneg (n₀ s₀ i : ℕ) : 0 ≤ scaleC n₀ s₀ i := by unfold scaleC; positivity

theorem scaleAvg_eq (n₀ s₀ : ℕ) (φ : ℕ → ℝ) : scaleAvg n₀ s₀ φ = ∑ z ∈ scaleSet n₀ s₀, scaleC n₀ s₀ z.1 * φ z.2 := by
  rw [scaleSet, Finset.sum_sigma, scaleAvg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [scaleC]; ring

theorem scaleAvg_const {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (c : ℝ) : scaleAvg n₀ s₀ (fun _ => c) = c := by
  have hn0 : (n₀ : ℝ) ≠ 0 := by positivity
  have hs0 : (s₀ : ℝ) ≠ 0 := by positivity
  have h : ∀ i ∈ Finset.range n₀, 1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), c = c := by
    intro i _
    have h1 : 2 ^ (i + 1) * s₀ - 2 ^ i * s₀ = 2 ^ i * s₀ := by
      have h2 : 2 ^ (i + 1) * s₀ = 2 * (2 ^ i * s₀) := by ring
      omega
    rw [Finset.sum_const, Nat.card_Ico, h1, nsmul_eq_mul]
    push_cast
    field_simp
  rw [scaleAvg, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem mem_scaleSet {n₀ s₀ : ℕ} (hs : 1 ≤ s₀) {z : Σ _ : ℕ, ℕ} (hz : z ∈ scaleSet n₀ s₀) :
    1 ≤ z.2 ∧ z.2 ≤ 2 ^ n₀ * s₀ := by
  rw [scaleSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hz
  obtain ⟨h1, h2, h3⟩ := hz
  have h4 : 1 * 1 ≤ 2 ^ z.1 * s₀ := Nat.mul_le_mul Nat.one_le_two_pow hs
  have h5 : 2 ^ (z.1 + 1) * s₀ ≤ 2 ^ n₀ * s₀ := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) le_rfl
  omega

/-- The index set of the coordinates: a direction, a distance, and the real or the imaginary part. -/
abbrev ScaleIdx (n₀ s₀ : ℕ) : Type := Fin 3 × {z // z ∈ scaleSet n₀ s₀} × Fin 2

/-- The vector with the complex coordinates `G a z`, in `L²` with the weights of the scales. -/
def scaleVec (n₀ s₀ : ℕ) (G : Fin 3 → (Σ _ : ℕ, ℕ) → ℂ) : EuclideanSpace ℝ (ScaleIdx n₀ s₀) :=
  WithLp.toLp 2 fun x => Real.sqrt (scaleC n₀ s₀ x.2.1.1.1) * ![(G x.1 x.2.1.1).re, (G x.1 x.2.1.1).im] x.2.2

theorem norm_scaleVec (n₀ s₀ : ℕ) (G : Fin 3 → (Σ _ : ℕ, ℕ) → ℂ) :
    ‖scaleVec n₀ s₀ G‖ ^ 2 = ∑ a, ∑ z ∈ scaleSet n₀ s₀, scaleC n₀ s₀ z.1 * ‖G a z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort (scaleSet n₀ s₀)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp only [scaleVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, Real.sq_sqrt (scaleC_nonneg _ _ _)]
  ring

theorem scaleVec_sub (n₀ s₀ : ℕ) (G G' : Fin 3 → (Σ _ : ℕ, ℕ) → ℂ) :
    scaleVec n₀ s₀ G - scaleVec n₀ s₀ G' = scaleVec n₀ s₀ fun a z => G a z - G' a z := by
  ext x
  obtain ⟨a, z, b⟩ := x
  fin_cases b <;> simp [scaleVec] <;> ring

/-- `j(v) = (i v_a)_{σ,a}`. -/
def scaleJ (n₀ s₀ : ℕ) : Mom 3 →ₗ[ℝ] EuclideanSpace ℝ (ScaleIdx n₀ s₀) where
  toFun v := scaleVec n₀ s₀ fun a _ => Complex.I * (v a : ℂ)
  map_add' v v' := by
    ext x
    obtain ⟨a, z, b⟩ := x
    fin_cases b
    · simp [scaleVec]
    · simp [scaleVec]; ring
  map_smul' c v := by
    ext x
    obtain ⟨a, z, b⟩ := x
    fin_cases b
    · simp [scaleVec]
    · simp [scaleVec]; ring

theorem norm_scaleJ {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (v : Mom 3) : ‖scaleJ n₀ s₀ v‖ = ‖v‖ := by
  have h : ‖scaleJ n₀ s₀ v‖ ^ 2 = ‖v‖ ^ 2 := by
    change ‖scaleVec n₀ s₀ fun a _ => Complex.I * (v a : ℂ)‖ ^ 2 = _
    rw [norm_scaleVec, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ‖Complex.I * (v a : ℂ)‖ ^ 2 = v a ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [h1]
    rw [← scaleAvg_eq n₀ s₀ fun _ => v a ^ 2, scaleAvg_const hn hs]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- `q(p)` for one direction and one scale. -/
def scaleG (μ : ℝ) (t : TorMom 3) (a : Fin 3) (z : Σ _ : ℕ, ℕ) : ℂ :=
  ((UnitAddTorus.mFourier (stepZ z.2 a) t : ℂ) - 1) / ((z.2 * Real.sqrt μ : ℝ) : ℂ)

/-- The exponential functions in the coordinates `x`. -/
theorem mFourier_step {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) (s : ℕ) (a : Fin 3) :
    (UnitAddTorus.mFourier (stepZ s a) t : ℂ) = Complex.exp (Complex.I * ((s * Real.sqrt μ * tx μ t a : ℝ) : ℂ)) := by
  have h1 : (UnitAddTorus.mFourier (stepZ s a) t : ℂ) = fourier (s : ℤ) (t a) := by
    change ∏ i, fourier (stepZ s a i) (t i) = _
    rw [Finset.prod_eq_single a]
    · simp [stepZ]
    · intro b _ hb
      simp [stepZ, hb]
    · simp
  rw [h1, ← coe_tx hμ t a, fourier_coe_apply]
  congr 1
  have := Real.pi_pos.ne'
  push_cast
  field_simp

theorem exp_sub_le (y : ℝ) : ‖Complex.exp (Complex.I * (y : ℂ)) - 1 - Complex.I * (y : ℂ)‖ ≤ 2 * y ^ 2 := by
  have hn : ‖Complex.I * (y : ℂ)‖ = |y| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total |y| 1 with h | h
  · have := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (y : ℂ)) (by rw [hn]; exact h)
    rw [hn, sq_abs] at this
    nlinarith [sq_nonneg y]
  · refine (norm_sub_le _ _).trans ?_
    have h1 : ‖Complex.exp (Complex.I * (y : ℂ)) - 1‖ ≤ |y| := Real.norm_exp_I_mul_ofReal_sub_one_le
    rw [hn]
    have h2 : |y| ≤ y ^ 2 := by rw [← sq_abs]; nlinarith
    linarith

theorem mFourier_sub_norm (n : Z3) (t t' : TorMom 3) :
    ‖(UnitAddTorus.mFourier n t : ℂ) - UnitAddTorus.mFourier n t'‖ = ‖(UnitAddTorus.mFourier n (t - t') : ℂ) - 1‖ := by
  have h1 : (UnitAddTorus.mFourier n t : ℂ) = UnitAddTorus.mFourier n (t - t') * UnitAddTorus.mFourier n t' := by
    change ∏ i, fourier (n i) (t i) = (∏ i, fourier (n i) ((t - t') i)) * ∏ i, fourier (n i) (t' i)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : t i = (t - t') i + t' i := by simp
    rw [h2]
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  have h3 : ‖(UnitAddTorus.mFourier n t' : ℂ)‖ = 1 := by
    change ‖∏ i, fourier (n i) (t' i)‖ = 1
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [fourier_apply]; exact Circle.norm_coe _
  have h4 : (UnitAddTorus.mFourier n t : ℂ) - UnitAddTorus.mFourier n t' =
      (UnitAddTorus.mFourier n (t - t') - 1) * UnitAddTorus.mFourier n t' := by rw [h1]; ring
  rw [h4, norm_mul, h3, mul_one]

theorem wS_eq (n₀ s₀ : ℕ) {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) :
    wS n₀ s₀ μ t = ∑ a, ∑ z ∈ scaleSet n₀ s₀, scaleC n₀ s₀ z.1 * ‖scaleG μ t a z‖ ^ 2 := by
  rw [wS, latW, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [scaleAvg_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [scaleG, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hμ.le, mul_div_assoc,
    div_div]

/-- The map `q(p) = ((e^{iσ p_a} - 1) / σ)_{σ,a}` with `σ = √μ s`, in real coordinates, and the isometry `j(v) = (i v_a)_{σ,a}`.
Lemma B.1 (b): `‖q(p) - j(p)‖ ≤ 2 η |p|²` for `η = √μ 2^{n₀} s₀`. -/
theorem momentum_map {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (ι : Type) (_ : Fintype ι) (q : TorMom 3 → EuclideanSpace ℝ ι) (j : Mom 3 →ₗᵢ[ℝ] EuclideanSpace ℝ ι),
      Continuous q ∧ (∀ t, ‖q t‖ ^ 2 = wS n₀ s₀ μ t) ∧ (∀ t t', ‖q t - q t'‖ ^ 2 = wS n₀ s₀ μ (t - t')) ∧
      ∀ t, ‖q t - j (tx μ t)‖ ≤ 2 * (Real.sqrt μ * (2 ^ n₀ * s₀)) * ‖tx μ t‖ ^ 2 := by
  refine ⟨ScaleIdx n₀ s₀, inferInstance, fun t => scaleVec n₀ s₀ (scaleG μ t), ⟨scaleJ n₀ s₀, norm_scaleJ hn hs⟩, ?_, ?_, ?_, ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x => ?_)
    obtain ⟨a, z, b⟩ := x
    have h : Continuous fun t : TorMom 3 => scaleG μ t a z.1 := by
      unfold scaleG
      exact ((UnitAddTorus.mFourier (stepZ z.1.2 a)).continuous.sub continuous_const).div_const _
    refine continuous_const.mul ?_
    fin_cases b
    · exact Complex.continuous_re.comp h
    · exact Complex.continuous_im.comp h
  · intro t
    rw [norm_scaleVec, wS_eq n₀ s₀ hμ]
  · intro t t'
    rw [scaleVec_sub, norm_scaleVec, wS_eq n₀ s₀ hμ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
    have h : ‖scaleG μ t a z - scaleG μ t' a z‖ = ‖scaleG μ (t - t') a z‖ := by
      rw [scaleG, scaleG, scaleG, ← sub_div, sub_sub_sub_cancel_right, norm_div, norm_div, mFourier_sub_norm]
    rw [h]
  · intro t
    set η := Real.sqrt μ * (2 ^ n₀ * s₀) with hη
    have hη0 : 0 ≤ η := by positivity
    refine le_of_sq_le_sq ?_ (by positivity)
    change ‖scaleVec n₀ s₀ (scaleG μ t) - scaleVec n₀ s₀ fun a _ => Complex.I * ((tx μ t) a : ℂ)‖ ^ 2 ≤ _
    rw [scaleVec_sub, norm_scaleVec]
    have h1 : ∀ a : Fin 3, ∑ z ∈ scaleSet n₀ s₀, scaleC n₀ s₀ z.1 * ‖scaleG μ t a z - Complex.I * ((tx μ t) a : ℂ)‖ ^ 2 ≤
        (2 * η * tx μ t a ^ 2) ^ 2 := by
      intro a
      refine le_trans ?_ (scaleAvg_const hn hs ((2 * η * tx μ t a ^ 2) ^ 2)).le
      rw [scaleAvg_eq]
      refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (scaleC_nonneg _ _ _)
      obtain ⟨hz1, hz2⟩ := mem_scaleSet hs hz
      set σ : ℝ := z.2 * Real.sqrt μ with hσ
      have hσ0 : 0 < σ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)
      have hσ1 : σ ≤ η := by
        rw [hσ, hη, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz2) (Real.sqrt_nonneg _)
      have h2 : scaleG μ t a z - Complex.I * ((tx μ t) a : ℂ) =
          (Complex.exp (Complex.I * ((σ * tx μ t a : ℝ) : ℂ)) - 1 - Complex.I * ((σ * tx μ t a : ℝ) : ℂ)) / (σ : ℂ) := by
        rw [scaleG, mFourier_step hμ t z.2 a, ← hσ]
        have : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
        push_cast
        field_simp
      rw [h2, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ0.le, div_le_iff₀ hσ0]
      refine (exp_sub_le _).trans ?_
      have h3 : σ * (σ * tx μ t a ^ 2) ≤ η * (σ * tx μ t a ^ 2) := mul_le_mul_of_nonneg_right hσ1 (by positivity)
      calc 2 * (σ * tx μ t a) ^ 2 = 2 * (σ * (σ * tx μ t a ^ 2)) := by ring
        _ ≤ 2 * (η * (σ * tx μ t a ^ 2)) := by linarith
        _ = _ := by ring
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have e : ∀ x y z : ℝ, (2 * η * x ^ 2) ^ 2 + (2 * η * y ^ 2) ^ 2 + (2 * η * z ^ 2) ^ 2 ≤ (2 * η * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := by
      intro x y z
      have : (2 * η * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 = (2 * η * x ^ 2) ^ 2 + (2 * η * y ^ 2) ^ 2 + (2 * η * z ^ 2) ^ 2 +
          8 * η ^ 2 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) := by ring
      rw [this]
      have : 0 ≤ 8 * η ^ 2 * (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) := by positivity
      linarith
    exact e _ _ _

/-- Lemma B.1 (a), upper bound: `w(p) ≤ |p|²`. -/
theorem wS_le {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {μ : ℝ} (hμ : 0 < μ) (t : TorMom 3) :
    wS n₀ s₀ μ t ≤ ‖tx μ t‖ ^ 2 := by
  rw [wS_eq n₀ s₀ hμ, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun a _ => ?_
  refine le_trans ?_ (scaleAvg_const hn hs (tx μ t a ^ 2)).le
  rw [scaleAvg_eq]
  refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (scaleC_nonneg _ _ _)
  obtain ⟨hz1, -⟩ := mem_scaleSet hs hz
  have hσ0 : 0 < z.2 * Real.sqrt μ := mul_pos (by exact_mod_cast hz1) (Real.sqrt_pos.2 hμ)
  rw [← sq_abs (tx μ t a)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [scaleG, mFourier_step hμ t z.2 a, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ0.le, div_le_iff₀ hσ0]
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := z.2 * Real.sqrt μ * tx μ t a)
  refine h1.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hσ0]; ring

end HubbardTexture
