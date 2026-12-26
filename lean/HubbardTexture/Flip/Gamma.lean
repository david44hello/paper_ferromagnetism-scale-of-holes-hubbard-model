-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.Defs

/-! # The number `γ` (Lemma 4.2) -/

@[expose] public section

noncomputable section

set_option maxRecDepth 4096

namespace HubbardTexture

open MeasureTheory

/-- `∑_a (2 - 2 cos p_a)` at `p = 2π t`. -/
def latSymbol (t : TorMom 3) : ℝ :=
  ∑ a, ‖(UnitAddTorus.mFourier (stepZ 1 a) t : ℂ) - 1‖ ^ 2

/-- `λ(p) = ⅓ ∑_a cos p_a`. -/
def latLam (t : TorMom 3) : ℝ :=
  (∑ a, (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re) / 3

/-- `γ = g(0) - g(2 e₁) = ⅓ ∫ sin² p₁ / (1 - λ)`, with the Green function `g` of the Laplacian of `ℤ³`. -/
def gam : ℝ :=
  ∫ t : TorMom 3,
    2 * (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 / latSymbol t

private lemma continuous_latSymbol : Continuous latSymbol := by
  unfold latSymbol
  fun_prop

private lemma continuous_latLam : Continuous latLam := by
  unfold latLam
  fun_prop

private lemma mFourier_pointwise_norm_one (n : Z3) (t : TorMom 3) :
    ‖(UnitAddTorus.mFourier n t : ℂ)‖ = 1 := by
  have hprod :
      (UnitAddTorus.mFourier n t : ℂ) *
        (UnitAddTorus.mFourier (-n) t : ℂ) = 1 := by
    rw [← UnitAddTorus.mFourier_add, add_neg_cancel,
      UnitAddTorus.mFourier_zero]
    rfl
  rw [UnitAddTorus.mFourier_neg] at hprod
  have h := congrArg (fun z : ℂ => ‖z‖) hprod
  simp only [norm_mul, Complex.norm_conj, norm_one] at h
  nlinarith [norm_nonneg (UnitAddTorus.mFourier n t : ℂ)]

private lemma latSymbol_nonneg (t : TorMom 3) : 0 ≤ latSymbol t := by
  unfold latSymbol
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

private lemma latSymbol_term_le (t : TorMom 3) (a : Fin 3) :
    ‖(UnitAddTorus.mFourier (stepZ 1 a) t : ℂ) - 1‖ ^ 2 ≤ latSymbol t := by
  unfold latSymbol
  exact Finset.single_le_sum
    (fun b _ => sq_nonneg ‖(UnitAddTorus.mFourier (stepZ 1 b) t : ℂ) - 1‖)
    (Finset.mem_univ a)

private lemma im_sq_le_norm_sub_one_sq (z : ℂ) :
    z.im ^ 2 ≤ ‖z - 1‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith [sq_nonneg (z.re - 1)]

private lemma norm_sub_one_sq_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) hz
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    norm_num at h
    nlinarith
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith

private lemma latSymbol_eq_of_norm_one (t : TorMom 3)
    (h : ∀ a : Fin 3, ‖(UnitAddTorus.mFourier (stepZ 1 a) t : ℂ)‖ = 1) :
    latSymbol t = 6 * (1 - latLam t) := by
  calc
    latSymbol t =
        ∑ a : Fin 3,
          (2 - 2 * (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re) := by
      unfold latSymbol
      exact Finset.sum_congr rfl fun a _ =>
        norm_sub_one_sq_of_norm_one (h a)
    _ = 6 - 2 * ∑ a : Fin 3,
        (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum] <;> norm_num
    _ = 6 * (1 - latLam t) := by
      unfold latLam
      ring

private lemma latSymbol_eq (t : TorMom 3) :
    latSymbol t = 6 * (1 - latLam t) := by
  exact latSymbol_eq_of_norm_one t
    (fun a => mFourier_pointwise_norm_one (stepZ 1 a) t)

private lemma latLam_mem_Icc (t : TorMom 3) :
    latLam t ∈ Set.Icc (-1 : ℝ) 1 := by
  have hcoord : ∀ a : Fin 3,
      -1 ≤ (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re ∧
        (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re ≤ 1 := by
    intro a
    have hr := Complex.abs_re_le_norm
      (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ)
    rw [mFourier_pointwise_norm_one] at hr
    exact abs_le.mp hr
  have hlo :
      (∑ _a : Fin 3, (-1 : ℝ)) ≤
        ∑ a : Fin 3, (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re :=
    Finset.sum_le_sum fun a _ => (hcoord a).1
  have hhi :
      (∑ a : Fin 3, (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re) ≤
        ∑ _a : Fin 3, (1 : ℝ) :=
    Finset.sum_le_sum fun a _ => (hcoord a).2
  norm_num at hlo hhi
  change -1 ≤ latLam t ∧ latLam t ≤ 1
  unfold latLam
  constructor <;> linarith

private lemma integrable_latLam_pow (n : ℕ) :
    Integrable fun t : TorMom 3 => latLam t ^ n := by
  have hc : Integrable (fun _ : TorMom 3 => (1 : ℝ)) := integrable_const _
  refine hc.mono' (continuous_latLam.pow n).measurable.aestronglyMeasurable ?_
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (latLam_mem_Icc t))

private def gammaIntegrand (t : TorMom 3) : ℝ :=
  2 * (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 / latSymbol t

private lemma measurable_gammaIntegrand : Measurable gammaIntegrand := by
  have hc : Continuous (fun t : TorMom 3 =>
      2 * (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2) := by
    fun_prop
  exact hc.measurable.div continuous_latSymbol.measurable

private lemma gammaIntegrand_nonneg (t : TorMom 3) :
    0 ≤ gammaIntegrand t := by
  unfold gammaIntegrand
  exact div_nonneg (by positivity) (latSymbol_nonneg t)

private lemma gammaIntegrand_le_two (t : TorMom 3) :
    gammaIntegrand t ≤ 2 := by
  have him := im_sq_le_norm_sub_one_sq
    (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ)
  have hterm := latSymbol_term_le t 0
  unfold gammaIntegrand
  by_cases hz : latSymbol t = 0
  · simp [hz]
  · have hp : 0 < latSymbol t :=
      lt_of_le_of_ne (latSymbol_nonneg t) (Ne.symm hz)
    apply (div_le_iff₀ hp).2
    nlinarith

private lemma integrable_gammaIntegrand : Integrable gammaIntegrand := by
  have hc : Integrable (fun _ : TorMom 3 => (2 : ℝ)) := integrable_const _
  refine hc.mono' measurable_gammaIntegrand.aestronglyMeasurable ?_
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_of_nonneg (gammaIntegrand_nonneg t)]
  exact gammaIntegrand_le_two t

private lemma unitAddCircle_volume_univ :
    (volume : Measure UnitAddCircle) Set.univ = 1 := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private lemma torMom_volume_real_univ :
    (volume : Measure (TorMom 3)).real Set.univ = 1 := by
  have hv : (volume : Measure (TorMom 3)) Set.univ = 1 := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle))
      Set.univ = 1
    rw [Measure.pi_univ]
    simp only [unitAddCircle_volume_univ, Finset.prod_const_one]
  change ((volume : Measure (TorMom 3)) Set.univ).toReal = 1
  rw [hv]
  norm_num

private lemma gam_nonneg : 0 ≤ gam := by
  change 0 ≤ ∫ t : TorMom 3, gammaIntegrand t
  exact integral_nonneg gammaIntegrand_nonneg

private lemma gam_le_two : gam ≤ 2 := by
  calc
    gam = ∫ t : TorMom 3, gammaIntegrand t := rfl
    _ ≤ ∫ _ : TorMom 3, (2 : ℝ) :=
      integral_mono integrable_gammaIntegrand (integrable_const 2)
        gammaIntegrand_le_two
    _ = 2 := by simp [torMom_volume_real_univ]

private lemma even_moment_nonneg (n : ℕ) :
    0 ≤ ∫ t : TorMom 3, latLam t ^ (2 * n) := by
  apply integral_nonneg
  intro t
  change 0 ≤ latLam t ^ (2 * n)
  rw [Nat.mul_comm 2 n, pow_mul]
  exact sq_nonneg _

private lemma circle_fourier_integral (m : ℤ) :
    ∫ x : UnitAddCircle, (fourier m x : ℂ) = if m = 0 then 1 else 0 := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) m) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  rw [hvol]
  refine Eq.trans h ?_
  by_cases hm : m = 0
  · subst m
    simp
  · rw [if_neg hm, Pi.single_eq_of_ne (Ne.symm hm)]

private lemma fourier_one_pow (x : UnitAddCircle) (k : ℕ) (s : ℤ) :
    (fourier s x : ℂ) ^ k = fourier (k * s) x := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, ← fourier_add]
      congr 2
      push_cast
      ring

/-- `x = 2 cos` of one angle. -/
private def circleX (x : UnitAddCircle) : ℝ := 2 * (fourier 1 x : ℂ).re

private lemma circleX_cont : Continuous circleX := by
  unfold circleX
  fun_prop

/-- The moments of `2 cos`. -/
private def circleMoment (k : ℕ) : ℝ := ∫ x : UnitAddCircle, circleX x ^ k

private lemma circleMoment_eq (k : ℕ) :
    (circleMoment k : ℂ) =
      ∑ i ∈ Finset.range (k + 1), if 2 * i = k then (k.choose i : ℂ) else 0 := by
  unfold circleMoment
  rw [← integral_complex_ofReal]
  have hpoint : ∀ x : UnitAddCircle, ((circleX x ^ k : ℝ) : ℂ) =
      ∑ i ∈ Finset.range (k + 1), (fourier (2 * (i : ℤ) - k) x : ℂ) * (k.choose i : ℂ) := by
    intro x
    have h1 : ((circleX x : ℝ) : ℂ) = fourier 1 x + fourier (-1) x := by
      rw [fourier_neg, Complex.add_conj]
      rfl
    rw [Complex.ofReal_pow, h1, add_pow]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := by
      have := Finset.mem_range.mp hi
      omega
    rw [fourier_one_pow, fourier_one_pow, ← fourier_add]
    congr 3
    rw [Nat.cast_sub hik]
    ring
  simp_rw [hpoint]
  have hint : ∀ i ∈ Finset.range (k + 1), Integrable (fun x : UnitAddCircle =>
      (fourier (2 * (i : ℤ) - k) x : ℂ) * (k.choose i : ℂ)) := by
    intro i _
    have hc : Continuous (fun x : UnitAddCircle =>
        (fourier (2 * (i : ℤ) - k) x : ℂ) * (k.choose i : ℂ)) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, circle_fourier_integral]
  by_cases h : 2 * i = k
  · have h2 : 2 * (i : ℤ) - k = 0 := by omega
    rw [if_pos h, if_pos h2, one_mul]
  · have h2 : ¬ (2 * (i : ℤ) - k = 0) := by omega
    rw [if_neg h, if_neg h2, zero_mul]

private lemma circleMoment_even (m : ℕ) : circleMoment (2 * m) = ((2 * m).choose m : ℝ) := by
  have h := circleMoment_eq (2 * m)
  have h2 : ∀ i ∈ Finset.range (2 * m + 1),
      (if 2 * i = 2 * m then (((2 * m).choose i : ℕ) : ℂ) else 0) =
        if i = m then (((2 * m).choose m : ℕ) : ℂ) else 0 := by
    intro i _
    by_cases hi : i = m
    · subst i
      simp
    · rw [if_neg hi, if_neg (by omega)]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' (Finset.range (2 * m + 1)) m,
    if_pos (Finset.mem_range.2 (by omega))] at h
  exact_mod_cast h

private lemma circleMoment_odd (m : ℕ) : circleMoment (2 * m + 1) = 0 := by
  have h := circleMoment_eq (2 * m + 1)
  rw [Finset.sum_eq_zero (fun i _ => if_neg (by omega))] at h
  exact_mod_cast h

private lemma torus_product_integral (i j k : ℕ) :
    ∫ t : TorMom 3, circleX (t 0) ^ i * (circleX (t 1) ^ j * circleX (t 2) ^ k) =
      circleMoment i * (circleMoment j * circleMoment k) := by
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (E := fun _ : Fin 3 => UnitAddCircle)
    (fun a x => circleX x ^ (![i, j, k] a))
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_assoc] at h
  exact h

private lemma torus_cont_integrable (f : TorMom 3 → ℝ) (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma sum_even_index (f : ℕ → ℝ) (hf : ∀ m, f (2 * m + 1) = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), f i = ∑ m ∈ Finset.range (n + 1), f (2 * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, hf n, Finset.sum_range_succ (fun m => f (2 * m)) (n + 1)]
      ring_nf

private lemma binom_split (m k : ℕ) :
    ((2 * (m + k)).choose (2 * m) : ℝ) * ((2 * m).choose m : ℝ) * ((2 * k).choose k : ℝ) =
      ((2 * (m + k)).choose (m + k) : ℝ) * ((m + k).choose m : ℝ) ^ 2 := by
  have h1 : ((2 * (m + k)).choose (2 * m) : ℝ) =
      ((2 * m + 2 * k).factorial : ℝ) / ((2 * m).factorial * (2 * k).factorial) := by
    rw [show 2 * (m + k) = 2 * m + 2 * k by ring]
    exact Nat.cast_add_choose ℝ
  have h2 : ((2 * m).choose m : ℝ) = ((2 * m).factorial : ℝ) / (m.factorial * m.factorial) := by
    rw [two_mul]
    exact Nat.cast_add_choose ℝ
  have h3 : ((2 * k).choose k : ℝ) = ((2 * k).factorial : ℝ) / (k.factorial * k.factorial) := by
    rw [two_mul]
    exact Nat.cast_add_choose ℝ
  have h4 : ((2 * (m + k)).choose (m + k) : ℝ) =
      ((2 * m + 2 * k).factorial : ℝ) / ((m + k).factorial * (m + k).factorial) := by
    rw [show 2 * m + 2 * k = (m + k) + (m + k) by ring, two_mul]
    exact Nat.cast_add_choose ℝ
  have h5 : ((m + k).choose m : ℝ) = ((m + k).factorial : ℝ) / (m.factorial * k.factorial) :=
    Nat.cast_add_choose ℝ
  rw [h1, h2, h3, h4, h5]
  have e1 : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have e2 : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have e3 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have e4 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have e5 : ((m + k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-- Two angles. -/
private lemma two_angle_sum (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M + 1),
      ((2 * M).choose j : ℝ) * (circleMoment j * circleMoment (2 * M - j)) =
        ((2 * M).choose M : ℝ) ^ 2 := by
  rw [sum_even_index (fun j => ((2 * M).choose j : ℝ) *
    (circleMoment j * circleMoment (2 * M - j))) (fun m => by
      simp only [circleMoment_odd, zero_mul, mul_zero]) M]
  have h : ∀ m ∈ Finset.range (M + 1), ((2 * M).choose (2 * m) : ℝ) *
      (circleMoment (2 * m) * circleMoment (2 * M - 2 * m)) =
        ((2 * M).choose M : ℝ) * ((M.choose m : ℕ) : ℝ) ^ 2 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    rw [show 2 * (m + k) - 2 * m = 2 * k by omega, circleMoment_even, circleMoment_even,
      ← binom_split m k]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, sq]
  congr 1
  exact_mod_cast Nat.sum_range_choose_sq M

private lemma latLam_circle (t : TorMom 3) :
    latLam t = (circleX (t 0) + (circleX (t 1) + circleX (t 2))) / 6 := by
  have h : ∀ a : Fin 3, (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ) = fourier 1 (t a) := by
    intro a
    simp only [stepZ, Nat.cast_one]
    exact UnitAddTorus.mFourier_single t a
  simp only [latLam, h, Fin.sum_univ_three, circleX]
  ring

private lemma three_angle_integral (n : ℕ) :
    ∫ t : TorMom 3, (circleX (t 0) + (circleX (t 1) + circleX (t 2))) ^ (2 * n) =
      ∑ i ∈ Finset.range (2 * n + 1), ((2 * n).choose i : ℝ) * (circleMoment i *
        ∑ j ∈ Finset.range (2 * n - i + 1), ((2 * n - i).choose j : ℝ) *
          (circleMoment j * circleMoment (2 * n - i - j))) := by
  have hX : ∀ a : Fin 3, Continuous (fun t : TorMom 3 => circleX (t a)) :=
    fun a => circleX_cont.comp (continuous_apply a)
  have hpoint : ∀ t : TorMom 3, (circleX (t 0) + (circleX (t 1) + circleX (t 2))) ^ (2 * n) =
      ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n - i + 1),
        (((2 * n).choose i : ℝ) * ((2 * n - i).choose j : ℝ)) *
          (circleX (t 0) ^ i * (circleX (t 1) ^ j * circleX (t 2) ^ (2 * n - i - j))) := by
    intro t
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ i j : ℕ, Integrable (fun t : TorMom 3 =>
      (((2 * n).choose i : ℝ) * ((2 * n - i).choose j : ℝ)) *
        (circleX (t 0) ^ i * (circleX (t 1) ^ j * circleX (t 2) ^ (2 * n - i - j)))) :=
    fun i j => torus_cont_integrable _ (continuous_const.mul
      (((hX 0).pow i).mul (((hX 1).pow j).mul ((hX 2).pow _))))
  simp_rw [hpoint]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hint i j), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, torus_product_integral]
  ring

private lemma lam_moment_formula (n : ℕ) (_hn : 1 ≤ n) :
    ∫ t, latLam t ^ (2 * n) =
      (36 : ℝ)⁻¹ ^ n * (2 * n).choose n *
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) ^ 2 * (2 * j).choose j) := by
  have h1 : ∫ t : TorMom 3, latLam t ^ (2 * n) = (36 : ℝ)⁻¹ ^ n *
      ∫ t : TorMom 3, (circleX (t 0) + (circleX (t 1) + circleX (t 2))) ^ (2 * n) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    change latLam t ^ (2 * n) = _
    rw [latLam_circle, div_pow, pow_mul (6 : ℝ) 2 n, inv_pow]
    norm_num
    ring
  rw [h1, three_angle_integral, mul_assoc]
  congr 1
  rw [sum_even_index (fun i => ((2 * n).choose i : ℝ) * (circleMoment i *
        ∑ j ∈ Finset.range (2 * n - i + 1), ((2 * n - i).choose j : ℝ) *
          (circleMoment j * circleMoment (2 * n - i - j)))) (fun m => by
      simp only [circleMoment_odd, zero_mul, mul_zero]) n]
  have h2 : ∀ m ∈ Finset.range (n + 1), ((2 * n).choose (2 * m) : ℝ) * (circleMoment (2 * m) *
        ∑ j ∈ Finset.range (2 * n - 2 * m + 1), ((2 * n - 2 * m).choose j : ℝ) *
          (circleMoment j * circleMoment (2 * n - 2 * m - j))) =
      ((2 * n).choose n : ℝ) * (((n.choose (n - m) : ℕ) : ℝ) ^ 2 *
        ((2 * (n - m)).choose (n - m) : ℝ)) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Nat.choose_symm hmn]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [show 2 * (m + k) - 2 * m = 2 * k by omega, show m + k - m = k by omega, two_angle_sum,
      circleMoment_even]
    have h3 := binom_split m k
    linear_combination ((2 * k).choose k : ℝ) * h3
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  congr 1
  have h4 := Finset.sum_range_reflect (fun j => ((n.choose j : ℕ) : ℝ) ^ 2 *
    ((2 * j).choose j : ℝ)) (n + 1)
  simpa only [Nat.add_sub_cancel] using h4

/-- `∑_j C(n,j)² C(2j,j)`. -/
private def latticeSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) ^ 2 * (2 * j).choose j)

private lemma latticeSum_extend (n N : ℕ) (h : n + 1 ≤ N) :
    latticeSum n = ∑ j ∈ Finset.range N, ((n.choose j : ℝ) ^ 2 * (2 * j).choose j) := by
  unfold latticeSum
  apply Finset.sum_subset (Finset.range_mono h)
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- The certificate of the recurrence: the summand is a difference in `j` of these numbers. -/
private def latticeCert (n j : ℕ) : ℝ :=
  j * ((n + 1).choose (j - 1) : ℝ) ^ 2 * (2 * j).choose j * (3 * j - 4 * n - 8)

private lemma latticeCert_step (n j : ℕ) :
    ((n : ℝ) + 2) ^ 2 * (((n + 2).choose j : ℝ) ^ 2 * (2 * j).choose j) +
        9 * ((n : ℝ) + 1) ^ 2 * ((n.choose j : ℝ) ^ 2 * (2 * j).choose j) -
      (10 * (n : ℝ) ^ 2 + 30 * n + 23) * (((n + 1).choose j : ℝ) ^ 2 * (2 * j).choose j) =
    latticeCert n (j + 1) - latticeCert n j := by
  cases j with
  | zero =>
      have h : (2 * (0 + 1)).choose (0 + 1) = 2 := by decide
      simp only [latticeCert, h, Nat.choose_zero_right, Nat.add_sub_cancel]
      push_cast
      ring
  | succ i =>
      have hP : (((n + 1).choose (i + 1) : ℕ) : ℝ) * ((i : ℝ) + 1) =
          ((n + 1).choose i : ℝ) * ((n : ℝ) + 1 - i) := by
        have h := Nat.choose_succ_right_eq (n + 1) i
        by_cases hi : i ≤ n + 1
        · have h2 := congrArg (fun m : ℕ => (m : ℝ)) h
          push_cast [Nat.cast_sub hi] at h2
          linarith
        · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < i + 1),
            Nat.choose_eq_zero_of_lt (by omega : n + 1 < i)]
          simp
      have hR : ((n.choose (i + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
          ((n + 1).choose (i + 1) : ℝ) * ((n : ℝ) - i) := by
        have h := Nat.choose_mul_succ_eq n (i + 1)
        by_cases hi : i ≤ n
        · have h3 : n + 1 - (i + 1) = n - i := by omega
          rw [h3] at h
          have h2 := congrArg (fun m : ℕ => (m : ℝ)) h
          push_cast [Nat.cast_sub hi] at h2
          linarith
        · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < i + 1),
            Nat.choose_eq_zero_of_lt (by omega : n < i + 1)]
          simp
      have hS : (((n + 2).choose (i + 1) : ℕ) : ℝ) =
          ((n + 1).choose i : ℝ) + ((n + 1).choose (i + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ (n + 1) i
      have hB : (((2 * (i + 1 + 1)).choose (i + 1 + 1) : ℕ) : ℝ) * ((i : ℝ) + 2) =
          2 * (2 * i + 3) * ((2 * (i + 1)).choose (i + 1) : ℝ) := by
        have h := Nat.succ_mul_centralBinom_succ (i + 1)
        unfold Nat.centralBinom at h
        have h2 := congrArg (fun m : ℕ => (m : ℝ)) h
        push_cast at h2
        push_cast
        linarith
      unfold latticeCert
      rw [hS]
      simp only [Nat.add_sub_cancel]
      generalize (((n + 1).choose i : ℕ) : ℝ) = P at *
      generalize (((n + 1).choose (i + 1) : ℕ) : ℝ) = Q at *
      generalize ((n.choose (i + 1) : ℕ) : ℝ) = R at *
      generalize (((2 * (i + 1 + 1)).choose (i + 1 + 1) : ℕ) : ℝ) = B2 at *
      generalize (((2 * (i + 1)).choose (i + 1) : ℕ) : ℝ) = B1 at *
      push_cast
      have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
      have hQ : Q = P * ((n : ℝ) + 1 - i) / ((i : ℝ) + 1) := by
        field_simp
        linarith
      have key : ((n : ℝ) + 2) ^ 2 * (P + Q) ^ 2 + 9 * (Q * ((n : ℝ) - i)) ^ 2 -
          (10 * (n : ℝ) ^ 2 + 30 * n + 23) * Q ^ 2 =
          2 * (2 * (i : ℝ) + 3) * Q ^ 2 * (3 * i - 4 * n - 2) -
            ((i : ℝ) + 1) * P ^ 2 * (3 * i - 4 * n - 5) := by
        rw [hQ]
        field_simp
        ring
      linear_combination B1 * key + 9 * B1 * (R * ((n : ℝ) + 1) + Q * ((n : ℝ) - i)) * hR -
        Q ^ 2 * (3 * (i : ℝ) - 4 * n - 2) * hB

private lemma latticeSum_recurrence (n : ℕ) :
    ((n : ℝ) + 2) ^ 2 * latticeSum (n + 2) + 9 * ((n : ℝ) + 1) ^ 2 * latticeSum n =
      (10 * (n : ℝ) ^ 2 + 30 * n + 23) * latticeSum (n + 1) := by
  have h : ((n : ℝ) + 2) ^ 2 * latticeSum (n + 2) + 9 * ((n : ℝ) + 1) ^ 2 * latticeSum n -
      (10 * (n : ℝ) ^ 2 + 30 * n + 23) * latticeSum (n + 1) = 0 := by
    rw [latticeSum_extend n (n + 3) (by omega), latticeSum_extend (n + 1) (n + 3) (by omega),
      latticeSum_extend (n + 2) (n + 3) (by omega), Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun j _ => latticeCert_step n j), Finset.sum_range_sub]
    unfold latticeCert
    rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 3 - 1)]
    simp
  linarith

private lemma latticeSum_pos (n : ℕ) : 0 < latticeSum n := by
  unfold latticeSum
  apply Finset.sum_pos
  · intro j hj
    have h1 : 0 < n.choose j := Nat.choose_pos (by
      have := Finset.mem_range.mp hj
      omega)
    have h2 : 0 < (2 * j).choose j := Nat.choose_pos (by omega)
    positivity
  · simp

private lemma latticeSum_ratio (n : ℕ) :
    (2 * (n : ℝ) + 3) * latticeSum (n + 1) ≤ 9 * (2 * (n : ℝ) + 1) * latticeSum n := by
  induction n with
  | zero =>
      norm_num [latticeSum, Finset.sum_range_succ, Nat.choose]
  | succ n ih =>
      have hrec := latticeSum_recurrence n
      have hp := latticeSum_pos (n + 1)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      have h1 : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 * (2 * n + 1) := by positivity
      refine le_of_mul_le_mul_left ?_ h1
      have h2 : ((n : ℝ) + 1) ^ 2 * ((2 * (n : ℝ) + 3) * latticeSum (n + 1)) ≤
          ((n : ℝ) + 1) ^ 2 * (9 * (2 * (n : ℝ) + 1) * latticeSum n) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      have h3 : 0 ≤ (8 * (n : ℝ) ^ 2 + 16 * n + 8) * latticeSum (n + 1) := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * n + 5 by positivity)
      have h5 : ((n : ℝ) + 2) ^ 2 * latticeSum (n + 1 + 1) =
          (10 * (n : ℝ) ^ 2 + 30 * n + 23) * latticeSum (n + 1) -
            9 * ((n : ℝ) + 1) ^ 2 * latticeSum n := by linarith
      have h6 : ((n : ℝ) + 2) ^ 2 * (2 * n + 1) *
          ((2 * ((n : ℝ) + 1) + 3) * latticeSum (n + 1 + 1)) =
          (2 * n + 1) * (2 * n + 5) * ((10 * (n : ℝ) ^ 2 + 30 * n + 23) * latticeSum (n + 1) -
            9 * ((n : ℝ) + 1) ^ 2 * latticeSum n) := by
        rw [← h5]
        ring
      rw [h6]
      nlinarith only [h3, h4]

private lemma latticeSum_le (n : ℕ) : (2 * (n : ℝ) + 1) * latticeSum n ≤ 9 ^ n := by
  induction n with
  | zero => norm_num [latticeSum]
  | succ n ih =>
      have h := latticeSum_ratio n
      push_cast
      rw [pow_succ]
      linarith

private lemma centralBinom_step (n : ℕ) :
    (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
      2 * (2 * n + 1) * ((2 * n).choose n : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ n
  unfold Nat.centralBinom at h
  have h2 := congrArg (fun m : ℕ => (m : ℝ)) h
  push_cast at h2
  push_cast
  linarith

private lemma centralBinom_sq_le (n : ℕ) :
    ((2 * n).choose n : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have h : (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
          2 * (2 * n + 1) * ((2 * n).choose n : ℝ) := centralBinom_step n
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ h1
      have h3 : ((n : ℝ) + 1) ^ 2 * ((((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2 *
          (2 * ((n + 1 : ℕ) : ℝ) + 1)) =
          4 * (2 * n + 1) * (2 * n + 3) * (((2 * n).choose n : ℝ) ^ 2 * (2 * n + 1)) := by
        push_cast
        have h4 : ((n : ℝ) + 1) ^ 2 * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2 =
            (2 * (2 * n + 1) * ((2 * n).choose n : ℝ)) ^ 2 := by
          rw [← h]
          ring
        calc
          _ = (((n : ℝ) + 1) ^ 2 * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) ^ 2) *
              (2 * (n + 1) + 1) := by ring
          _ = _ := by
            rw [h4]
            ring
      rw [h3, pow_succ (16 : ℝ) n]
      have h5 : 4 * (2 * (n : ℝ) + 1) * (2 * n + 3) * (((2 * n).choose n : ℝ) ^ 2 * (2 * n + 1)) ≤
          4 * (2 * (n : ℝ) + 1) * (2 * n + 3) * 16 ^ n :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have h6 : (0 : ℝ) < 16 ^ n := by positivity
      nlinarith

/-- The return probability is at most `n^{-3/2}`. -/
private lemma latticeReturn_decay (n : ℕ) (hn : 1 ≤ n) :
    (36 : ℝ)⁻¹ ^ n * (2 * n).choose n * latticeSum n ≤ (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hrpow : (n : ℝ) ^ (-(3 / 2) : ℝ) = 1 / Real.sqrt n * (1 / n) := by
    rw [Real.rpow_neg hnpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp
  have h1 : ((2 * n).choose n : ℝ) / 4 ^ n ≤ 1 / Real.sqrt n := by
    have h2 := centralBinom_sq_le n
    have h3 : (((2 * n).choose n : ℝ) / 4 ^ n) ^ 2 ≤ (1 / Real.sqrt n) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hnpos.le, ← pow_mul, mul_comm n 2, pow_mul, one_pow,
        div_le_div_iff₀ (by positivity) hnpos]
      norm_num
      have h4 : 0 ≤ ((2 * n).choose n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h3
  have h2 : latticeSum n / 9 ^ n ≤ 1 / n := by
    rw [div_le_div_iff₀ (by positivity) hnpos]
    have h3 := latticeSum_le n
    have h4 := latticeSum_pos n
    nlinarith
  have h3 : (36 : ℝ)⁻¹ ^ n * (2 * n).choose n * latticeSum n =
      ((2 * n).choose n : ℝ) / 4 ^ n * (latticeSum n / 9 ^ n) := by
    rw [show (36 : ℝ) = 4 * 9 by norm_num, inv_pow, mul_pow]
    field_simp
  rw [h3, hrpow]
  exact mul_le_mul h1 h2 (div_nonneg (latticeSum_pos n).le (by positivity)) (by positivity)

private lemma lam_moment_decay (n : ℕ) (hn : 1 ≤ n) :
    ∫ t, latLam t ^ (2 * n) ≤ (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  rw [lam_moment_formula n hn]
  exact latticeReturn_decay n hn

/-- The even moments of `λ`: the return probabilities of the random walk. -/
theorem lam_moment (n : ℕ) (hn : 1 ≤ n) :
    ∫ t, latLam t ^ (2 * n) =
      (36 : ℝ)⁻¹ ^ n * (2 * n).choose n *
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) ^ 2 * (2 * j).choose j) ∧
    ∫ t, latLam t ^ (2 * n) ≤ (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  exact ⟨lam_moment_formula n hn, lam_moment_decay n hn⟩

private lemma summable_even_moments_of_decay
    (h : ∀ n : ℕ, 1 ≤ n →
      ∫ t, latLam t ^ (2 * n) ≤ (n : ℝ) ^ (-(3 / 2) : ℝ)) :
    Summable fun n : ℕ => ∫ t : TorMom 3, latLam t ^ (2 * n) := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hp' :
      Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hp
  have hm :
      Summable (fun n : ℕ =>
        ∫ t : TorMom 3, latLam t ^ (2 * (n + 1))) := by
    exact Summable.of_nonneg_of_le
      (fun n => even_moment_nonneg (n + 1))
      (fun n => h (n + 1) (by omega))
      hp'
  exact (summable_nat_add_iff 1).mp hm

private lemma reciprocal_le_one_add_twice_tsum_even
    (x : ℝ) (hx : x ≤ 1) :
    1 / (1 - x) ≤ 1 + 2 * (∑' n : ℕ, x ^ (2 * n)) := by
  have hnonneg (n : ℕ) : 0 ≤ x ^ (2 * n) := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact sq_nonneg _
  have hsum_nonneg : 0 ≤ ∑' n : ℕ, x ^ (2 * n) :=
    tsum_nonneg hnonneg
  by_cases hx0 : x ≤ 0
  · have hden : 0 < 1 - x := by linarith
    have hsmall : 1 / (1 - x) ≤ 1 := by
      apply (div_le_iff₀ hden).2
      linarith
    linarith
  · have hpos : 0 < x := lt_of_not_ge hx0
    by_cases hx1 : x = 1
    · have hzero : 1 / (1 - x) = 0 := by simp [hx1]
      rw [hzero]
      linarith
    · have hxlt : x < 1 := lt_of_le_of_ne hx hx1
      have hprod : 0 < (1 - x) * (1 + x) :=
        mul_pos (by linarith) (by linarith)
      have hsq : x ^ 2 < 1 := by nlinarith
      have hseries :
          (∑' n : ℕ, x ^ (2 * n)) = (1 - x ^ 2)⁻¹ := by
        simp_rw [pow_mul]
        exact tsum_geometric_of_lt_one (sq_nonneg x) hsq
      have hbound : 1 / (1 - x) ≤ 2 * (1 - x ^ 2)⁻¹ := by
        change 1 / (1 - x) ≤ 2 / (1 - x ^ 2)
        apply (div_le_div_iff₀ (by linarith : 0 < 1 - x)
          (by linarith : 0 < 1 - x ^ 2)).2
        nlinarith [sq_nonneg (1 - x)]
      rw [hseries]
      linarith

private lemma integrable_even_power_series
    (h : Summable fun n : ℕ =>
      ∫ t : TorMom 3, latLam t ^ (2 * n)) :
    Integrable fun t : TorMom 3 => ∑' n : ℕ, latLam t ^ (2 * n) := by
  have hnorm (n : ℕ) (t : TorMom 3) :
      ‖latLam t ^ (2 * n)‖ = latLam t ^ (2 * n) := by
    rw [Real.norm_eq_abs]
    apply abs_of_nonneg
    rw [Nat.mul_comm 2 n, pow_mul]
    exact sq_nonneg _
  have hs : Summable fun n : ℕ =>
      ∫ t : TorMom 3, ‖latLam t ^ (2 * n)‖ := by
    simpa only [hnorm] using h
  have hsum :
      HasSum
        (fun n : ℕ => ∫ t : TorMom 3, latLam t ^ (2 * n))
        (∫ t : TorMom 3, ∑' n : ℕ, latLam t ^ (2 * n)) :=
    hasSum_integral_of_summable_integral_norm
      (fun n : ℕ => integrable_latLam_pow (2 * n)) hs
  have hone :
      (∫ t : TorMom 3, latLam t ^ (2 * (0 : ℕ))) = 1 := by
    simp [torMom_volume_real_univ]
  have hle :
      (∫ t : TorMom 3, latLam t ^ (2 * (0 : ℕ))) ≤
        ∑' n : ℕ, ∫ t : TorMom 3, latLam t ^ (2 * n) :=
    h.le_tsum 0 (fun n _ => even_moment_nonneg n)
  rw [hone] at hle
  have hpos :
      0 < ∑' n : ℕ, ∫ t : TorMom 3, latLam t ^ (2 * n) := by
    linarith
  by_contra hnot
  have hz :
      (∫ t : TorMom 3, ∑' n : ℕ, latLam t ^ (2 * n)) = 0 :=
    integral_undef hnot
  exact (ne_of_gt hpos) (hsum.tsum_eq.trans hz)

private lemma integrable_resolvent_of_summable_moments
    (h : Summable fun n : ℕ =>
      ∫ t : TorMom 3, latLam t ^ (2 * n)) :
    Integrable fun t : TorMom 3 => 1 / (1 - latLam t) := by
  have hmajor :
      Integrable (fun t : TorMom 3 =>
        1 + 2 * (∑' n : ℕ, latLam t ^ (2 * n))) :=
    (integrable_const (1 : ℝ)).add
      ((integrable_even_power_series h).const_mul 2)
  have hm : Measurable (fun t : TorMom 3 => 1 / (1 - latLam t)) :=
    measurable_const.div (measurable_const.sub continuous_latLam.measurable)
  refine hmajor.mono' hm.aestronglyMeasurable ?_
  filter_upwards [] with t
  have hn : 0 ≤ 1 / (1 - latLam t) :=
    div_nonneg (by norm_num) (sub_nonneg.mpr (latLam_mem_Icc t).2)
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact reciprocal_le_one_add_twice_tsum_even (latLam t) (latLam_mem_Icc t).2

private lemma green_integrable_of_moment_decay
    (h : ∀ n : ℕ, 1 ≤ n →
      ∫ t, latLam t ^ (2 * n) ≤ (n : ℝ) ^ (-(3 / 2) : ℝ)) :
    Integrable fun t : TorMom 3 => 1 / latSymbol t := by
  have heq :
      (fun t : TorMom 3 => 1 / latSymbol t) =
        (fun t : TorMom 3 => (1 / 6 : ℝ) * (1 / (1 - latLam t))) := by
    funext t
    rw [latSymbol_eq, div_mul_div_comm, one_mul]
  rw [heq]
  exact (integrable_resolvent_of_summable_moments
    (summable_even_moments_of_decay h)).const_mul (1 / 6 : ℝ)

/-- `1 / ∑_a (2 - 2 cos p_a)` is integrable in three dimensions. -/
theorem green_integrable : Integrable fun t : TorMom 3 => 1 / latSymbol t := by
  exact green_integrable_of_moment_decay fun n hn => (lam_moment n hn).2

private def returnMoment (n : ℕ) : ℝ :=
  (36 : ℝ)⁻¹ ^ n * (2 * n).choose n *
    ∑ j ∈ Finset.range (n + 1),
      ((n.choose j : ℝ) ^ 2 * (2 * j).choose j)

private def gammaMomentSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (∫ t : TorMom 3, latLam t ^ (2 * (k + 1))) / (2 * (k : ℝ) + 1)

private def gammaExactSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    returnMoment (k + 1) / (2 * (k : ℝ) + 1)

private lemma gammaMomentSum_nonneg (N : ℕ) :
    0 ≤ gammaMomentSum N := by
  unfold gammaMomentSum
  exact Finset.sum_nonneg fun k _ =>
    div_nonneg (even_moment_nonneg (k + 1)) (by positivity)

private lemma gammaMomentSum_eq (N : ℕ) :
    gammaMomentSum N = gammaExactSum N := by
  unfold gammaMomentSum gammaExactSum
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hk' :
      (∫ t : TorMom 3, latLam t ^ (2 * (k + 1))) = returnMoment (k + 1) :=
    lam_moment_formula (k + 1) (by omega)
  exact congrArg (fun x : ℝ => x / (2 * (k : ℝ) + 1)) hk'

private lemma summable_gamma_moments :
    Summable (fun k : ℕ =>
      (∫ t : TorMom 3, latLam t ^ (2 * (k + 1))) /
        (2 * (k : ℝ) + 1)) := by
  have hs :
      Summable (fun n : ℕ => ∫ t : TorMom 3, latLam t ^ (2 * n)) :=
    summable_even_moments_of_decay fun n hn => (lam_moment n hn).2
  have hs' :
      Summable (fun k : ℕ =>
        ∫ t : TorMom 3, latLam t ^ (2 * (k + 1))) :=
    (summable_nat_add_iff 1).mpr hs
  refine Summable.of_nonneg_of_le
    (fun k => div_nonneg (even_moment_nonneg (k + 1)) (by positivity))
    (fun k => ?_) hs'
  apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ) + 1)).2
  have hm := even_moment_nonneg (k + 1)
  have hmul := mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) by positivity) hm
  nlinarith

private lemma gamma_im_sq_le_one (t : TorMom 3) :
    (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 ≤ 1 := by
  have h := congrArg (fun r : ℝ => r ^ 2)
    (mFourier_pointwise_norm_one (stepZ 1 0) t)
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  norm_num at h
  nlinarith [sq_nonneg (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).re]

private lemma gamma_im_sq_eq_zero_of_lam_extreme (t : TorMom 3)
    (h : latLam t = 1 ∨ latLam t = -1) :
    (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 = 0 := by
  rcases h with h | h
  · have hs : latSymbol t = 0 := by
      rw [latSymbol_eq, h]
      ring
    have him := im_sq_le_norm_sub_one_sq
      (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ)
    have ht := latSymbol_term_le t 0
    rw [hs] at ht
    nlinarith [sq_nonneg (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im]
  · have hcoord (a : Fin 3) :
        0 ≤ 1 + (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re := by
      have hr := Complex.abs_re_le_norm
        (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ)
      rw [mFourier_pointwise_norm_one] at hr
      have hlo := (abs_le.mp hr).1
      linarith
    have hsumreal :
        (∑ a : Fin 3,
          (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re) = -3 := by
      unfold latLam at h
      linarith
    have hsum :
        (∑ a : Fin 3,
          (1 + (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re)) = 0 := by
      rw [Finset.sum_add_distrib, hsumreal]
      norm_num
    have ht :
        1 + (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).re ≤
          ∑ a : Fin 3,
            (1 + (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re) :=
      Finset.single_le_sum (fun a _ => hcoord a) (Finset.mem_univ 0)
    rw [hsum] at ht
    have hre :
        (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).re = -1 := by
      linarith [hcoord 0]
    have hn := congrArg (fun r : ℝ => r ^ 2)
      (mFourier_pointwise_norm_one (stepZ 1 0) t)
    rw [Complex.sq_norm, Complex.normSq_apply, hre] at hn
    norm_num at hn
    nlinarith

private def gammaSeriesTerm (n : ℕ) (t : TorMom 3) : ℝ :=
  (1 / 3 : ℝ) *
    (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 *
    (1 + latLam t) * latLam t ^ (2 * n)

private lemma gammaSeriesTerm_nonneg (n : ℕ) (t : TorMom 3) :
    0 ≤ gammaSeriesTerm n t := by
  have hp : 0 ≤ 1 + latLam t := by
    linarith [(latLam_mem_Icc t).1]
  have he : 0 ≤ latLam t ^ (2 * n) := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact sq_nonneg _
  unfold gammaSeriesTerm
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hp) he

private lemma gammaSeriesTerm_le (n : ℕ) (t : TorMom 3) :
    gammaSeriesTerm n t ≤ (2 / 3 : ℝ) * latLam t ^ (2 * n) := by
  have hp : 0 ≤ 1 + latLam t := by
    linarith [(latLam_mem_Icc t).1]
  have he : 0 ≤ latLam t ^ (2 * n) := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact sq_nonneg _
  have hc :
      (1 / 3 : ℝ) *
          (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 *
          (1 + latLam t) ≤ 2 / 3 := by
    calc
      (1 / 3 : ℝ) *
          (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 *
          (1 + latLam t) ≤
          (1 / 3 : ℝ) * 1 * (1 + latLam t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (gamma_im_sq_le_one t) (by norm_num)) hp
      _ ≤ 2 / 3 := by
        linarith [(latLam_mem_Icc t).2]
  unfold gammaSeriesTerm
  exact mul_le_mul_of_nonneg_right hc he

private lemma continuous_gammaSeriesTerm (n : ℕ) :
    Continuous (gammaSeriesTerm n) := by
  have hc : Continuous (fun t : TorMom 3 =>
      (1 / 3 : ℝ) *
        (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2) := by
    fun_prop
  exact (hc.mul (continuous_const.add continuous_latLam)).mul
    (continuous_latLam.pow (2 * n))

private lemma integrable_gammaSeriesTerm (n : ℕ) :
    Integrable (gammaSeriesTerm n) := by
  refine ((integrable_latLam_pow (2 * n)).const_mul (2 / 3 : ℝ)).mono'
    (continuous_gammaSeriesTerm n).measurable.aestronglyMeasurable ?_
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_of_nonneg (gammaSeriesTerm_nonneg n t)]
  exact gammaSeriesTerm_le n t

private lemma gammaIntegrand_eq_series (t : TorMom 3) :
    gammaIntegrand t = ∑' n : ℕ, gammaSeriesTerm n t := by
  by_cases hplus : latLam t = 1
  · have him := gamma_im_sq_eq_zero_of_lam_extreme t (Or.inl hplus)
    simp [gammaIntegrand, gammaSeriesTerm, him]
  by_cases hminus : latLam t = -1
  · have him := gamma_im_sq_eq_zero_of_lam_extreme t (Or.inr hminus)
    simp [gammaIntegrand, gammaSeriesTerm, him]
  have hlt : latLam t < 1 :=
    lt_of_le_of_ne (latLam_mem_Icc t).2 hplus
  have hgt : -1 < latLam t :=
    lt_of_le_of_ne (latLam_mem_Icc t).1 (Ne.symm hminus)
  have hp : 0 < 1 - latLam t := by linarith
  have hm : 0 < 1 + latLam t := by linarith
  have hsq : latLam t ^ 2 < 1 := by
    nlinarith [mul_pos hp hm]
  have hgeom :
      (∑' n : ℕ, latLam t ^ (2 * n)) = (1 - latLam t ^ 2)⁻¹ := by
    simp_rw [pow_mul]
    exact tsum_geometric_of_lt_one (sq_nonneg _) hsq
  change gammaIntegrand t =
    ∑' n : ℕ,
      ((1 / 3 : ℝ) *
        (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 *
        (1 + latLam t)) * latLam t ^ (2 * n)
  rw [tsum_mul_left, hgeom]
  unfold gammaIntegrand
  rw [latSymbol_eq]
  field_simp [ne_of_gt hp, ne_of_gt (sub_pos.mpr hsq)]
  <;> ring

private lemma summable_integral_norm_gammaSeriesTerm :
    Summable (fun n : ℕ => ∫ t : TorMom 3, ‖gammaSeriesTerm n t‖) := by
  have heven :
      Summable (fun n : ℕ => ∫ t : TorMom 3, latLam t ^ (2 * n)) :=
    summable_even_moments_of_decay fun n hn => (lam_moment n hn).2
  have hb :
      Summable (fun n : ℕ =>
        (2 / 3 : ℝ) * ∫ t : TorMom 3, latLam t ^ (2 * n)) := by
    first
    | exact heven.mul_left (2 / 3 : ℝ)
    | exact (heven.hasSum.mul_left (2 / 3 : ℝ)).summable
    | simpa only [smul_eq_mul] using heven.smul (2 / 3 : ℝ)
  have hbound (n : ℕ) :
      (∫ t : TorMom 3, gammaSeriesTerm n t) ≤
        (2 / 3 : ℝ) * ∫ t : TorMom 3, latLam t ^ (2 * n) := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_gammaSeriesTerm n)
      ((integrable_latLam_pow (2 * n)).const_mul (2 / 3 : ℝ))
      (gammaSeriesTerm_le n)
  have hs : Summable (fun n : ℕ => ∫ t : TorMom 3, gammaSeriesTerm n t) :=
    Summable.of_nonneg_of_le
      (fun n => integral_nonneg (gammaSeriesTerm_nonneg n)) hbound hb
  have hnorm (n : ℕ) (t : TorMom 3) :
      ‖gammaSeriesTerm n t‖ = gammaSeriesTerm n t := by
    rw [Real.norm_eq_abs, abs_of_nonneg (gammaSeriesTerm_nonneg n t)]
  simpa only [hnorm] using hs

/-- Translation of the first angle by `θ`. -/
private def firstShift (θ : ℝ) : TorMom 3 :=
  Pi.single 0 (((θ / (2 * Real.pi) : ℝ)) : UnitAddCircle)

private lemma mFourier_step_eq (a : Fin 3) (t : TorMom 3) :
    (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ) = fourier 1 (t a) := by
  simp only [stepZ, Nat.cast_one]
  exact UnitAddTorus.mFourier_single t a

private lemma mFourier_step_add (a : Fin 3) (t s : TorMom 3) :
    (UnitAddTorus.mFourier (stepZ 1 a) (t + s) : ℂ) =
      UnitAddTorus.mFourier (stepZ 1 a) t * UnitAddTorus.mFourier (stepZ 1 a) s := by
  simp only [mFourier_step_eq, Pi.add_apply, fourier_one, AddCircle.toCircle_add, Circle.coe_mul]

private lemma mFourier_firstShift_zero (θ : ℝ) :
    (UnitAddTorus.mFourier (stepZ 1 0) (firstShift θ) : ℂ) =
      ⟨Real.cos θ, Real.sin θ⟩ := by
  rw [mFourier_step_eq, firstShift, Pi.single_eq_same, fourier_coe_apply]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((θ / (2 * Real.pi) : ℝ) : ℂ) /
      ((1 : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [h]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
  · rw [Complex.exp_ofReal_mul_I_im]

private lemma mFourier_firstShift_ne (θ : ℝ) (a : Fin 3) (ha : a ≠ 0) :
    (UnitAddTorus.mFourier (stepZ 1 a) (firstShift θ) : ℂ) = 1 := by
  rw [mFourier_step_eq, firstShift, Pi.single_eq_of_ne ha, fourier_eval_zero]

private abbrev cosAt (a : Fin 3) (t : TorMom 3) : ℝ := (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re
private abbrev sinAt (a : Fin 3) (t : TorMom 3) : ℝ := (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).im

private lemma cosAt_shift (t : TorMom 3) (θ : ℝ) :
    cosAt 0 (t + firstShift θ) = cosAt 0 t * Real.cos θ - sinAt 0 t * Real.sin θ := by
  simp only [cosAt, sinAt, mFourier_step_add, mFourier_firstShift_zero, Complex.mul_re]

private lemma sinAt_shift (t : TorMom 3) (θ : ℝ) :
    sinAt 0 (t + firstShift θ) = cosAt 0 t * Real.sin θ + sinAt 0 t * Real.cos θ := by
  simp only [cosAt, sinAt, mFourier_step_add, mFourier_firstShift_zero, Complex.mul_im]

private lemma latLam_shift (t : TorMom 3) (θ : ℝ) :
    latLam (t + firstShift θ) = latLam t + (cosAt 0 (t + firstShift θ) - cosAt 0 t) / 3 := by
  have h1 := mFourier_firstShift_ne θ 1 (by decide)
  have h2 := mFourier_firstShift_ne θ 2 (by decide)
  simp only [latLam, cosAt, Fin.sum_univ_three]
  rw [mFourier_step_add 1, mFourier_step_add 2, h1, h2, mul_one, mul_one]
  ring

private lemma cosAt_deriv (t : TorMom 3) (θ : ℝ) :
    HasDerivAt (fun x => cosAt 0 (t + firstShift x)) (-(sinAt 0 (t + firstShift θ))) θ := by
  have h : (fun x => cosAt 0 (t + firstShift x)) =
      fun x => cosAt 0 t * Real.cos x - sinAt 0 t * Real.sin x := by
    funext x
    exact cosAt_shift t x
  rw [h, sinAt_shift]
  have h1 := ((Real.hasDerivAt_cos θ).const_mul (cosAt 0 t)).sub
    ((Real.hasDerivAt_sin θ).const_mul (sinAt 0 t))
  convert h1 using 1
  ring

private lemma sinAt_deriv (t : TorMom 3) (θ : ℝ) :
    HasDerivAt (fun x => sinAt 0 (t + firstShift x)) (cosAt 0 (t + firstShift θ)) θ := by
  have h : (fun x => sinAt 0 (t + firstShift x)) =
      fun x => cosAt 0 t * Real.sin x + sinAt 0 t * Real.cos x := by
    funext x
    exact sinAt_shift t x
  rw [h, cosAt_shift]
  have h1 := ((Real.hasDerivAt_sin θ).const_mul (cosAt 0 t)).add
    ((Real.hasDerivAt_cos θ).const_mul (sinAt 0 t))
  convert h1 using 1
  ring

private lemma latLam_deriv (t : TorMom 3) (θ : ℝ) :
    HasDerivAt (fun x => latLam (t + firstShift x)) (-(sinAt 0 (t + firstShift θ)) / 3) θ := by
  have h : (fun x => latLam (t + firstShift x)) =
      fun x => latLam t + (cosAt 0 (t + firstShift x) - cosAt 0 t) / 3 := by
    funext x
    exact latLam_shift t x
  rw [h]
  exact (((cosAt_deriv t θ).sub_const _).div_const 3).const_add _

private lemma cosAt_cont (a : Fin 3) : Continuous (cosAt a) := by
  unfold cosAt
  fun_prop

private lemma sinAt_cont (a : Fin 3) : Continuous (sinAt a) := by
  unfold sinAt
  fun_prop

/-- Integration by parts in the first angle. -/
private lemma moment_by_parts (m : ℕ) :
    ∫ t : TorMom 3, latLam t ^ m * sinAt 0 t ^ 2 =
      3 / ((m : ℝ) + 1) * ∫ t : TorMom 3, latLam t ^ (m + 1) * cosAt 0 t := by
  let G : TorMom 3 → ℝ := fun t => latLam t ^ (m + 1) * sinAt 0 t
  let P : TorMom 3 → ℝ := fun t =>
    ((m + 1 : ℕ) : ℝ) * latLam t ^ m * (-(sinAt 0 t) / 3) * sinAt 0 t +
      latLam t ^ (m + 1) * cosAt 0 t
  have hGc : Continuous G := (continuous_latLam.pow _).mul (sinAt_cont 0)
  have hPc : Continuous P :=
    (((continuous_const.mul (continuous_latLam.pow _)).mul ((sinAt_cont 0).neg.div_const 3)).mul
      (sinAt_cont 0)).add ((continuous_latLam.pow _).mul (cosAt_cont 0))
  obtain ⟨C, hC⟩ := (isCompact_univ (X := TorMom 3)).exists_bound_of_continuousOn hPc.continuousOn
  have hderiv : ∀ (t : TorMom 3) (θ : ℝ),
      HasDerivAt (fun x => G (t + firstShift x)) (P (t + firstShift θ)) θ := by
    intro t θ
    have h := ((latLam_deriv t θ).pow (m + 1)).mul (sinAt_deriv t θ)
    refine h.congr_deriv ?_
    simp only [P, Nat.add_sub_cancel, Pi.pow_apply]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (TorMom 3))) (x₀ := (0 : ℝ)) (s := Set.univ)
    (F := fun x t => G (t + firstShift x)) (F' := fun x t => P (t + firstShift x))
    (bound := fun _ => C) Filter.univ_mem
    (Filter.Eventually.of_forall fun x =>
      (hGc.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (torus_cont_integrable _ (hGc.comp (continuous_id.add continuous_const)))
    (hPc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t x _ => hC _ (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun t x _ => hderiv t x)
  have hinv : ∀ (f : TorMom 3 → ℝ) (x : ℝ),
      ∫ t : TorMom 3, f (t + firstShift x) = ∫ t : TorMom 3, f t :=
    fun f x => integral_add_right_eq_self f (firstShift x)
  have h2 := hmain.2
  simp_rw [hinv] at h2
  have hP0 : ∫ t : TorMom 3, P t = 0 := h2.unique (hasDerivAt_const _ _)
  have hsplit : ∫ t : TorMom 3, P t =
      -(((m : ℝ) + 1) / 3) * (∫ t : TorMom 3, latLam t ^ m * sinAt 0 t ^ 2) +
        ∫ t : TorMom 3, latLam t ^ (m + 1) * cosAt 0 t := by
    have hi1 : Integrable (fun t : TorMom 3 => -(((m : ℝ) + 1) / 3) *
        (latLam t ^ m * sinAt 0 t ^ 2)) :=
      (torus_cont_integrable _ ((continuous_latLam.pow m).mul ((sinAt_cont 0).pow 2))).const_mul _
    have hi2 : Integrable (fun t : TorMom 3 => latLam t ^ (m + 1) * cosAt 0 t) :=
      torus_cont_integrable _ ((continuous_latLam.pow (m + 1)).mul (cosAt_cont 0))
    rw [← integral_const_mul, ← integral_add hi1 hi2]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [P]
    push_cast
    ring
  rw [hP0] at hsplit
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  linarith

/-- The three coordinates play the same role. -/
private lemma moment_cos_direction (m : ℕ) (a : Fin 3) :
    ∫ t : TorMom 3, latLam t ^ m * cosAt a t = ∫ t : TorMom 3, latLam t ^ m * cosAt 0 t := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 a
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => UnitAddCircle) e
  have hval : ∀ (t : TorMom 3) (j : Fin 3),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) e t) j = t (e.symm j) := by
    intro t j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, e.symm_apply_apply]
  have h := hmp.integral_comp' (g := fun t : TorMom 3 => latLam t ^ m * cosAt a t)
  rw [← h]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have hsym : latLam (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) e t) =
      latLam t := by
    unfold latLam
    simp_rw [mFourier_step_eq, hval]
    rw [Equiv.sum_comp e.symm (fun j => (fourier 1 (t j) : ℂ).re)]
  have ha : e.symm a = 0 := by simp [e]
  change latLam (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) e t) ^ m *
      (UnitAddTorus.mFourier (stepZ 1 a)
        (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) e t) : ℂ).re =
    latLam t ^ m * (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).re
  rw [hsym, mFourier_step_eq, mFourier_step_eq, hval, ha]

private lemma moment_cos (m : ℕ) :
    ∫ t : TorMom 3, latLam t ^ m * cosAt 0 t = ∫ t : TorMom 3, latLam t ^ (m + 1) := by
  have hint : ∀ a : Fin 3, Integrable (fun t : TorMom 3 => latLam t ^ m * cosAt a t) :=
    fun a => torus_cont_integrable _ ((continuous_latLam.pow _).mul (cosAt_cont a))
  have h : ∫ t : TorMom 3, latLam t ^ (m + 1) =
      (1 / 3 : ℝ) * ∑ a : Fin 3, ∫ t : TorMom 3, latLam t ^ m * cosAt a t := by
    rw [← integral_finset_sum _ (fun a _ => hint a), ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    change latLam t ^ (m + 1) = 1 / 3 * ∑ a : Fin 3, latLam t ^ m * cosAt a t
    rw [← Finset.mul_sum, pow_succ]
    simp only [latLam, cosAt]
    ring
  rw [h]
  simp_rw [moment_cos_direction m]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Translation of all three angles by `π`. -/
private lemma odd_moment_zero (n : ℕ) :
    ∫ t : TorMom 3, latLam t ^ (2 * n + 1) * sinAt 0 t ^ 2 = 0 := by
  let h : TorMom 3 := fun _ => (((1 / 2 : ℝ)) : UnitAddCircle)
  have hh : ∀ a : Fin 3, (UnitAddTorus.mFourier (stepZ 1 a) h : ℂ) = -1 := by
    intro a
    rw [mFourier_step_eq, fourier_coe_apply]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) /
        ((1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_pi_mul_I]
  have hl : ∀ t : TorMom 3, latLam (t + h) = -latLam t := by
    intro t
    simp only [latLam, mFourier_step_add, hh, mul_neg, mul_one, Complex.neg_re,
      Finset.sum_neg_distrib, neg_div]
  have hs : ∀ t : TorMom 3, sinAt 0 (t + h) = -sinAt 0 t := by
    intro t
    simp only [sinAt, mFourier_step_add, hh, mul_neg, mul_one, Complex.neg_im]
  have h2 := integral_add_right_eq_self (μ := (volume : Measure (TorMom 3)))
    (fun t : TorMom 3 => latLam t ^ (2 * n + 1) * sinAt 0 t ^ 2) h
  simp only [hl, hs] at h2
  have h3 : ∀ t : TorMom 3, (-latLam t) ^ (2 * n + 1) * (-sinAt 0 t) ^ 2 =
      -(latLam t ^ (2 * n + 1) * sinAt 0 t ^ 2) := by
    intro t
    rw [Odd.neg_pow ⟨n, rfl⟩, neg_sq, neg_mul]
  simp_rw [h3] at h2
  rw [integral_neg] at h2
  linarith

private lemma gamma_polynomial_moment (n : ℕ) :
    (∫ t : TorMom 3,
      (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 *
        (1 + latLam t) * latLam t ^ (2 * n)) =
      (3 / (2 * (n : ℝ) + 1)) *
        ∫ t : TorMom 3, latLam t ^ (2 * (n + 1)) := by
  have h1 := moment_by_parts (2 * n)
  rw [moment_cos] at h1
  have h2 := odd_moment_zero n
  have hsplit : (∫ t : TorMom 3, (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 *
      (1 + latLam t) * latLam t ^ (2 * n)) =
      (∫ t : TorMom 3, latLam t ^ (2 * n) * sinAt 0 t ^ 2) +
        ∫ t : TorMom 3, latLam t ^ (2 * n + 1) * sinAt 0 t ^ 2 := by
    have hi : ∀ k : ℕ, Integrable (fun t : TorMom 3 => latLam t ^ k * sinAt 0 t ^ 2) :=
      fun k => torus_cont_integrable _ ((continuous_latLam.pow k).mul ((sinAt_cont 0).pow 2))
    rw [← integral_add (hi (2 * n)) (hi (2 * n + 1))]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [sinAt]
    ring
  rw [hsplit, h1, h2, add_zero]
  push_cast
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]

private lemma gammaSeriesTerm_integral (n : ℕ) :
    (∫ t : TorMom 3, gammaSeriesTerm n t) =
      (∫ t : TorMom 3, latLam t ^ (2 * (n + 1))) /
        (2 * (n : ℝ) + 1) := by
  have heq :
      gammaSeriesTerm n =
        (fun t : TorMom 3 =>
          (1 / 3 : ℝ) *
            ((UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 *
              (1 + latLam t) * latLam t ^ (2 * n))) := by
    funext t
    unfold gammaSeriesTerm
    ring
  rw [heq, integral_const_mul, gamma_polynomial_moment]
  ring

private lemma gamma_eq_moment_tsum :
    gam = ∑' k : ℕ,
      (∫ t : TorMom 3, latLam t ^ (2 * (k + 1))) /
        (2 * (k : ℝ) + 1) := by
  have hsum :
      HasSum
        (fun n : ℕ => ∫ t : TorMom 3, gammaSeriesTerm n t)
        (∫ t : TorMom 3, ∑' n : ℕ, gammaSeriesTerm n t) :=
    hasSum_integral_of_summable_integral_norm
      integrable_gammaSeriesTerm summable_integral_norm_gammaSeriesTerm
  change (∫ t : TorMom 3, gammaIntegrand t) = _
  calc
    (∫ t : TorMom 3, gammaIntegrand t) =
        ∫ t : TorMom 3, ∑' n : ℕ, gammaSeriesTerm n t := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact gammaIntegrand_eq_series t
    _ = ∑' n : ℕ, ∫ t : TorMom 3, gammaSeriesTerm n t :=
      hsum.tsum_eq.symm
    _ = ∑' n : ℕ,
        (∫ t : TorMom 3, latLam t ^ (2 * (n + 1))) /
          (2 * (n : ℝ) + 1) :=
      tsum_congr gammaSeriesTerm_integral

private lemma rpow_neg_three_halves_eq (x : ℝ) (hx : 0 < x) :
    x ^ (-(3 / 2) : ℝ) = 1 / (x * Real.sqrt x) := by
  calc
    x ^ (-(3 / 2) : ℝ) = (x ^ ((1 : ℝ) + 1 / 2))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hx)]
      congr 1 <;> norm_num
    _ = 1 / (x * Real.sqrt x) := by
      rw [Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

private lemma weighted_inverse_sqrt_le_telescope (x : ℝ) (hx : 0 < x) :
    (1 / ((x + 1) * Real.sqrt (x + 1))) / (2 * x + 1) ≤
      1 / (2 * x * Real.sqrt x) -
        1 / (2 * (x + 1) * Real.sqrt (x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hs1 : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.2 hx1
  have hmono :
      1 / (2 * x * Real.sqrt (x + 1)) ≤
        1 / (2 * x * Real.sqrt x) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith : x ≤ x + 1))
      (by positivity)
  calc
    (1 / ((x + 1) * Real.sqrt (x + 1))) / (2 * x + 1) ≤
        (1 / ((x + 1) * Real.sqrt (x + 1))) / (2 * x) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = 1 / (2 * x * Real.sqrt (x + 1)) -
        1 / (2 * (x + 1) * Real.sqrt (x + 1)) := by
      field_simp [ne_of_gt hx, ne_of_gt hx1, ne_of_gt hs1]
      <;> ring
    _ ≤ 1 / (2 * x * Real.sqrt x) -
        1 / (2 * (x + 1) * Real.sqrt (x + 1)) :=
      sub_le_sub_right hmono _

private def gammaTailPotential (n : ℕ) : ℝ :=
  1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ))

private lemma gamma_moment_term_le_telescope (k : ℕ) (hk : 1 ≤ k) :
    (∫ t : TorMom 3, latLam t ^ (2 * (k + 1))) /
        (2 * (k : ℝ) + 1) ≤
      gammaTailPotential k - gammaTailPotential (k + 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hm := (lam_moment (k + 1) (by omega)).2
  rw [rpow_neg_three_halves_eq _ (by positivity)] at hm
  unfold gammaTailPotential
  calc
    (∫ t : TorMom 3, latLam t ^ (2 * (k + 1))) /
        (2 * (k : ℝ) + 1) ≤
        (1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) /
          (2 * (k : ℝ) + 1) :=
      div_le_div_of_nonneg_right hm (by positivity)
    _ ≤ 1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) -
        1 / (2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        weighted_inverse_sqrt_le_telescope (k : ℝ) hkpos

private lemma gammaMomentSum_succ (N : ℕ) :
    gammaMomentSum (N + 1) =
      gammaMomentSum N +
        (∫ t : TorMom 3, latLam t ^ (2 * (N + 1))) /
          (2 * (N : ℝ) + 1) := by
  simp only [gammaMomentSum, Finset.sum_range_succ]

private lemma gammaMomentSum_sub_le_tail (N m : ℕ) (hN : 1 ≤ N) :
    gammaMomentSum (N + m) - gammaMomentSum N ≤
      gammaTailPotential N - gammaTailPotential (N + m) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have ht := gamma_moment_term_le_telescope (N + m) (by omega)
      change gammaMomentSum ((N + m) + 1) - gammaMomentSum N ≤
        gammaTailPotential N - gammaTailPotential ((N + m) + 1)
      rw [gammaMomentSum_succ]
      linarith

private lemma gammaMomentSum_tail_bound :
    gam ≤ gammaMomentSum 625 + (43 / 1000000 : ℝ) := by
  have hlim :
      Filter.Tendsto gammaMomentSum Filter.atTop (nhds gam) := by
    rw [gamma_eq_moment_tsum]
    change Filter.Tendsto
      (fun N : ℕ =>
        ∑ k ∈ Finset.range N,
          (∫ t : TorMom 3, latLam t ^ (2 * (k + 1))) /
            (2 * (k : ℝ) + 1))
      Filter.atTop
      (nhds (∑' k : ℕ,
        (∫ t : TorMom 3, latLam t ^ (2 * (k + 1))) /
          (2 * (k : ℝ) + 1)))
    exact summable_gamma_moments.hasSum.tendsto_sum_nat
  have hall :
      ∀ᶠ m : ℕ in Filter.atTop,
        gammaMomentSum m ≤ gammaMomentSum 625 + gammaTailPotential 625 := by
    apply Filter.eventually_atTop.2
    refine ⟨625, fun m hm => ?_⟩
    have ht := gammaMomentSum_sub_le_tail 625 (m - 625) (by norm_num)
    have heq : 625 + (m - 625) = m := by omega
    rw [heq] at ht
    have hp : 0 ≤ gammaTailPotential m := by
      unfold gammaTailPotential
      positivity
    linarith
  have hbound :
      gam ≤ gammaMomentSum 625 + gammaTailPotential 625 :=
    le_of_tendsto hlim hall
  have hsqrt : Real.sqrt (625 : ℝ) = 25 := by
    rw [show (625 : ℝ) = (25 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25)]
  have hpot : gammaTailPotential 625 ≤ (43 / 1000000 : ℝ) := by
    norm_num [gammaTailPotential, hsqrt]
  linarith

private structure GammaCertificate where
  previous : ℕ
  next : ℕ
  partialSum : ℕ

private def gammaCertificateIncrement (n q : ℕ) : ℕ :=
  1000000000000 * q / (36 ^ (n + 1) * (2 * n + 1)) + 1

private def gammaCertificateState : ℕ → GammaCertificate
  | 0 => ⟨1, 6, 0⟩
  | n + 1 =>
      let s := gammaCertificateState n
      ⟨s.next,
        (2 * (2 * n + 3) * (10 * n ^ 2 + 30 * n + 23) * s.next -
          36 * (n + 1) * (2 * n + 3) * (2 * n + 1) * s.previous) /
          (n + 2) ^ 3,
        s.partialSum + gammaCertificateIncrement n s.next⟩

private def latticeReturnCount (n : ℕ) : ℕ :=
  (2 * n).choose n *
    ∑ j ∈ Finset.range (n + 1), (n.choose j ^ 2 * (2 * j).choose j)

private lemma latticeReturnCount_cast (n : ℕ) :
    (latticeReturnCount n : ℝ) = ((2 * n).choose n : ℝ) * latticeSum n := by
  unfold latticeReturnCount latticeSum
  push_cast
  rfl

private lemma latticeReturnCount_recurrence (n : ℕ) :
    (n + 2) ^ 3 * latticeReturnCount (n + 2) +
        36 * (n + 1) * (2 * n + 3) * (2 * n + 1) * latticeReturnCount n =
      2 * (2 * n + 3) * (10 * n ^ 2 + 30 * n + 23) *
        latticeReturnCount (n + 1) := by
  have h : (((n + 2) ^ 3 * latticeReturnCount (n + 2) +
        36 * (n + 1) * (2 * n + 3) * (2 * n + 1) * latticeReturnCount n : ℕ) : ℝ) =
      ((2 * (2 * n + 3) * (10 * n ^ 2 + 30 * n + 23) *
        latticeReturnCount (n + 1) : ℕ) : ℝ) := by
    have h0 := latticeSum_recurrence n
    have h1 := centralBinom_step n
    have h2 := centralBinom_step (n + 1)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      latticeReturnCount_cast]
    simp only [Nat.cast_add, Nat.cast_one] at h2
    generalize (((2 * n).choose n : ℕ) : ℝ) = c0 at *
    generalize (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) = c1 at *
    change (((2 * (n + 2)).choose (n + 2) : ℕ) : ℝ) * ((n : ℝ) + 1 + 1) = _ at h2
    generalize (((2 * (n + 2)).choose (n + 2) : ℕ) : ℝ) = c2 at *
    linear_combination 2 * (2 * (n : ℝ) + 3) * c1 * h0 +
      ((n : ℝ) + 2) ^ 2 * latticeSum (n + 2) * h2 -
        18 * ((n : ℝ) + 1) * (2 * n + 3) * latticeSum n * h1
  exact_mod_cast h

private lemma gammaCertificateState_counts (n : ℕ) :
    (gammaCertificateState n).previous = latticeReturnCount n ∧
      (gammaCertificateState n).next = latticeReturnCount (n + 1) := by
  induction n with
  | zero =>
      norm_num [gammaCertificateState, latticeReturnCount, Finset.sum_range_succ]
  | succ n ih =>
      constructor
      · change (gammaCertificateState n).next = latticeReturnCount (n + 1)
        exact ih.2
      · change
          (2 * (2 * n + 3) * (10 * n ^ 2 + 30 * n + 23) *
                (gammaCertificateState n).next -
              36 * (n + 1) * (2 * n + 3) * (2 * n + 1) *
                (gammaCertificateState n).previous) /
              (n + 2) ^ 3 =
            latticeReturnCount (n + 2)
        rw [ih.1, ih.2]
        have hnum :
            2 * (2 * n + 3) * (10 * n ^ 2 + 30 * n + 23) *
                  latticeReturnCount (n + 1) -
                36 * (n + 1) * (2 * n + 3) * (2 * n + 1) *
                  latticeReturnCount n =
              (n + 2) ^ 3 * latticeReturnCount (n + 2) := by
          have hr := latticeReturnCount_recurrence n
          omega
        rw [hnum]
        exact Nat.mul_div_cancel_left _ (by positivity)

private lemma gammaCertificate_next_eq (n : ℕ) :
    (gammaCertificateState n).next =
      (2 * (n + 1)).choose (n + 1) *
        ∑ j ∈ Finset.range (n + 2),
          ((n + 1).choose j ^ 2 * (2 * j).choose j) := by
  change (gammaCertificateState n).next = latticeReturnCount (n + 1)
  exact (gammaCertificateState_counts n).2

private lemma returnMoment_certificate_eq (n : ℕ) :
    returnMoment (n + 1) =
      ((gammaCertificateState n).next : ℝ) / (36 : ℝ) ^ (n + 1) := by
  rw [gammaCertificate_next_eq]
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
  unfold returnMoment
  rw [inv_pow]
  ring

private lemma nat_div_lt_cast_succ (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) < ((a / b + 1 : ℕ) : ℝ) := by
  have hmod : a % b < b := Nat.mod_lt a hb
  have hdecomp : a % b + b * (a / b) = a := Nat.mod_add_div a b
  have hmul : a < b * (a / b + 1) := by
    nlinarith
  apply (div_lt_iff₀ (show (0 : ℝ) < (b : ℝ) by exact_mod_cast hb)).2
  have hh : (a : ℝ) < (b : ℝ) * ((a / b + 1 : ℕ) : ℝ) := by
    exact_mod_cast hmul
  simpa only [mul_comm] using hh

private lemma gammaCertificateIncrement_upper (n q : ℕ) :
    (q : ℝ) / (36 : ℝ) ^ (n + 1) / (2 * (n : ℝ) + 1) ≤
      (gammaCertificateIncrement n q : ℝ) / 1000000000000 := by
  have hd : 0 < (36 : ℕ) ^ (n + 1) * (2 * n + 1) := by
    positivity
  have hround :=
    nat_div_lt_cast_succ (1000000000000 * q)
      (36 ^ (n + 1) * (2 * n + 1)) hd
  apply (le_div_iff₀ (show (0 : ℝ) < 1000000000000 by norm_num)).2
  have hid :
      ((q : ℝ) / (36 : ℝ) ^ (n + 1) / (2 * (n : ℝ) + 1)) *
          1000000000000 =
        ((1000000000000 * q : ℕ) : ℝ) /
          ((36 ^ (n + 1) * (2 * n + 1) : ℕ) : ℝ) := by
    push_cast
    rw [div_div]
    ring
  rw [hid]
  exact le_of_lt hround

private lemma gammaExactSum_le_certificate (N : ℕ) :
    gammaExactSum N ≤
      ((gammaCertificateState N).partialSum : ℝ) / 1000000000000 := by
  induction N with
  | zero =>
      simp [gammaExactSum, gammaCertificateState]
  | succ N ih =>
      calc
        gammaExactSum (N + 1) =
            gammaExactSum N +
              returnMoment (N + 1) / (2 * (N : ℝ) + 1) := by
          simp only [gammaExactSum, Finset.sum_range_succ]
        _ ≤ ((gammaCertificateState N).partialSum : ℝ) / 1000000000000 +
            (gammaCertificateIncrement N (gammaCertificateState N).next : ℝ) /
              1000000000000 := by
          apply add_le_add ih
          rw [returnMoment_certificate_eq]
          exact gammaCertificateIncrement_upper N _
        _ = ((gammaCertificateState (N + 1)).partialSum : ℝ) /
            1000000000000 := by
          simp only [gammaCertificateState, Nat.cast_add, add_div]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma gammaCertificate_bound :
    (gammaCertificateState 625).partialSum < 209837000000 := by
  decide +kernel

private lemma gammaExactSum_bound :
    gammaExactSum 625 < (209837 / 1000000 : ℝ) := by
  calc
    gammaExactSum 625 ≤
        ((gammaCertificateState 625).partialSum : ℝ) / 1000000000000 :=
      gammaExactSum_le_certificate 625
    _ < (209837000000 : ℝ) / 1000000000000 := by
      apply div_lt_div_of_pos_right _ (by norm_num)
      exact_mod_cast gammaCertificate_bound
    _ = (209837 / 1000000 : ℝ) := by norm_num

/-- **Lemma 4.2.** `γ < 0.2099`. -/
theorem gamma_lt : gam < 0.2099 := by
  have hfinite : gammaMomentSum 625 < (209837 / 1000000 : ℝ) := by
    rw [gammaMomentSum_eq]
    exact gammaExactSum_bound
  calc
    gam ≤ gammaMomentSum 625 + (43 / 1000000 : ℝ) :=
      gammaMomentSum_tail_bound
    _ < (209837 / 1000000 : ℝ) + (43 / 1000000 : ℝ) := by
      linarith
    _ < 0.2099 := by norm_num

end HubbardTexture
