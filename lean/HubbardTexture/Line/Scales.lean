-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Line.Maximal

/-! # Lemma A.5 -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin (ip)
open scoped BigOperators

section Auxiliary

variable {L : ℕ} [NeZero L]

private lemma scales_sq2_nonneg (v : Fin 2 → ℂ) : 0 ≤ sq2 v := by
  unfold sq2
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma scales_formA_nonneg (χ v : Fin 2 → ℂ) : 0 ≤ formA χ v := by
  unfold formA
  exact add_nonneg
    (mul_nonneg (by norm_num [alpha0]) (scales_sq2_nonneg v))
    (mul_nonneg (by norm_num [theta0]) (sq_nonneg _))

private lemma scales_lineX_nonneg
    (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ) :
    0 ≤ lineX χ h := by
  unfold lineX
  exact Finset.sum_nonneg fun n _ => scales_formA_nonneg _ _

private def accumulatedAngle
    (ϑ : ZMod L → ℝ) (n : ZMod L) (s : ℕ) : ℝ :=
  ∑ m ∈ Finset.range s, ϑ (n + m)

private def weakQ
    (δ : ℝ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ) (s : ℕ) : ℝ := by
  classical
  exact 1 / (2 * (s : ℝ) ^ 2) *
    ∑ n : ZMod L,
      if accumulatedAngle ϑ n s ≤ δ then
        formA (χ n) (F (n + s) - F n) +
          formA (χ (n + s)) (F (n + s) - F n)
      else 0

private def strongQ
    (δ : ℝ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ) (s : ℕ) : ℝ := by
  classical
  exact 1 / (2 * (s : ℝ) ^ 2) *
    ∑ n : ZMod L,
      if accumulatedAngle ϑ n s ≤ δ then 0
      else
        formA (χ n) (F (n + s) - F n) +
          formA (χ (n + s)) (F (n + s) - F n)

private lemma weakQ_zero
    (δ : ℝ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ) :
    weakQ δ χ ϑ F 0 = 0 := by
  simp [weakQ]

private lemma lineQ_split
    (δ : ℝ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ) (s : ℕ) :
    lineQ χ F s = weakQ δ χ ϑ F s + strongQ δ χ ϑ F s := by
  classical
  unfold lineQ weakQ strongQ
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hw : accumulatedAngle ϑ n s ≤ δ <;> simp [hw]

private lemma scales_sum_shift (a : ZMod L → ℝ) (k : ZMod L) :
    (∑ n : ZMod L, a (n + k)) = ∑ n : ZMod L, a n := by
  classical
  refine Finset.sum_bij (fun n _ => n + k) ?_ ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_univ _
  · intro n hn m hm hnm
    exact add_right_cancel hnm
  · intro n hn
    exact ⟨n - k, Finset.mem_univ _, sub_add_cancel n k⟩
  · intro n hn
    rfl

private lemma scales_sum_window (a : ZMod L → ℝ) (s : ℕ) :
    (∑ n : ZMod L, ∑ m ∈ Finset.range s, a (n + m)) =
      (s : ℝ) * ∑ n : ZMod L, a n := by
  classical
  calc
    (∑ n : ZMod L, ∑ m ∈ Finset.range s, a (n + m)) =
        ∑ m ∈ Finset.range s, ∑ n : ZMod L, a (n + m) :=
      Finset.sum_comm
    _ = ∑ m ∈ Finset.range s, ∑ n : ZMod L, a n := by
      apply Finset.sum_congr rfl
      intro m hm
      exact scales_sum_shift a (m : ZMod L)
    _ = (s : ℝ) * ∑ n : ZMod L, a n := by
      simp [nsmul_eq_mul]

private lemma scales_avg_add
    (n₀ s₀ : ℕ) (f g : ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun s => f s + g s) =
      scaleAvg n₀ s₀ f + scaleAvg n₀ s₀ g := by
  simp only [scaleAvg, Finset.sum_add_distrib, mul_add]

private lemma scales_avg_mono
    (n₀ s₀ : ℕ) (f g : ℕ → ℝ) (hfg : ∀ s, f s ≤ g s) :
    scaleAvg n₀ s₀ f ≤ scaleAvg n₀ s₀ g := by
  unfold scaleAvg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro s hs
  exact hfg s

private lemma scales_avg_const
    (n₀ s₀ : ℕ) (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀) (c : ℝ) :
    scaleAvg n₀ s₀ (fun _ => c) = c := by
  have hn0 : (n₀ : ℝ) ≠ 0 := by
    exact_mod_cast (show n₀ ≠ 0 by omega)
  have hs0 : (s₀ : ℝ) ≠ 0 := by
    exact_mod_cast (show s₀ ≠ 0 by omega)
  have hblock (i : ℕ) :
      1 / ((2 : ℝ) ^ i * s₀) *
        (∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), c) = c := by
    have htop :
        2 ^ (i + 1) * s₀ = 2 ^ i * s₀ + 2 ^ i * s₀ := by
      rw [pow_succ]
      ring
    have hcard :
        (Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀)).card =
          2 ^ i * s₀ := by
      rw [Nat.card_Ico, htop]
      omega
    simp only [Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hp : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
    field_simp [hs0, hp] <;> ring
  unfold scaleAvg
  simp_rw [hblock]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn0]

private lemma scales_real_sum_sq_le
    {ι : Type*} (t : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ t, a i) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, (a i) ^ 2 := by
  classical
  have hpair (i : ι) :
      (∑ j ∈ t, (a i - a j) ^ 2) =
        (t.card : ℝ) * (a i) ^ 2 -
          2 * a i * (∑ j ∈ t, a j) + ∑ j ∈ t, (a j) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have htotal :
      (∑ i ∈ t, ∑ j ∈ t, (a i - a j) ^ 2) =
        2 * ((t.card : ℝ) * (∑ i ∈ t, (a i) ^ 2) -
          (∑ i ∈ t, a i) ^ 2) := by
    simp_rw [hpair]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  have hnonneg : 0 ≤ ∑ i ∈ t, ∑ j ∈ t, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [htotal] at hnonneg
  nlinarith

private lemma scales_complex_sum_sq_le
    {ι : Type*} (t : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ t, a i‖ ^ 2 ≤
      (t.card : ℝ) * ∑ i ∈ t, ‖a i‖ ^ 2 := by
  classical
  have htriangle : ‖∑ i ∈ t, a i‖ ≤ ∑ i ∈ t, ‖a i‖ :=
    norm_sum_le _ _
  have hsum : 0 ≤ ∑ i ∈ t, ‖a i‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hsquare : ‖∑ i ∈ t, a i‖ ^ 2 ≤ (∑ i ∈ t, ‖a i‖) ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr htriangle)
      (add_nonneg hsum (norm_nonneg (∑ i ∈ t, a i)))
    nlinarith
  exact hsquare.trans (scales_real_sum_sq_le t (fun i => ‖a i‖))

private lemma scales_ip_sum
    {ι : Type*} (t : Finset ι) (χ : Fin 2 → ℂ)
    (v : ι → Fin 2 → ℂ) :
    ip χ (∑ j ∈ t, v j) = ∑ j ∈ t, ip χ (v j) := by
  classical
  simp only [ip, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma scales_sq2_sum
    {ι : Type*} (t : Finset ι) (v : ι → Fin 2 → ℂ) :
    sq2 (∑ j ∈ t, v j) ≤
      (t.card : ℝ) * ∑ j ∈ t, sq2 (v j) := by
  classical
  unfold sq2
  calc
    (∑ i, ‖(∑ j ∈ t, v j) i‖ ^ 2) ≤
        ∑ i, (t.card : ℝ) * ∑ j ∈ t, ‖v j i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [Finset.sum_apply] using
        scales_complex_sum_sq_le t (fun j => v j i)
    _ = (t.card : ℝ) * ∑ j ∈ t, ∑ i, ‖v j i‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]

private lemma scales_formA_sum
    {ι : Type*} (t : Finset ι) (χ : Fin 2 → ℂ)
    (v : ι → Fin 2 → ℂ) :
    formA χ (∑ j ∈ t, v j) ≤
      (t.card : ℝ) * ∑ j ∈ t, formA χ (v j) := by
  classical
  have hsq := scales_sq2_sum t v
  have hip := scales_complex_sum_sq_le t (fun j => ip χ (v j))
  rw [← scales_ip_sum t χ v] at hip
  calc
    formA χ (∑ j ∈ t, v j) ≤
        alpha0 * ((t.card : ℝ) * ∑ j ∈ t, sq2 (v j)) +
          theta0 * ((t.card : ℝ) * ∑ j ∈ t, ‖ip χ (v j)‖ ^ 2) := by
      unfold formA
      exact add_le_add
        (mul_le_mul_of_nonneg_left hsq (by norm_num [alpha0]))
        (mul_le_mul_of_nonneg_left hip (by norm_num [theta0]))
    _ = (t.card : ℝ) * ∑ j ∈ t, formA χ (v j) := by
      simp only [formA, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

private lemma scales_telescope
    (F : ZMod L → Fin 2 → ℂ) (n : ZMod L) (s : ℕ) :
    F (n + s) - F n =
      ∑ m ∈ Finset.range s, (F (n + m + 1) - F (n + m)) := by
  induction s with
  | zero =>
      simp
  | succ s ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [Nat.cast_succ, add_assoc]
      abel

private lemma scales_formA_lower (χ v : Fin 2 → ℂ) :
    alpha0 * sq2 v ≤ formA χ v := by
  unfold formA
  exact le_add_of_nonneg_right
    (mul_nonneg (by norm_num [theta0]) (sq_nonneg _))

private lemma scales_complex_norm_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq, pow_two]

private lemma scales_sq2_eq_re_ip (v : Fin 2 → ℂ) :
    sq2 v = (ip v v).re := by
  simp [sq2, ip, dotProduct, Fin.sum_univ_two, scales_complex_norm_sq,
    Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 800000 in
private lemma scales_lagrange (u v : Fin 2 → ℂ) :
    ‖ip u v‖ ^ 2 + ‖u 0 * v 1 - u 1 * v 0‖ ^ 2 =
      sq2 u * sq2 v := by
  simp [sq2, ip, dotProduct, Fin.sum_univ_two, scales_complex_norm_sq,
    Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 800000 in
private lemma scales_ip_cauchy (u v : Fin 2 → ℂ) :
    ‖ip u v‖ ^ 2 ≤ sq2 u * sq2 v := by
  have hid :
      ‖ip u v‖ ^ 2 + ‖u 0 * v 1 - u 1 * v 0‖ ^ 2 =
        sq2 u * sq2 v := by
    simp [sq2, ip, dotProduct, Fin.sum_univ_two, scales_complex_norm_sq,
      Complex.mul_re, Complex.mul_im] <;> ring
  nlinarith [sq_nonneg ‖u 0 * v 1 - u 1 * v 0‖]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma scales_projection_difference_sq
    (χ χ' v : Fin 2 → ℂ) :
    sq2 (fun i => χ i * ip χ v - χ' i * ip χ' v) =
      (sq2 χ * sq2 χ' - ‖ip χ χ'‖ ^ 2) * sq2 v +
        (sq2 χ - sq2 χ') *
          (‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2) := by
  simp [sq2, ip, dotProduct, Fin.sum_univ_two, scales_complex_norm_sq,
    Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 800000 in
private lemma scales_projection_difference_re
    (χ χ' v : Fin 2 → ℂ) :
    (ip v (fun i => χ i * ip χ v - χ' i * ip χ' v)).re =
      ‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2 := by
  simp [ip, dotProduct, Fin.sum_univ_two, scales_complex_norm_sq,
    Complex.mul_re, Complex.mul_im] <;> ring

private lemma scales_projection_angle_estimate
    (χ χ' v : Fin 2 → ℂ) (t : ℝ)
    (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1)
    (ht : 0 ≤ t) (htpi : t ≤ Real.pi / 2)
    (hangle : ‖ip χ χ'‖ = Real.cos t) :
    |‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2| ≤ 2 * t * sq2 v := by
  have hχsq : sq2 χ = 1 := by
    simpa [hχ] using scales_sq2_eq_re_ip χ
  have hχ'sq : sq2 χ' = 1 := by
    simpa [hχ'] using scales_sq2_eq_re_ip χ'
  let D : Fin 2 → ℂ :=
    fun i => χ i * ip χ v - χ' i * ip χ' v
  have htrig : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hD : sq2 D = Real.sin t ^ 2 * sq2 v := by
    simpa only [D, hχsq, hχ'sq, hangle, one_mul, sub_self,
      zero_mul, add_zero, htrig] using
        scales_projection_difference_sq χ χ' v
  have hre :
      (ip v D).re = ‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2 :=
    scales_projection_difference_re χ χ' v
  have hcs :
      (‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2) ^ 2 ≤
        sq2 v * sq2 D := by
    calc
      (‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2) ^ 2 = (ip v D).re ^ 2 := by
        rw [hre]
      _ ≤ ‖ip v D‖ ^ 2 := by
        rw [scales_complex_norm_sq]
        exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ sq2 v * sq2 D := scales_ip_cauchy v D
  have hsquare :
      |‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2| ^ 2 ≤
        (|Real.sin t| * sq2 v) ^ 2 := by
    rw [sq_abs, mul_pow, sq_abs]
    rw [hD] at hcs
    nlinarith only [hcs]
  have hNv := scales_sq2_nonneg v
  have hroot :
      |‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2| ≤
        |Real.sin t| * sq2 v :=
    (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hNv)).mp hsquare
  have hsin : |Real.sin t| ≤ t := by
    simpa only [abs_of_nonneg ht] using
      (show |Real.sin t| ≤ |t| from Real.abs_sin_le_abs)
  calc
    |‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2| ≤
        |Real.sin t| * sq2 v := hroot
    _ ≤ t * sq2 v := mul_le_mul_of_nonneg_right hsin hNv
    _ ≤ 2 * t * sq2 v := by
      nlinarith [mul_nonneg ht hNv]

private lemma scales_formA_bond_difference
    (χ χ' v : Fin 2 → ℂ) (t : ℝ)
    (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1)
    (ht : 0 ≤ t) (htpi : t ≤ Real.pi / 2)
    (hangle : ‖ip χ χ'‖ = Real.cos t) :
    |formA χ v - formA χ' v| ≤ 2 * theta0 * t * sq2 v := by
  have hθ : 0 ≤ theta0 := by norm_num [theta0]
  have hp := scales_projection_angle_estimate χ χ' v t hχ hχ' ht htpi hangle
  have heq :
      formA χ v - formA χ' v =
        theta0 * (‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2) := by
    unfold formA
    ring
  rw [heq, abs_mul, abs_of_nonneg hθ]
  calc
    theta0 * |‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2| ≤
        theta0 * (2 * t * sq2 v) :=
      mul_le_mul_of_nonneg_left hp hθ
    _ = 2 * theta0 * t * sq2 v := by ring

private lemma accumulatedAngle_mono
    (ϑ : ZMod L → ℝ) (hϑ : ∀ n, 0 ≤ ϑ n)
    (n : ZMod L) {s t : ℕ} (hst : s ≤ t) :
    accumulatedAngle ϑ n s ≤ accumulatedAngle ϑ n t := by
  unfold accumulatedAngle
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hm) hst)
  · intro m hm hms
    exact hϑ _

private lemma scales_formA_chain_difference
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (n : ZMod L) (s : ℕ) (v : Fin 2 → ℂ) :
    |formA (χ n) v - formA (χ (n + s)) v| ≤
      2 * theta0 * accumulatedAngle ϑ n s * sq2 v := by
  induction s with
  | zero =>
      simp [accumulatedAngle]
  | succ s ih =>
      have hb := scales_formA_bond_difference
        (χ (n + s)) (χ (n + s + 1)) v (ϑ (n + s))
        (hχ _) (hχ _) (hϑ _).1 (hϑ _).2.1 (hϑ _).2.2
      have hb' :
          |formA (χ (n + s)) v -
              formA (χ (n + ((s + 1 : ℕ) : ZMod L))) v| ≤
            2 * theta0 * ϑ (n + s) * sq2 v := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hb
      calc
        |formA (χ n) v -
            formA (χ (n + ((s + 1 : ℕ) : ZMod L))) v| ≤
            |formA (χ n) v - formA (χ (n + s)) v| +
              |formA (χ (n + s)) v -
                formA (χ (n + ((s + 1 : ℕ) : ZMod L))) v| :=
          abs_sub_le _ _ _
        _ ≤ 2 * theta0 * accumulatedAngle ϑ n s * sq2 v +
            2 * theta0 * ϑ (n + s) * sq2 v :=
          add_le_add ih hb'
        _ = 2 * theta0 * accumulatedAngle ϑ n (s + 1) * sq2 v := by
          simp only [accumulatedAngle, Finset.sum_range_succ]
          ring

private lemma scales_formA_endpoint_compare
    (δ : ℝ) (hδ : 0 < δ)
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (n : ZMod L) (s m : ℕ) (hm : m ≤ s)
    (hw : accumulatedAngle ϑ n s ≤ δ) (v : Fin 2 → ℂ) :
    formA (χ n) v + formA (χ (n + s)) v ≤
      2 * (1 + 2 * δ) * formA (χ (n + m)) v := by
  have hcoeff : 0 ≤ 2 * theta0 * sq2 v :=
    mul_nonneg (by norm_num [theta0]) (scales_sq2_nonneg v)
  have hbound (k : ℕ) (hk : k ≤ s) :
      |formA (χ n) v - formA (χ (n + k)) v| ≤
        2 * theta0 * δ * sq2 v := by
    have hc := scales_formA_chain_difference χ ϑ hχ hϑ n k v
    have ha : accumulatedAngle ϑ n k ≤ δ :=
      (accumulatedAngle_mono ϑ (fun j => (hϑ j).1) n hk).trans hw
    have hmul := mul_le_mul_of_nonneg_left ha hcoeff
    nlinarith
  have hstart :
      formA (χ n) v - formA (χ (n + m)) v ≤
        2 * theta0 * δ * sq2 v :=
    (le_abs_self _).trans (hbound m hm)
  have hend :
      -(formA (χ n) v - formA (χ (n + s)) v) ≤
        2 * theta0 * δ * sq2 v :=
    (neg_le_abs _).trans (hbound s (le_refl s))
  have he := mul_le_mul_of_nonneg_left
    (scales_formA_lower (χ (n + m)) v) (le_of_lt hδ)
  have hq : 0 ≤ δ * sq2 v :=
    mul_nonneg (le_of_lt hδ) (scales_sq2_nonneg v)
  have hcmp :
      6 * theta0 * δ * sq2 v ≤
        4 * δ * formA (χ (n + m)) v := by
    dsimp [alpha0, theta0] at he ⊢
    nlinarith
  nlinarith

private lemma weak_interval_estimate
    (δ : ℝ) (hδ : 0 < δ)
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (n : ZMod L) (s : ℕ) (hs : 1 ≤ s)
    (hw : accumulatedAngle ϑ n s ≤ δ) :
    formA (χ n) (F (n + s) - F n) +
        formA (χ (n + s)) (F (n + s) - F n) ≤
      2 * (s : ℝ) * (1 + 2 * δ) *
        ∑ m ∈ Finset.range s,
          formA (χ (n + m)) (F (n + m + 1) - F (n + m)) := by
  classical
  let v : ℕ → Fin 2 → ℂ :=
    fun m => F (n + m + 1) - F (n + m)
  have htel : F (n + s) - F n = ∑ m ∈ Finset.range s, v m :=
    scales_telescope F n s
  calc
    formA (χ n) (F (n + s) - F n) +
        formA (χ (n + s)) (F (n + s) - F n) ≤
        (s : ℝ) * (∑ m ∈ Finset.range s, formA (χ n) (v m)) +
          (s : ℝ) * (∑ m ∈ Finset.range s, formA (χ (n + s)) (v m)) := by
      simpa only [htel, Finset.card_range] using
        add_le_add
          (scales_formA_sum (Finset.range s) (χ n) v)
          (scales_formA_sum (Finset.range s) (χ (n + s)) v)
    _ = (s : ℝ) *
        ∑ m ∈ Finset.range s,
          (formA (χ n) (v m) + formA (χ (n + s)) (v m)) := by
      rw [Finset.sum_add_distrib, mul_add]
    _ ≤ (s : ℝ) *
        ∑ m ∈ Finset.range s,
          2 * (1 + 2 * δ) * formA (χ (n + m)) (v m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro m hm
      exact scales_formA_endpoint_compare δ hδ χ ϑ hχ hϑ n s m
        (Nat.le_of_lt (Finset.mem_range.mp hm)) hw (v m)
    _ = 2 * (s : ℝ) * (1 + 2 * δ) *
        ∑ m ∈ Finset.range s, formA (χ (n + m)) (v m) := by
      rw [← Finset.mul_sum]
      ring

private lemma weak_pairs_estimate
    (δ : ℝ) (hδ : 0 < δ)
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (s : ℕ) :
    weakQ δ χ ϑ (lineF χ h) s ≤ (1 + 2 * δ) * lineX χ h := by
  classical
  by_cases hs : s = 0
  · subst s
    rw [weakQ_zero]
    exact mul_nonneg (by linarith) (scales_lineX_nonneg χ h)
  have hspos : 1 ≤ s := by omega
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  let a : ZMod L → ℝ :=
    fun n => formA (χ n) (lineF χ h (n + 1) - lineF χ h n)
  have ha (n : ZMod L) : 0 ≤ a n := scales_formA_nonneg _ _
  have hlocal (n : ZMod L) :
      (if accumulatedAngle ϑ n s ≤ δ then
        formA (χ n) (lineF χ h (n + s) - lineF χ h n) +
          formA (χ (n + s)) (lineF χ h (n + s) - lineF χ h n)
       else 0) ≤
        2 * (s : ℝ) * (1 + 2 * δ) *
          ∑ m ∈ Finset.range s, a (n + m) := by
    by_cases hw : accumulatedAngle ϑ n s ≤ δ
    · simpa only [if_pos hw, a] using
        weak_interval_estimate δ hδ χ ϑ (lineF χ h) hχ hϑ n s hspos hw
    · rw [if_neg hw]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun m _ => ha _)
  calc
    weakQ δ χ ϑ (lineF χ h) s ≤
        1 / (2 * (s : ℝ) ^ 2) *
          ∑ n : ZMod L,
            (2 * (s : ℝ) * (1 + 2 * δ) *
              ∑ m ∈ Finset.range s, a (n + m)) := by
      unfold weakQ
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun n _ => hlocal n) (by positivity)
    _ = 1 / (2 * (s : ℝ) ^ 2) *
        (2 * (s : ℝ) * (1 + 2 * δ) *
          ((s : ℝ) * lineX χ h)) := by
      rw [← Finset.mul_sum, scales_sum_window] <;> rfl
    _ = (1 + 2 * δ) * lineX χ h := by
      field_simp [hsR] <;> ring

private lemma scales_formA_upper
    (χ v : Fin 2 → ℂ) (hχ : ip χ χ = 1) :
    formA χ v ≤ sq2 v := by
  have hχsq : sq2 χ = 1 := by
    simpa [hχ] using scales_sq2_eq_re_ip χ
  have hip := scales_ip_cauchy χ v
  have hθ : 0 ≤ theta0 := by norm_num [theta0]
  rw [hχsq, one_mul] at hip
  calc
    formA χ v ≤ alpha0 * sq2 v + theta0 * sq2 v := by
      unfold formA
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hip hθ)
    _ = sq2 v := by
      norm_num [alpha0, theta0] <;> ring

private lemma scales_sq2_lineF
    (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1) (n : ZMod L) :
    sq2 (lineF χ h n) = ‖h n‖ ^ 2 := by
  have hχsq : sq2 (χ n) = 1 := by
    simpa [hχ n] using scales_sq2_eq_re_ip (χ n)
  calc
    sq2 (lineF χ h n) = sq2 (χ n) * ‖h n‖ ^ 2 := by
      simp only [sq2, lineF, norm_mul, mul_pow, Finset.sum_mul]
    _ = ‖h n‖ ^ 2 := by rw [hχsq, one_mul]

set_option maxHeartbeats 800000 in
private lemma scales_sq2_sub_eq (v w : Fin 2 → ℂ) :
    sq2 (v - w) = sq2 v + sq2 w - 2 * (ip v w).re := by
  simp [sq2, ip, dotProduct, Fin.sum_univ_two, scales_complex_norm_sq,
    Complex.mul_re, Complex.mul_im] <;> ring

private lemma scales_amplitude_step
    (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1) (n : ZMod L) :
    |‖h (n + 1)‖ - ‖h n‖| ≤
      Real.sqrt (sq2 (lineF χ h (n + 1) - lineF χ h n)) := by
  have hcs := scales_ip_cauchy (lineF χ h (n + 1)) (lineF χ h n)
  rw [scales_sq2_lineF χ h hχ (n + 1),
    scales_sq2_lineF χ h hχ n] at hcs
  have hre :
      (ip (lineF χ h (n + 1)) (lineF χ h n)).re ≤
        ‖h (n + 1)‖ * ‖h n‖ := by
    have hsq :
        |(ip (lineF χ h (n + 1)) (lineF χ h n)).re| ^ 2 ≤
          (‖h (n + 1)‖ * ‖h n‖) ^ 2 := by
      rw [sq_abs, mul_pow]
      calc
        (ip (lineF χ h (n + 1)) (lineF χ h n)).re ^ 2 ≤
            ‖ip (lineF χ h (n + 1)) (lineF χ h n)‖ ^ 2 := by
          rw [scales_complex_norm_sq]
          exact le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ ‖h (n + 1)‖ ^ 2 * ‖h n‖ ^ 2 := hcs
    exact (le_abs_self _).trans
      ((sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq)
  have hdiff :
      (‖h (n + 1)‖ - ‖h n‖) ^ 2 ≤
        sq2 (lineF χ h (n + 1) - lineF χ h n) := by
    rw [scales_sq2_sub_eq, scales_sq2_lineF χ h hχ (n + 1),
      scales_sq2_lineF χ h hχ n]
    nlinarith only [hre]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (scales_sq2_nonneg _)]
  exact hdiff

private lemma scales_angle_step
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (h : ZMod L → ℂ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (n : ZMod L) :
    ϑ n * ‖h (n + 1)‖ ≤
      (Real.pi / 2) *
        Real.sqrt (sq2 (lineF χ h (n + 1) - lineF χ h n)) := by
  let v : Fin 2 → ℂ := lineF χ h (n + 1) - lineF χ h n
  let d : ℂ :=
    χ n 0 * χ (n + 1) 1 - χ n 1 * χ (n + 1) 0
  have hχsq (m : ZMod L) : sq2 (χ m) = 1 := by
    simpa [hχ m] using scales_sq2_eq_re_ip (χ m)
  have hlag := scales_lagrange (χ n) (χ (n + 1))
  rw [hχsq n, hχsq (n + 1), one_mul, (hϑ n).2.2] at hlag
  have hd : ‖d‖ ^ 2 = Real.sin (ϑ n) ^ 2 := by
    dsimp only [d]
    nlinarith [Real.sin_sq_add_cos_sq (ϑ n)]
  have hdet :
      χ n 0 * v 1 - χ n 1 * v 0 = d * h (n + 1) := by
    change
      χ n 0 * (χ (n + 1) 1 * h (n + 1) - χ n 1 * h n) -
          χ n 1 * (χ (n + 1) 0 * h (n + 1) - χ n 0 * h n) =
        (χ n 0 * χ (n + 1) 1 - χ n 1 * χ (n + 1) 0) * h (n + 1)
    ring
  have hlagv := scales_lagrange (χ n) v
  rw [hχsq n, one_mul, hdet, norm_mul, mul_pow, hd] at hlagv
  have hproj :
      (Real.sin (ϑ n) * ‖h (n + 1)‖) ^ 2 ≤ sq2 v := by
    rw [mul_pow]
    nlinarith only [hlagv, sq_nonneg ‖ip (χ n) v‖]
  have habs :
      |Real.sin (ϑ n) * ‖h (n + 1)‖| ≤ Real.sqrt (sq2 v) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (scales_sq2_nonneg _)]
    exact hproj
  have hsin :
      Real.sin (ϑ n) * ‖h (n + 1)‖ ≤ Real.sqrt (sq2 v) :=
    (le_abs_self _).trans habs
  have hsmall := mul_le_mul_of_nonneg_right
    (Real.mul_le_sin (hϑ n).1 (hϑ n).2.1)
    (norm_nonneg (h (n + 1)))
  have hbound :
      (2 / Real.pi) * ϑ n * ‖h (n + 1)‖ ≤ Real.sqrt (sq2 v) :=
    hsmall.trans hsin
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have heq :
      ϑ n * ‖h (n + 1)‖ =
        (Real.pi / 2) * ((2 / Real.pi) * ϑ n * ‖h (n + 1)‖) := by
    field_simp [hpi] <;> ring
  calc
    ϑ n * ‖h (n + 1)‖ =
        (Real.pi / 2) * ((2 / Real.pi) * ϑ n * ‖h (n + 1)‖) := heq
    _ ≤ (Real.pi / 2) * Real.sqrt (sq2 v) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)

private lemma scales_sq2_sub_le (v w : Fin 2 → ℂ) :
    sq2 (v - w) ≤ 2 * sq2 v + 2 * sq2 w := by
  unfold sq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  change ‖v i - w i‖ ^ 2 ≤ 2 * ‖v i‖ ^ 2 + 2 * ‖w i‖ ^ 2
  have hnorm := norm_sub_le (v i) (w i)
  have hsquare : ‖v i - w i‖ ^ 2 ≤ (‖v i‖ + ‖w i‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
      hnorm
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

private def strongMass
    (δ : ℝ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ) (s : ℕ) : ℝ := by
  classical
  exact 2 / (s : ℝ) ^ 2 *
    ∑ n : ZMod L,
      if accumulatedAngle ϑ n s ≤ δ then 0
      else ‖h n‖ ^ 2 + ‖h (n + s)‖ ^ 2

private lemma strong_pairs_pointwise
    (δ : ℝ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (h : ZMod L → ℂ) (hχ : ∀ n, ip (χ n) (χ n) = 1) (s : ℕ) :
    strongQ δ χ ϑ (lineF χ h) s ≤ strongMass δ ϑ h s := by
  classical
  have hpoint (n : ZMod L) :
      formA (χ n) (lineF χ h (n + s) - lineF χ h n) +
          formA (χ (n + s)) (lineF χ h (n + s) - lineF χ h n) ≤
        4 * (‖h n‖ ^ 2 + ‖h (n + s)‖ ^ 2) := by
    have ha := scales_formA_upper (χ n)
      (lineF χ h (n + s) - lineF χ h n) (hχ n)
    have hb := scales_formA_upper (χ (n + s))
      (lineF χ h (n + s) - lineF χ h n) (hχ (n + s))
    have hc := scales_sq2_sub_le (lineF χ h (n + s)) (lineF χ h n)
    rw [scales_sq2_lineF χ h hχ (n + s), scales_sq2_lineF χ h hχ n] at hc
    nlinarith
  have hsum :
      (∑ n : ZMod L,
        if accumulatedAngle ϑ n s ≤ δ then 0
        else
          formA (χ n) (lineF χ h (n + s) - lineF χ h n) +
            formA (χ (n + s)) (lineF χ h (n + s) - lineF χ h n)) ≤
        ∑ n : ZMod L,
          4 * (if accumulatedAngle ϑ n s ≤ δ then 0
            else ‖h n‖ ^ 2 + ‖h (n + s)‖ ^ 2) := by
    apply Finset.sum_le_sum
    intro n hn
    by_cases hw : accumulatedAngle ϑ n s ≤ δ
    · simp [hw]
    · simpa only [if_neg hw] using hpoint n
  have hcoeff :
      (1 / (2 * (s : ℝ) ^ 2)) * 4 = 2 / (s : ℝ) ^ 2 := by
    by_cases hs : (s : ℝ) = 0
    · simp [hs]
    · field_simp [hs] <;> ring
  unfold strongQ strongMass
  calc
    _ ≤ 1 / (2 * (s : ℝ) ^ 2) *
        ∑ n : ZMod L,
          4 * (if accumulatedAngle ϑ n s ≤ δ then 0
            else ‖h n‖ ^ 2 + ‖h (n + s)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum, ← mul_assoc, hcoeff]

private lemma scales_path_amplitude_bounds
    (a u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hstep : ∀ i, |a (i + 1) - a i| ≤ u i)
    (t p : ℕ) (hp : p ≤ t) :
    a p ≤ a 0 + ∑ i ∈ Finset.range t, u i ∧
      a 0 ≤ a p + ∑ i ∈ Finset.range t, u i := by
  have hprefix (q : ℕ) :
      |a q - a 0| ≤ ∑ i ∈ Finset.range q, u i := by
    induction q with
    | zero =>
        simp
    | succ q ih =>
        calc
          |a (q + 1) - a 0| ≤
              |a (q + 1) - a q| + |a q - a 0| :=
            abs_sub_le _ _ _
          _ ≤ u q + ∑ i ∈ Finset.range q, u i :=
            add_le_add (hstep q) ih
          _ = ∑ i ∈ Finset.range (q + 1), u i := by
            rw [Finset.sum_range_succ]
            ring
  have hmono :
      (∑ i ∈ Finset.range p, u i) ≤
        ∑ i ∈ Finset.range t, u i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hi) hp)
    · intro i hi hnot
      exact hu i
  have hb := (hprefix p).trans hmono
  constructor
  · have h := (le_abs_self (a p - a 0)).trans hb
    linarith
  · have h := (neg_le_abs (a p - a 0)).trans hb
    linarith

private lemma scales_weighted_path_amplitude
    (δ : ℝ) (hδ : 0 < δ) (t p : ℕ) (hp : p ≤ t)
    (a w u : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (hstep : ∀ i, |a (i + 1) - a i| ≤ u i)
    (hangle : ∀ i, w i * a (i + 1) ≤ (Real.pi / 2) * u i)
    (hstrong : δ < ∑ i ∈ Finset.range t, w i) :
    a p ≤ (2 + Real.pi / (2 * δ)) *
      ∑ i ∈ Finset.range t, u i := by
  let U : ℝ := ∑ i ∈ Finset.range t, u i
  let W : ℝ := ∑ i ∈ Finset.range t, w i
  change a p ≤ (2 + Real.pi / (2 * δ)) * U
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => hu i
  have hosc (i : ℕ) (hi : i ∈ Finset.range t) :
      a p - 2 * U ≤ a (i + 1) := by
    have hp' := (scales_path_amplitude_bounds a u hu hstep t p hp).1
    have hi' := (scales_path_amplitude_bounds a u hu hstep t (i + 1)
      (by have h := Finset.mem_range.mp hi; omega)).2
    change a p ≤ a 0 + U at hp'
    change a 0 ≤ a (i + 1) + U at hi'
    linarith
  have hweighted :
      W * (a p - 2 * U) ≤ (Real.pi / 2) * U := by
    calc
      W * (a p - 2 * U) =
          ∑ i ∈ Finset.range t, w i * (a p - 2 * U) := by
        dsimp only [W]
        rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ Finset.range t, w i * a (i + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hosc i hi) (hw i)
      _ ≤ ∑ i ∈ Finset.range t, (Real.pi / 2) * u i :=
        Finset.sum_le_sum fun i _ => hangle i
      _ = (Real.pi / 2) * U := by
        rw [← Finset.mul_sum]
  have hK : 0 ≤ Real.pi / (2 * δ) := by positivity
  by_cases ha : a p ≤ 2 * U
  · calc
      a p ≤ 2 * U := ha
      _ ≤ (2 + Real.pi / (2 * δ)) * U := by
        nlinarith [mul_nonneg hK hU]
  · have hpos : 0 ≤ a p - 2 * U := by linarith
    have hW : δ ≤ W := le_of_lt hstrong
    have hd :=
      (mul_le_mul_of_nonneg_right hW hpos).trans hweighted
    have heq :
        δ * ((2 + Real.pi / (2 * δ)) * U) =
          2 * δ * U + (Real.pi / 2) * U := by
      field_simp [ne_of_gt hδ] <;> ring
    by_contra hnot
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hδ
    nlinarith only [hd, heq, hlt]

private lemma scales_centered_amplitude_bound
    (δ : ℝ) (hδ : 0 < δ)
    (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ) (u : ZMod L → ℝ)
    (hϑ : ∀ n, 0 ≤ ϑ n) (hu : ∀ n, 0 ≤ u n)
    (hstep : ∀ n, |‖h (n + 1)‖ - ‖h n‖| ≤ u n)
    (hangle : ∀ n, ϑ n * ‖h (n + 1)‖ ≤ (Real.pi / 2) * u n)
    (n : ZMod L) (r : ℕ)
    (hstrong : δ < accumulatedAngle ϑ (n - r) (2 * r)) :
    ‖h n‖ ≤ (2 + Real.pi / (2 * δ)) *
      ∑ i ∈ Finset.range (2 * r + 1), u (n - r + i) := by
  have hp := scales_weighted_path_amplitude δ hδ (2 * r) r (by omega)
    (fun i => ‖h (n - (r : ZMod L) + (i : ZMod L))‖)
    (fun i => ϑ (n - (r : ZMod L) + (i : ZMod L)))
    (fun i => u (n - (r : ZMod L) + (i : ZMod L)))
    (fun i => hϑ _) (fun i => hu _)
    (by
      intro i
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        hstep (n - (r : ZMod L) + (i : ZMod L)))
    (by
      intro i
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        hangle (n - (r : ZMod L) + (i : ZMod L)))
    (by simpa only [accumulatedAngle] using hstrong)
  have hp' :
      ‖h n‖ ≤ (2 + Real.pi / (2 * δ)) *
        ∑ i ∈ Finset.range (2 * r), u (n - r + i) := by
    simpa only [sub_add_cancel] using hp
  have hsum :
      (∑ i ∈ Finset.range (2 * r), u (n - r + i)) ≤
        ∑ i ∈ Finset.range (2 * r + 1), u (n - r + i) := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hu _)
  exact hp'.trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))

private lemma accumulatedAngle_nonneg
    (ϑ : ZMod L → ℝ) (hϑ : ∀ n, 0 ≤ ϑ n)
    (n : ZMod L) (s : ℕ) :
    0 ≤ accumulatedAngle ϑ n s := by
  unfold accumulatedAngle
  exact Finset.sum_nonneg fun i _ => hϑ _

private lemma accumulatedAngle_add
    (ϑ : ZMod L → ℝ) (n : ZMod L) (s t : ℕ) :
    accumulatedAngle ϑ n (s + t) =
      accumulatedAngle ϑ n s + accumulatedAngle ϑ (n + s) t := by
  unfold accumulatedAngle
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Nat.cast_add, add_assoc]

private lemma scales_avg_mono_on
    (n₀ s₀ : ℕ) (f g : ℕ → ℝ)
    (hfg : ∀ i ∈ Finset.range n₀,
      ∀ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), f s ≤ g s) :
    scaleAvg n₀ s₀ f ≤ scaleAvg n₀ s₀ g := by
  unfold scaleAvg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro s hs
  exact hfg i hi s hs

private lemma scales_avg_mul_left
    (n₀ s₀ : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun s => c * f s) = c * scaleAvg n₀ s₀ f := by
  have hblock (i : ℕ) :
      1 / ((2 : ℝ) ^ i * s₀) *
          (∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), c * f s) =
        c * (1 / ((2 : ℝ) ^ i * s₀) *
          ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), f s) := by
    rw [← Finset.mul_sum]
    ring
  unfold scaleAvg
  simp_rw [hblock]
  rw [← Finset.mul_sum]
  ring

private lemma scales_avg_sum
    {ι : Type*} (n₀ s₀ : ℕ) (t : Finset ι) (f : ι → ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun s => ∑ j ∈ t, f j s) =
      ∑ j ∈ t, scaleAvg n₀ s₀ (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp [scaleAvg]
  | @insert j t hj ih =>
      simp_rw [Finset.sum_insert hj]
      rw [scales_avg_add, ih]

private lemma scales_cutoff_bound
    (n₀ s₀ q : ℕ) (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀) (hq : 1 ≤ q) :
    scaleAvg n₀ s₀ (fun s => if q ≤ s then 1 / (s : ℝ) ^ 2 else 0) ≤
      (8 / (n₀ : ℝ)) * (1 / (q : ℝ) ^ 2) := by
  have hs : (0 : ℝ) < s₀ := by exact_mod_cast hs₀
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun i => min (16 / 3 / (q : ℝ) ^ 2) (4 / 3 / ((2 : ℝ) ^ i * s₀) ^ 2) := ⟨_, rfl⟩
  have hterm : ∀ i, 1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
      (if q ≤ s then 1 / (s : ℝ) ^ 2 else 0) ≤ G i - G (i + 1) := by
    intro i
    have hA2 : (2 : ℝ) ^ (i + 1) * s₀ = 2 * (2 ^ i * s₀) := by ring
    have hA : (0 : ℝ) < 2 ^ i * s₀ := by positivity
    simp only [hG]
    rw [hA2]
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 ^ i * s₀ := ⟨_, rfl⟩
    rw [← ha] at hA ⊢
    by_cases hc : (q : ℝ) < 2 * a
    · have h1 : ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), (if q ≤ s then 1 / (s : ℝ) ^ 2 else 0) ≤
          ∑ _s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), 1 / a ^ 2 := by
        refine Finset.sum_le_sum fun s hs' => ?_
        have h := Finset.mem_Ico.mp hs'
        have h2 : a ≤ s := by rw [ha]; exact_mod_cast h.1
        split_ifs
        · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hA.le h2 2)
        · positivity
      have h3 : ∑ _s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), 1 / a ^ 2 = a * (1 / a ^ 2) := by
        have hcard : 2 ^ (i + 1) * s₀ - 2 ^ i * s₀ = 2 ^ i * s₀ := by
          have : 2 ^ (i + 1) * s₀ = 2 ^ i * s₀ + 2 ^ i * s₀ := by ring
          omega
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hcard, ha]
        push_cast
        ring
      have h4 : 1 / a * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), (if q ≤ s then 1 / (s : ℝ) ^ 2 else 0) ≤
          1 / a ^ 2 := by
        refine (mul_le_mul_of_nonneg_left (h1.trans_eq h3) (by positivity)).trans_eq ?_
        field_simp
      have h9 : (q : ℝ) ^ 2 ≤ 4 * a ^ 2 := by nlinarith
      have h5 : min (16 / 3 / (q : ℝ) ^ 2) (4 / 3 / a ^ 2) = 4 / 3 / a ^ 2 := by
        refine min_eq_right ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h6 : min (16 / 3 / (q : ℝ) ^ 2) (4 / 3 / (2 * a) ^ 2) ≤ 4 / 3 / (2 * a) ^ 2 := min_le_right _ _
      have h7 : 4 / 3 / (2 * a) ^ 2 = 1 / 3 * (1 / a ^ 2) := by field_simp; norm_num
      have h8 : 4 / 3 / a ^ 2 = 4 / 3 * (1 / a ^ 2) := by ring
      rw [h5]
      linarith
    · have h1 : ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), (if q ≤ s then 1 / (s : ℝ) ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs' => if_neg fun hqs => hc ?_
        have h := (Finset.mem_Ico.mp hs').2
        have h2 : (s : ℝ) < 2 * a := by rw [ha, ← hA2]; exact_mod_cast h
        exact (Nat.cast_le.mpr hqs).trans_lt h2
      rw [h1, mul_zero, sub_nonneg]
      refine min_le_min_left _ ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hA.le (by linarith) 2)
  have h0 : G 0 ≤ 16 / 3 / (q : ℝ) ^ 2 := by rw [hG]; exact min_le_left _ _
  have h1 : 0 ≤ G n₀ := by rw [hG]; exact le_min (by positivity) (by positivity)
  unfold scaleAvg
  have h2 : ∑ i ∈ Finset.range n₀, 1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
      (if q ≤ s then 1 / (s : ℝ) ^ 2 else 0) ≤ G 0 - G n₀ := by
    rw [← Finset.sum_range_sub' G n₀]
    exact Finset.sum_le_sum fun i _ => hterm i
  have h3 : G 0 - G n₀ ≤ 8 * (1 / (q : ℝ) ^ 2) := by
    have h4 : 16 / 3 / (q : ℝ) ^ 2 = 16 / 3 * (1 / (q : ℝ) ^ 2) := by ring
    have h5 : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
    linarith
  calc _ ≤ 1 / (n₀ : ℝ) * (8 * (1 / (q : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = _ := by ring

private lemma scales_strong_radius_majorant
    (δ : ℝ) (hδ : 0 < δ)
    (L : ℕ) [NeZero L] (n₀ s₀ : ℕ)
    (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ)
    (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀)
    (hL : 2 ^ (n₀ + 2) * s₀ ≤ L)
    (hϑ : ∀ n, 0 ≤ ϑ n) :
    ∃ r : ZMod L → ℕ,
      (∀ n, 1 ≤ r n ∧ 2 * r n + 1 ≤ L) ∧
      scaleAvg n₀ s₀ (strongMass δ ϑ h) ≤
        (32 / (n₀ : ℝ)) *
          ∑ n : ZMod L,
            if δ < accumulatedAngle ϑ (n - r n) (2 * r n) then
              (‖h n‖ / (r n : ℝ)) ^ 2
            else 0 := by
  classical
  let R : ℕ := 2 ^ n₀ * s₀
  have hspos : 0 < s₀ := by omega
  have hRpos : 0 < R := by
    exact Nat.mul_pos (by positivity) hspos
  have hfour : 4 * R = 2 ^ (n₀ + 2) * s₀ := by
    dsimp only [R]
    rw [pow_add]
    norm_num <;> ring
  have hL4 : 4 * R ≤ L := by
    rw [hfour]
    exact hL
  let good (n : ZMod L) (q : ℕ) : Prop :=
    1 ≤ q ∧ q ≤ R ∧ δ < accumulatedAngle ϑ (n - q) (2 * q)
  let r (n : ZMod L) : ℕ :=
    if H : ∃ q, good n q then Nat.find H else 1
  have hselect (n : ZMod L) (q : ℕ) (hq : good n q) :
      good n (r n) ∧ r n ≤ q := by
    have H : ∃ q, good n q := ⟨q, hq⟩
    simpa only [r, dif_pos H] using
      (And.intro (Nat.find_spec H) (Nat.find_min' H hq))
  have hradius : ∀ n, 1 ≤ r n ∧ 2 * r n + 1 ≤ L := by
    intro n
    by_cases H : ∃ q, good n q
    · have hg : good n (r n) := by
        simpa only [r, dif_pos H] using Nat.find_spec H
      have hg1 : 1 ≤ r n := hg.1
      have hg2 : r n ≤ R := hg.2.1
      constructor
      · exact hg1
      · omega
    · have hr1 : r n = 1 := by
        simp only [r, dif_neg H]
      rw [hr1]
      constructor <;> omega
  refine ⟨r, hradius, ?_⟩
  let c (n : ZMod L) : ℝ :=
    if δ < accumulatedAngle ϑ (n - r n) (2 * r n) then ‖h n‖ ^ 2 else 0
  let k (q s : ℕ) : ℝ := if q ≤ s then 1 / (s : ℝ) ^ 2 else 0
  have hc (n : ZMod L) : 0 ≤ c n := by
    dsimp only [c]
    split_ifs <;> positivity
  have hk (q s : ℕ) : 0 ≤ k q s := by
    dsimp only [k]
    split_ifs <;> positivity
  have hmass (s : ℕ) (hs1 : 1 ≤ s) (hsR : s ≤ R) :
      strongMass δ ϑ h s ≤
        4 * ∑ n : ZMod L, c n * k (r n) s := by
    have hpoint (n : ZMod L) :
        (2 / (s : ℝ) ^ 2) *
            (if accumulatedAngle ϑ n s ≤ δ then 0
             else ‖h n‖ ^ 2 + ‖h (n + s)‖ ^ 2) ≤
          2 * (c n * k (r n) s + c (n + s) * k (r (n + s)) s) := by
      by_cases hw : accumulatedAngle ϑ n s ≤ δ
      · rw [if_pos hw, mul_zero]
        exact mul_nonneg (by norm_num)
          (add_nonneg (mul_nonneg (hc n) (hk _ _))
            (mul_nonneg (hc (n + s)) (hk _ _)))
      · have hstrong : δ < accumulatedAngle ϑ n s := lt_of_not_ge hw
        have hleft : δ < accumulatedAngle ϑ (n - s) (2 * s) := by
          apply lt_of_lt_of_le hstrong
          rw [two_mul, accumulatedAngle_add, sub_add_cancel]
          exact le_add_of_nonneg_left
            (accumulatedAngle_nonneg ϑ hϑ (n - s) s)
        have hright :
            δ < accumulatedAngle ϑ (n + s - s) (2 * s) := by
          have hm := accumulatedAngle_mono ϑ hϑ n
            (show s ≤ 2 * s by omega)
          simpa using lt_of_lt_of_le hstrong hm
        obtain ⟨hg0, hr0⟩ := hselect n s ⟨hs1, hsR, hleft⟩
        obtain ⟨hg1, hr1⟩ := hselect (n + s) s ⟨hs1, hsR, hright⟩
        have hc0 : c n = ‖h n‖ ^ 2 := by
          dsimp only [c]
          rw [if_pos hg0.2.2]
        have hc1 : c (n + s) = ‖h (n + s)‖ ^ 2 := by
          dsimp only [c]
          rw [if_pos hg1.2.2]
        simp only [if_neg hw, hc0, hc1, k, if_pos hr0, if_pos hr1]
        exact le_of_eq (by ring)
    calc
      strongMass δ ϑ h s =
          ∑ n : ZMod L, (2 / (s : ℝ) ^ 2) *
            (if accumulatedAngle ϑ n s ≤ δ then 0
             else ‖h n‖ ^ 2 + ‖h (n + s)‖ ^ 2) := by
        unfold strongMass
        rw [Finset.mul_sum]
      _ ≤ ∑ n : ZMod L,
          2 * (c n * k (r n) s + c (n + s) * k (r (n + s)) s) :=
        Finset.sum_le_sum fun n _ => hpoint n
      _ = 2 * ((∑ n : ZMod L, c n * k (r n) s) +
          ∑ n : ZMod L, c (n + s) * k (r (n + s)) s) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 4 * ∑ n : ZMod L, c n * k (r n) s := by
        rw [scales_sum_shift (fun n : ZMod L => c n * k (r n) s)
          (s : ZMod L)]
        ring
  have havg :
      scaleAvg n₀ s₀ (strongMass δ ϑ h) ≤
        scaleAvg n₀ s₀ (fun s => 4 * ∑ n : ZMod L, c n * k (r n) s) := by
    apply scales_avg_mono_on
    intro i hi s hs
    have hsmem := Finset.mem_Ico.mp hs
    have hi' : i + 1 ≤ n₀ := by
      have himem := Finset.mem_range.mp hi
      omega
    have hpow : (2 : ℕ) ^ (i + 1) ≤ 2 ^ n₀ := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi'
      have hdpos : 1 ≤ (2 : ℕ) ^ d := Nat.one_le_two_pow
      rw [hd, pow_add (2 : ℕ) (i + 1) d]
      simpa only [mul_one] using
        Nat.mul_le_mul_left (2 ^ (i + 1)) hdpos
    have htop : 2 ^ (i + 1) * s₀ ≤ R :=
      Nat.mul_le_mul_right s₀ hpow
    have hstartpos : 0 < 2 ^ i * s₀ :=
      Nat.mul_pos (by positivity) hspos
    apply hmass s
    · omega
    · exact (le_of_lt hsmem.2).trans htop
  have hsumid :
      (∑ n : ZMod L, c n * (1 / (r n : ℝ) ^ 2)) =
        ∑ n : ZMod L,
          if δ < accumulatedAngle ϑ (n - r n) (2 * r n) then
            (‖h n‖ / (r n : ℝ)) ^ 2
          else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnstrong : δ < accumulatedAngle ϑ (n - r n) (2 * r n)
    · simp [c, hnstrong, div_pow, div_eq_mul_inv]
      try ring
    · simp [c, hnstrong]
  calc
    scaleAvg n₀ s₀ (strongMass δ ϑ h) ≤
        scaleAvg n₀ s₀ (fun s => 4 * ∑ n : ZMod L, c n * k (r n) s) :=
      havg
    _ = 4 * ∑ n : ZMod L, c n *
        scaleAvg n₀ s₀ (fun s => k (r n) s) := by
      rw [scales_avg_mul_left, scales_avg_sum]
      simp_rw [scales_avg_mul_left]
    _ ≤ 4 * ∑ n : ZMod L,
        c n * ((8 / (n₀ : ℝ)) * (1 / (r n : ℝ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (hc n)
      simpa only [k] using
        scales_cutoff_bound n₀ s₀ (r n) hn₀ hs₀ (hradius n).1
    _ = (32 / (n₀ : ℝ)) *
        ∑ n : ZMod L, c n * (1 / (r n : ℝ) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = _ := by rw [hsumid]

private lemma scales_strong_mass_majorant
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ Bδ : ℝ, 0 < Bδ ∧
      ∀ (L : ℕ) [NeZero L] (n₀ s₀ : ℕ)
        (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ) (u : ZMod L → ℝ),
        1 ≤ n₀ → 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L →
        (∀ n, 0 ≤ ϑ n) →
        (∀ n, 0 ≤ u n) →
        (∀ n, |‖h (n + 1)‖ - ‖h n‖| ≤ u n) →
        (∀ n, ϑ n * ‖h (n + 1)‖ ≤ (Real.pi / 2) * u n) →
        ∃ r : ZMod L → ℕ,
          (∀ n, 1 ≤ r n ∧ 2 * r n + 1 ≤ L) ∧
          scaleAvg n₀ s₀ (strongMass δ ϑ h) ≤
            (Bδ / n₀) *
              ∑ n : ZMod L,
                (1 / (r n : ℝ) *
                  ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) ^ 2 := by
  classical
  let K : ℝ := 2 + Real.pi / (2 * δ)
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨32 * K ^ 2, by positivity, ?_⟩
  intro L instL n₀ s₀ ϑ h u hn₀ hs₀ hL hϑ hu hstep hangle
  obtain ⟨r, hr, hbound⟩ :=
    scales_strong_radius_majorant δ hδ L n₀ s₀ ϑ h hn₀ hs₀ hL hϑ
  refine ⟨r, hr, ?_⟩
  have hlocal (n : ZMod L) :
      (if δ < accumulatedAngle ϑ (n - r n) (2 * r n) then
        (‖h n‖ / (r n : ℝ)) ^ 2 else 0) ≤
      K ^ 2 *
        (1 / (r n : ℝ) *
          ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) ^ 2 := by
    by_cases hn : δ < accumulatedAngle ϑ (n - r n) (2 * r n)
    · rw [if_pos hn]
      have hpoint :=
        scales_centered_amplitude_bound δ hδ ϑ h u
          hϑ hu hstep hangle n (r n) hn
      have hV :
          0 ≤ ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i) :=
        Finset.sum_nonneg fun i _ => hu _
      have hM :
          0 ≤ 1 / (r n : ℝ) *
            ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i) :=
        mul_nonneg (by positivity) hV
      have hscale :
          ‖h n‖ / (r n : ℝ) ≤
            K * (1 / (r n : ℝ) *
              ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) := by
        calc
          ‖h n‖ / (r n : ℝ) = (1 / (r n : ℝ)) * ‖h n‖ := by ring
          _ ≤ (1 / (r n : ℝ)) *
              (K * ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) :=
            mul_le_mul_of_nonneg_left hpoint (by positivity)
          _ = K * (1 / (r n : ℝ) *
              ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) := by
            ring
      have hsq :=
        (sq_le_sq₀
          (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (le_of_lt hK) hM)).mpr hscale
      simpa only [mul_pow] using hsq
    · rw [if_neg hn]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum :
      (∑ n : ZMod L,
        if δ < accumulatedAngle ϑ (n - r n) (2 * r n) then
          (‖h n‖ / (r n : ℝ)) ^ 2 else 0) ≤
      K ^ 2 *
        ∑ n : ZMod L,
          (1 / (r n : ℝ) *
            ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => hlocal n
  calc
    scaleAvg n₀ s₀ (strongMass δ ϑ h) ≤
        (32 / (n₀ : ℝ)) *
          ∑ n : ZMod L,
            if δ < accumulatedAngle ϑ (n - r n) (2 * r n) then
              (‖h n‖ / (r n : ℝ)) ^ 2 else 0 :=
      hbound
    _ ≤ (32 / (n₀ : ℝ)) *
        (K ^ 2 *
          ∑ n : ZMod L,
            (1 / (r n : ℝ) *
              ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((32 * K ^ 2) / n₀) *
        ∑ n : ZMod L,
          (1 / (r n : ℝ) *
            ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) ^ 2 := by
      ring

private lemma strong_mass_estimate
    (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 8) :
    ∃ Cδ : ℝ, 0 < Cδ ∧
      ∀ (L : ℕ) [NeZero L] (n₀ s₀ : ℕ)
        (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ),
        1 ≤ n₀ → 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L →
        (∀ n, ip (χ n) (χ n) = 1) →
        (∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
          ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n)) →
        scaleAvg n₀ s₀ (strongMass δ ϑ h) ≤
          (Cδ / n₀) * lineX χ h := by
  obtain ⟨Bδ, hBδ, hmajor⟩ := scales_strong_mass_majorant δ hδ
  obtain ⟨CM, hCM, hmax⟩ := maximal_cycle
  have hα : 0 < alpha0 := by norm_num [alpha0]
  refine ⟨Bδ * CM / alpha0, div_pos (mul_pos hBδ hCM) hα, ?_⟩
  intro L instL n₀ s₀ χ ϑ h hn₀ hs₀ hL hχ hϑ
  let u : ZMod L → ℝ :=
    fun n => Real.sqrt (sq2 (lineF χ h (n + 1) - lineF χ h n))
  have hu (n : ZMod L) : 0 ≤ u n := Real.sqrt_nonneg _
  obtain ⟨r, hr, hbound⟩ :=
    hmajor L n₀ s₀ ϑ h u hn₀ hs₀ hL
      (fun n => (hϑ n).1) hu
      (fun n => scales_amplitude_step χ h hχ n)
      (fun n => scales_angle_step χ ϑ h hχ hϑ n)
  have hM := hmax L u r hu hr
  have henergy0 :
      alpha0 * (∑ n : ZMod L, u n ^ 2) ≤ lineX χ h := by
    unfold lineX
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    dsimp only [u]
    rw [Real.sq_sqrt (scales_sq2_nonneg _)]
    exact scales_formA_lower _ _
  have henergy :
      (∑ n : ZMod L, u n ^ 2) ≤ (1 / alpha0) * lineX χ h := by
    norm_num [alpha0] at henergy0 ⊢
    linarith
  calc
    scaleAvg n₀ s₀ (strongMass δ ϑ h) ≤
        (Bδ / n₀) *
          ∑ n : ZMod L,
            (1 / (r n : ℝ) *
              ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) ^ 2 :=
      hbound
    _ ≤ (Bδ / n₀) * (CM * ∑ n : ZMod L, u n ^ 2) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ (Bδ / n₀) * (CM * ((1 / alpha0) * lineX χ h)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left henergy (le_of_lt hCM)
    _ = ((Bδ * CM / alpha0) / n₀) * lineX χ h := by
      ring

private lemma strong_pairs_estimate
    (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 8) :
    ∃ Cδ : ℝ, 0 < Cδ ∧
      ∀ (L : ℕ) [NeZero L] (n₀ s₀ : ℕ)
        (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ),
        1 ≤ n₀ → 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L →
        (∀ n, ip (χ n) (χ n) = 1) →
        (∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
          ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n)) →
        scaleAvg n₀ s₀ (strongQ δ χ ϑ (lineF χ h)) ≤
          (Cδ / n₀) * lineX χ h := by
  obtain ⟨Cδ, hCδ, hmass⟩ := strong_mass_estimate δ hδ hδsmall
  refine ⟨Cδ, hCδ, ?_⟩
  intro L instL n₀ s₀ χ ϑ h hn₀ hs₀ hL hχ hϑ
  calc
    scaleAvg n₀ s₀ (strongQ δ χ ϑ (lineF χ h)) ≤
        scaleAvg n₀ s₀ (strongMass δ ϑ h) :=
      scales_avg_mono n₀ s₀ _ _
        (fun s => strong_pairs_pointwise δ χ ϑ h hχ s)
    _ ≤ (Cδ / n₀) * lineX χ h :=
      hmass L n₀ s₀ χ ϑ h hn₀ hs₀ hL hχ hϑ

end Auxiliary

/-- **Lemma A.5** on a cycle. `ϑ(n) ∈ [0, π/2]` is the angle between `χ(n)` and `χ(n+1)`. Every bond has an angle of at most
`δ`, or `h` vanishes at both ends. The phases of the vectors are arbitrary. -/
theorem lemma_A_5 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∃ Cδ : ℝ, 0 < Cδ ∧
    ∀ (L : ℕ) [NeZero L] (n₀ s₀ : ℕ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ),
      1 ≤ n₀ → 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L → (∀ n, ip (χ n) (χ n) = 1) →
      (∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧ ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n)) →
      (∀ n, ϑ n ≤ δ ∨ (h n = 0 ∧ h (n + 1) = 0)) →
      scaleAvg n₀ s₀ (lineQ χ (lineF χ h)) ≤ (1 + C * δ + Cδ / n₀) * lineX χ h := by
  refine ⟨2, by norm_num, ?_⟩
  intro δ hδ hδsmall
  obtain ⟨Cδ, hCδ, hstrong⟩ := strong_pairs_estimate δ hδ hδsmall
  refine ⟨Cδ, hCδ, ?_⟩
  intro L instL n₀ s₀ χ ϑ h hn₀ hs₀ hL hχ hϑ _hsmall
  have hweak :
      scaleAvg n₀ s₀ (weakQ δ χ ϑ (lineF χ h)) ≤
        (1 + 2 * δ) * lineX χ h := by
    calc
      scaleAvg n₀ s₀ (weakQ δ χ ϑ (lineF χ h)) ≤
          scaleAvg n₀ s₀ (fun _ => (1 + 2 * δ) * lineX χ h) := by
        apply scales_avg_mono
        intro s
        exact weak_pairs_estimate δ hδ χ ϑ h hχ hϑ s
      _ = (1 + 2 * δ) * lineX χ h :=
        scales_avg_const n₀ s₀ hn₀ hs₀ _
  have hsbound :=
    hstrong L n₀ s₀ χ ϑ h hn₀ hs₀ hL hχ hϑ
  have hsplit :
      scaleAvg n₀ s₀ (lineQ χ (lineF χ h)) =
        scaleAvg n₀ s₀ (weakQ δ χ ϑ (lineF χ h)) +
          scaleAvg n₀ s₀ (strongQ δ χ ϑ (lineF χ h)) := by
    calc
      scaleAvg n₀ s₀ (lineQ χ (lineF χ h)) =
          scaleAvg n₀ s₀
            (fun s => weakQ δ χ ϑ (lineF χ h) s +
              strongQ δ χ ϑ (lineF χ h) s) := by
        apply congrArg (scaleAvg n₀ s₀)
        funext s
        exact lineQ_split δ χ ϑ (lineF χ h) s
      _ = _ := scales_avg_add n₀ s₀ _ _
  rw [hsplit]
  calc
    _ ≤ (1 + 2 * δ) * lineX χ h + (Cδ / n₀) * lineX χ h :=
      add_le_add hweak hsbound
    _ = (1 + 2 * δ + Cδ / n₀) * lineX χ h := by ring

end HubbardTexture
