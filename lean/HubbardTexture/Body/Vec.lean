-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Line.Defs

/-! # Vectors of `ℂ²`: the form `⟨v, (α + θ |χ⟩⟨χ|) v⟩`, and geodesics between two unit vectors -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open scoped BigOperators ComplexConjugate
open HubbardDoping.Spin (ip)

private lemma vec_ip_two (u v : Fin 2 → ℂ) :
    ip u v = conj (u 0) * v 0 + conj (u 1) * v 1 := by
  simp [HubbardDoping.Spin.ip, dotProduct, Fin.sum_univ_two]

private lemma vec_sq2_two (v : Fin 2 → ℂ) :
    sq2 v = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  simp [sq2, Fin.sum_univ_two]

private lemma vec_norm_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply] <;> ring

private lemma vec_ip_add_right (u v w : Fin 2 → ℂ) :
    ip u (v + w) = ip u v + ip u w := by
  simp only [vec_ip_two, Pi.add_apply]
  ring

private lemma vec_ip_add_left (u v w : Fin 2 → ℂ) :
    ip (u + v) w = ip u w + ip v w := by
  simp only [vec_ip_two, Pi.add_apply, map_add]
  ring

private lemma vec_ip_sub_right (u v w : Fin 2 → ℂ) :
    ip u (v - w) = ip u v - ip u w := by
  simp only [vec_ip_two, Pi.sub_apply]
  ring

private lemma vec_ip_sub_left (u v w : Fin 2 → ℂ) :
    ip (u - v) w = ip u w - ip v w := by
  simp only [vec_ip_two, Pi.sub_apply, map_sub]
  ring

private lemma vec_ip_smul_right (u v : Fin 2 → ℂ) (a : ℂ) :
    ip u (a • v) = a * ip u v := by
  simp only [vec_ip_two, Pi.smul_apply, smul_eq_mul]
  ring

private lemma vec_ip_smul_left (u v : Fin 2 → ℂ) (a : ℂ) :
    ip (a • u) v = conj a * ip u v := by
  simp only [vec_ip_two, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private lemma vec_ip_conj_symm (u v : Fin 2 → ℂ) :
    ip u v = conj (ip v u) := by
  simp [vec_ip_two, map_add, map_mul] <;> ring

private lemma vec_ip_self_sq2 (v : Fin 2 → ℂ) :
    ip v v = (sq2 v : ℂ) := by
  apply Complex.ext
  · change (ip v v).re = sq2 v
    simp only [vec_ip_two, vec_sq2_two, vec_norm_sq,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · change (ip v v).im = 0
    simp only [vec_ip_two, Complex.add_im, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring

private lemma vec_sq2_unit {v : Fin 2 → ℂ} (hv : ip v v = 1) :
    sq2 v = 1 := by
  have h := congrArg Complex.re hv
  simpa only [vec_ip_self_sq2, Complex.ofReal_re, Complex.one_re] using h

private lemma vec_cauchy_schwarz (u v : Fin 2 → ℂ) :
    ‖ip u v‖ ^ 2 ≤ sq2 u * sq2 v := by
  have hid :
      sq2 u * sq2 v - ‖ip u v‖ ^ 2 =
        ‖u 0 * v 1 - u 1 * v 0‖ ^ 2 := by
    simp only [vec_sq2_two, vec_ip_two, vec_norm_sq,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  nlinarith [sq_nonneg ‖u 0 * v 1 - u 1 * v 0‖]

private lemma vec_norm_add_sq (p q : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ‖p + q‖ ^ 2 ≤
      (1 + δ) * ‖p‖ ^ 2 + (1 + 1 / δ) * ‖q‖ ^ 2 := by
  have hid :
      (1 + δ) * ‖p‖ ^ 2 + (1 + 1 / δ) * ‖q‖ ^ 2 - ‖p + q‖ ^ 2 =
        ((δ * p.re - q.re) ^ 2 + (δ * p.im - q.im) ^ 2) / δ := by
    simp only [vec_norm_sq, Complex.add_re, Complex.add_im]
    field_simp [ne_of_gt hδ] <;> ring
  have hn :
      0 ≤ ((δ * p.re - q.re) ^ 2 + (δ * p.im - q.im) ^ 2) / δ :=
    div_nonneg
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
      hδ.le
  linarith

theorem sq2_nonneg (v : Fin 2 → ℂ) : 0 ≤ sq2 v := by
  unfold sq2
  positivity

theorem formA_nonneg (χ v : Fin 2 → ℂ) : 0 ≤ formA χ v := by
  have h := sq2_nonneg v
  unfold formA alpha0 theta0
  positivity

theorem alpha_sq2_le (χ v : Fin 2 → ℂ) : alpha0 * sq2 v ≤ formA χ v := by
  unfold formA theta0
  have : 0 ≤ ‖ip χ v‖ ^ 2 := by positivity
  linarith

/-- For a unit vector `χ` the form is at most `|v|²`. -/
theorem formA_le {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (v : Fin 2 → ℂ) :
    formA χ v ≤ sq2 v := by
  have hc := vec_cauchy_schwarz χ v
  rw [vec_sq2_unit hχ, one_mul] at hc
  unfold formA alpha0 theta0
  nlinarith only [hc]

theorem formA_add_le (χ u v : Fin 2 → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    formA χ (u + v) ≤ (1 + δ) * formA χ u + (1 + 1 / δ) * formA χ v := by
  have h0 := vec_norm_add_sq (u 0) (v 0) hδ
  have h1 := vec_norm_add_sq (u 1) (v 1) hδ
  have hs :
      sq2 (u + v) ≤ (1 + δ) * sq2 u + (1 + 1 / δ) * sq2 v := by
    simp only [vec_sq2_two, Pi.add_apply]
    nlinarith only [h0, h1]
  have hi := vec_norm_add_sq (ip χ u) (ip χ v) hδ
  rw [← vec_ip_add_right χ u v] at hi
  calc
    formA χ (u + v) ≤
        alpha0 * ((1 + δ) * sq2 u + (1 + 1 / δ) * sq2 v) +
          theta0 * ((1 + δ) * ‖ip χ u‖ ^ 2 +
            (1 + 1 / δ) * ‖ip χ v‖ ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hs (by norm_num [alpha0]))
        (mul_le_mul_of_nonneg_left hi (by norm_num [theta0]))
    _ = (1 + δ) * formA χ u + (1 + 1 / δ) * formA χ v := by
      unfold formA
      ring

/-- The change of the direction `χ` in the form. -/
theorem formA_change {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) {k : ℝ} (hk : 0 ≤ k)
    (h : sq2 (χ - χ') ≤ k ^ 2) (v : Fin 2 → ℂ) : formA χ v ≤ (1 + 2 * k) * formA χ' v := by
  have hV := sq2_nonneg v
  have hn := Real.sqrt_nonneg (sq2 v)
  have hn2 := Real.sq_sqrt hV
  have hp : ‖ip χ v‖ ≤ Real.sqrt (sq2 v) := by
    have hc := vec_cauchy_schwarz χ v
    rw [vec_sq2_unit hχ, one_mul] at hc
    nlinarith only [hc, hn, hn2, norm_nonneg (ip χ v)]
  have hq : ‖ip χ' v‖ ≤ Real.sqrt (sq2 v) := by
    have hc := vec_cauchy_schwarz χ' v
    rw [vec_sq2_unit hχ', one_mul] at hc
    nlinarith only [hc, hn, hn2, norm_nonneg (ip χ' v)]
  have hdCS := vec_cauchy_schwarz (χ - χ') v
  have hd := mul_le_mul_of_nonneg_right h hV
  have hkn : 0 ≤ k * Real.sqrt (sq2 v) := mul_nonneg hk hn
  have hkn2 : (k * Real.sqrt (sq2 v)) ^ 2 = k ^ 2 * sq2 v := by
    rw [mul_pow, hn2]
  have hr : ‖ip (χ - χ') v‖ ≤ k * Real.sqrt (sq2 v) := by
    nlinarith only [hdCS, hd, hkn, hkn2, norm_nonneg (ip (χ - χ') v)]
  have hdecomp : ip χ v = ip χ' v + ip (χ - χ') v := by
    rw [vec_ip_sub_left]
    ring
  have ht : ‖ip χ v‖ ≤ ‖ip χ' v‖ + k * Real.sqrt (sq2 v) := by
    calc
      ‖ip χ v‖ = ‖ip χ' v + ip (χ - χ') v‖ := congrArg norm hdecomp
      _ ≤ ‖ip χ' v‖ + ‖ip (χ - χ') v‖ := norm_add_le _ _
      _ ≤ ‖ip χ' v‖ + k * Real.sqrt (sq2 v) := by
        linarith only [hr]
  have hprod :
      (‖ip χ v‖ - ‖ip χ' v‖) * (‖ip χ v‖ + ‖ip χ' v‖) ≤
        (k * Real.sqrt (sq2 v)) * (2 * Real.sqrt (sq2 v)) := by
    exact mul_le_mul
      (by linarith only [ht])
      (by linarith only [hp, hq])
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
      hkn
  have hright :
      (k * Real.sqrt (sq2 v)) * (2 * Real.sqrt (sq2 v)) =
        2 * k * sq2 v := by
    calc
      _ = 2 * k * (Real.sqrt (sq2 v)) ^ 2 := by ring
      _ = 2 * k * sq2 v := by rw [hn2]
  rw [hright] at hprod
  have hdiff : ‖ip χ v‖ ^ 2 ≤ ‖ip χ' v‖ ^ 2 + 2 * k * sq2 v := by
    nlinarith only [hprod]
  have hbase : theta0 * sq2 v ≤ formA χ' v := by
    calc
      theta0 * sq2 v ≤ alpha0 * sq2 v :=
        mul_le_mul_of_nonneg_right (by norm_num [theta0, alpha0]) hV
      _ ≤ formA χ' v := alpha_sq2_le χ' v
  have hw := mul_le_mul_of_nonneg_left hdiff
    (show 0 ≤ theta0 by norm_num [theta0])
  have hm := mul_le_mul_of_nonneg_left hbase
    (show 0 ≤ 2 * k by positivity)
  calc
    formA χ v ≤ formA χ' v + 2 * k * (theta0 * sq2 v) := by
      unfold formA
      nlinarith only [hw]
    _ ≤ formA χ' v + 2 * k * formA χ' v := by
      linarith only [hm]
    _ = (1 + 2 * k) * formA χ' v := by ring

private lemma vec_norm_real_sub_sq (a b : ℝ) (p q : ℂ) :
    ‖(a : ℂ) * p - (b : ℂ) * q‖ ^ 2 =
      a ^ 2 * ‖p‖ ^ 2 + b ^ 2 * ‖q‖ ^ 2 -
        2 * a * b * (conj p * q).re := by
  simp only [vec_norm_sq, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma vec_norm_sub_sq (p q : ℂ) :
    ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * (conj p * q).re := by
  simpa using vec_norm_real_sub_sq 1 1 p q

private lemma vec_norm_ims {n : ℕ} (z z' : Fin n → ℝ)
    (hz : ∑ s, z s ^ 2 = 1) (hz' : ∑ s, z' s ^ 2 = 1)
    {k : ℝ} (hk : ∑ s, (z s - z' s) ^ 2 ≤ k) (p q : ℂ) :
    ∑ s, ‖(z s : ℂ) * p - (z' s : ℂ) * q‖ ^ 2 ≤
      ‖p - q‖ ^ 2 + k / 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  have hd :
      (∑ s, (z s - z' s) ^ 2) =
        2 - 2 * (∑ s, z s * z' s) := by
    calc
      _ = ∑ s, (z s ^ 2 + z' s ^ 2 - 2 * (z s * z' s)) := by
        apply Finset.sum_congr rfl
        intro s hs
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, hz, hz']
        ring
  have heq :
      (∑ s, ‖(z s : ℂ) * p - (z' s : ℂ) * q‖ ^ 2) =
        ‖p‖ ^ 2 + ‖q‖ ^ 2 -
          2 * (∑ s, z s * z' s) * (conj p * q).re := by
    calc
      _ = ∑ s, (z s ^ 2 * ‖p‖ ^ 2 + z' s ^ 2 * ‖q‖ ^ 2 -
          (z s * z' s) * (2 * (conj p * q).re)) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [vec_norm_real_sub_sq]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hz, hz']
        ring
  have hident :
      (∑ s, ‖(z s : ℂ) * p - (z' s : ℂ) * q‖ ^ 2) =
        ‖p - q‖ ^ 2 + (∑ s, (z s - z' s) ^ 2) * (conj p * q).re := by
    rw [heq, vec_norm_sub_sq, hd]
    ring
  have hd0 : 0 ≤ ∑ s, (z s - z' s) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hR : 2 * (conj p * q).re ≤ ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    have hs := sq_nonneg ‖p - q‖
    rw [vec_norm_sub_sq] at hs
    linarith only [hs]
  have hm1 := mul_le_mul_of_nonneg_left hR hd0
  have hm2 := mul_le_mul_of_nonneg_right hk
    (add_nonneg (sq_nonneg ‖p‖) (sq_nonneg ‖q‖))
  rw [hident]
  nlinarith only [hm1, hm2]

/-- The formula for a partition into squares. -/
theorem formA_ims {n : ℕ} (χ : Fin 2 → ℂ) (z z' : Fin n → ℝ) (hz : ∑ s, z s ^ 2 = 1) (hz' : ∑ s, z' s ^ 2 = 1) {k : ℝ}
    (hk : ∑ s, (z s - z' s) ^ 2 ≤ k) (u v : Fin 2 → ℂ) :
    ∑ s, formA χ ((z s : ℂ) • u - (z' s : ℂ) • v) ≤ formA χ (u - v) + k / 2 * (formA χ u + formA χ v) := by
  have h0 := vec_norm_ims z z' hz hz' hk (u 0) (v 0)
  have h1 := vec_norm_ims z z' hz hz' hk (u 1) (v 1)
  have hi := vec_norm_ims z z' hz hz' hk (ip χ u) (ip χ v)
  have hs :
      ∑ s, sq2 ((z s : ℂ) • u - (z' s : ℂ) • v) ≤
        sq2 (u - v) + k / 2 * (sq2 u + sq2 v) := by
    simp only [vec_sq2_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    nlinarith only [h0, h1]
  have hip :
      ∑ s, ‖ip χ ((z s : ℂ) • u - (z' s : ℂ) • v)‖ ^ 2 ≤
        ‖ip χ (u - v)‖ ^ 2 +
          k / 2 * (‖ip χ u‖ ^ 2 + ‖ip χ v‖ ^ 2) := by
    simpa only [vec_ip_sub_right, vec_ip_smul_right] using hi
  calc
    (∑ s, formA χ ((z s : ℂ) • u - (z' s : ℂ) • v)) =
        alpha0 * (∑ s, sq2 ((z s : ℂ) • u - (z' s : ℂ) • v)) +
          theta0 * (∑ s, ‖ip χ ((z s : ℂ) • u - (z' s : ℂ) • v)‖ ^ 2) := by
      simp only [formA, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ alpha0 * (sq2 (u - v) + k / 2 * (sq2 u + sq2 v)) +
        theta0 * (‖ip χ (u - v)‖ ^ 2 +
          k / 2 * (‖ip χ u‖ ^ 2 + ‖ip χ v‖ ^ 2)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hs (by norm_num [alpha0]))
        (mul_le_mul_of_nonneg_left hip (by norm_num [theta0]))
    _ = formA χ (u - v) + k / 2 * (formA χ u + formA χ v) := by
      unfold formA
      ring

private lemma vec_sq2_zero (v : Fin 2 → ℂ) (hv : sq2 v = 0) :
    v = 0 := by
  funext i
  have hi : ‖v i‖ ^ 2 ≤ sq2 v := by
    unfold sq2
    exact Finset.single_le_sum
      (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
  have hn : ‖v i‖ = 0 := by
    nlinarith only [hi, hv, norm_nonneg (v i)]
  exact norm_eq_zero.mp hn

private lemma vec_ip_perp (u : Fin 2 → ℂ) :
    ip u (HubbardDoping.Spin.perp u) = 0 := by
  simp [vec_ip_two, HubbardDoping.Spin.perp] <;> ring

private lemma vec_perp_sq2 (u : Fin 2 → ℂ) :
    sq2 (HubbardDoping.Spin.perp u) = sq2 u := by
  simp [vec_sq2_two, HubbardDoping.Spin.perp] <;> ring

private lemma vec_sq2_sub_real {u v : Fin 2 → ℂ} {c : ℝ}
    (hu : ip u u = 1) (hv : ip v v = 1) (huv : ip u v = (c : ℂ)) :
    sq2 (v - (c : ℂ) • u) = 1 - c ^ 2 := by
  have hvu : ip v u = (c : ℂ) := by
    calc
      ip v u = conj (ip u v) := vec_ip_conj_symm v u
      _ = (c : ℂ) := by simp only [huv, Complex.conj_ofReal]
  have he :
      ip (v - (c : ℂ) • u) (v - (c : ℂ) • u) =
        ((1 - c ^ 2 : ℝ) : ℂ) := by
    simp only [vec_ip_sub_left, vec_ip_sub_right,
      vec_ip_smul_left, vec_ip_smul_right,
      hu, hv, huv, hvu, Complex.conj_ofReal]
    push_cast <;> ring
  have hr := congrArg Complex.re he
  simpa only [vec_ip_self_sq2, Complex.ofReal_re] using hr

private lemma vec_exists_frame (u v : Fin 2 → ℂ)
    (hu : ip u u = 1) (hv : ip v v = 1) (θ : ℝ)
    (huv : ip u v = (Real.cos θ : ℂ)) :
    ∃ e : Fin 2 → ℂ, ip u e = 0 ∧ ip e e = 1 ∧
      v = (Real.cos θ : ℂ) • u + (Real.sin θ : ℂ) • e := by
  let w : Fin 2 → ℂ := v - (Real.cos θ : ℂ) • u
  have huw : ip u w = 0 := by
    change ip u (v - (Real.cos θ : ℂ) • u) = 0
    rw [vec_ip_sub_right, vec_ip_smul_right, hu, huv]
    ring
  have hnorm : sq2 w = Real.sin θ ^ 2 := by
    change sq2 (v - (Real.cos θ : ℂ) • u) = Real.sin θ ^ 2
    rw [vec_sq2_sub_real hu hv huv]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  by_cases hs : Real.sin θ = 0
  · refine ⟨HubbardDoping.Spin.perp u, vec_ip_perp u, ?_, ?_⟩
    · simpa only [vec_ip_self_sq2, vec_perp_sq2] using hu
    · have hw0 : w = 0 := vec_sq2_zero w (by simpa [hs] using hnorm)
      have hv0 : v = (Real.cos θ : ℂ) • u :=
        sub_eq_zero.mp (show v - (Real.cos θ : ℂ) • u = 0 from hw0)
      simpa [hs] using hv0
  · have hsC : (Real.sin θ : ℂ) ≠ 0 := by
      exact_mod_cast hs
    refine ⟨(((Real.sin θ)⁻¹ : ℝ) : ℂ) • w, ?_, ?_, ?_⟩
    · simp only [vec_ip_smul_right, huw, mul_zero]
    · rw [vec_ip_smul_left, vec_ip_smul_right, vec_ip_self_sq2, hnorm]
      simp only [Complex.conj_ofReal]
      simp only [Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp [hsC] <;> ring
    · have hcancel :
          (Real.sin θ : ℂ) * (((Real.sin θ)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_inv]
        exact mul_inv_cancel₀ hsC
      rw [smul_smul, hcancel, one_smul]
      change v = (Real.cos θ : ℂ) • u + (v - (Real.cos θ : ℂ) • u)
      abel

/-- The geodesic with constant speed from `u` to `v`. -/
theorem exists_geodesic (u v : Fin 2 → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) (θ : ℝ) (huv : ip u v = (Real.cos θ : ℂ)) :
    ∃ G : ℝ → Fin 2 → ℂ, G 0 = u ∧ G 1 = v ∧ ∀ s t, ip (G s) (G t) = (Real.cos ((s - t) * θ) : ℂ) := by
  obtain ⟨e, hue, hee, hve⟩ := vec_exists_frame u v hu hv θ huv
  have heu : ip e u = 0 := by
    calc
      ip e u = conj (ip u e) := vec_ip_conj_symm e u
      _ = 0 := by simp only [hue, map_zero]
  refine ⟨(fun s =>
    (Real.cos (s * θ) : ℂ) • u + (Real.sin (s * θ) : ℂ) • e),
    ?_, ?_, ?_⟩
  · simp
  · simpa only [one_mul] using hve.symm
  · intro s t
    simp only [vec_ip_add_left, vec_ip_add_right,
      vec_ip_smul_left, vec_ip_smul_right, Complex.conj_ofReal,
      hu, hee, hue, heu, mul_one, mul_zero, zero_mul, zero_add, add_zero]
    rw [sub_mul, Real.cos_sub]
    push_cast <;> ring

end HubbardTexture
