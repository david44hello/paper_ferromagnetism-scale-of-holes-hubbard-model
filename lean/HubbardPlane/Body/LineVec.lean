-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.Defs

/-! # Vectors at a wall: the vector that telescopes (Appendix F)

`psiV χ g n = χ g + χ^⊥ n`. At a wall with the directions `A`, `B` and `⟨A, B⟩ ≥ 0` the difference of the two vectors is
`J B^⊥` up to a small rest. All norms of vectors are maximum norms, only the final form is exact. -/

@[expose] public section

noncomputable section

namespace HubbardPlane.Ln

open HubbardDoping.Spin HubbardDoping.Body
open scoped ComplexConjugate Matrix

/-- `Ψ = χ g + χ^⊥ n`. -/
def psiV (χ : Fin 2 → ℂ) (g n : ℂ) : Fin 2 → ℂ := g • χ + n • perp χ

/-- The jump `J` for two directions and given values. -/
def jmp (A B : Fin 2 → ℂ) (g nA nB : ℂ) : ℂ := det2 A B * g + det2 (perp A) B * nA + det2 A (perp B) * nB

lemma ip_two (u v : Fin 2 → ℂ) : ip u v = conj (u 0) * v 0 + conj (u 1) * v 1 := by
  simp [ip, dotProduct, Fin.sum_univ_two]

lemma sq2_two (v : Fin 2 → ℂ) : sq2 v = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by simp [sq2, Fin.sum_univ_two]

lemma sq2_unit {v : Fin 2 → ℂ} (hv : ip v v = 1) : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by
  have h := congrArg Complex.re hv
  rw [ip_two] at h
  simp only [Complex.conj_mul', Complex.add_re, Complex.one_re] at h
  exact_mod_cast h

lemma comp_le_one {v : Fin 2 → ℂ} (hv : ip v v = 1) (i : Fin 2) : ‖v i‖ ≤ 1 := by
  have h := sq2_unit hv
  fin_cases i
  · show ‖v 0‖ ≤ 1
    nlinarith [sq_nonneg ‖v 1‖, norm_nonneg (v 0)]
  · show ‖v 1‖ ≤ 1
    nlinarith [sq_nonneg ‖v 0‖, norm_nonneg (v 1)]

lemma norm_unit_le {v : Fin 2 → ℂ} (hv : ip v v = 1) : ‖v‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 (comp_le_one hv)

lemma perp_zero (v : Fin 2 → ℂ) : perp v 0 = -conj (v 1) := rfl

lemma perp_one (v : Fin 2 → ℂ) : perp v 1 = conj (v 0) := rfl

lemma perp_sub (u v : Fin 2 → ℂ) : perp u - perp v = perp (u - v) := by
  funext i
  fin_cases i
  · simp [perp_zero]; ring
  · simp [perp_one]

lemma perp_smul (z : ℂ) (v : Fin 2 → ℂ) : perp (z • v) = conj z • perp v := by
  funext i
  fin_cases i <;> simp [perp]

lemma norm_perp (v : Fin 2 → ℂ) : ‖perp v‖ = ‖v‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
    fin_cases i
    · simpa [perp_zero] using norm_le_pi_norm v 1
    · simpa [perp_one] using norm_le_pi_norm v 0
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    fin_cases i
    · simpa [perp_one] using norm_le_pi_norm (perp v) 1
    · simpa [perp_zero] using norm_le_pi_norm (perp v) 0

lemma ip_perp_unit {v : Fin 2 → ℂ} (hv : ip v v = 1) : ip (perp v) (perp v) = 1 := by
  rw [ip_two] at hv ⊢
  simp only [perp_zero, perp_one, map_neg, Complex.conj_conj]
  linear_combination hv

lemma norm_ip_le (u v : Fin 2 → ℂ) : ‖ip u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [ip_two]
  have h0 := norm_le_pi_norm u 0
  have h1 := norm_le_pi_norm u 1
  have h2 := norm_le_pi_norm v 0
  have h3 := norm_le_pi_norm v 1
  calc ‖conj (u 0) * v 0 + conj (u 1) * v 1‖ ≤ ‖conj (u 0) * v 0‖ + ‖conj (u 1) * v 1‖ := norm_add_le _ _
    _ = ‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖ := by simp
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr
    _ = _ := by ring

lemma ip_unit_smul {z : ℂ} (hz : ‖z‖ = 1) (v : Fin 2 → ℂ) : ip (z • v) (z • v) = ip v v := by
  have h : conj z * z = 1 := by rw [Complex.conj_mul', hz]; norm_num
  simp only [ip_two, Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination (conj (v 0) * v 0 + conj (v 1) * v 1) * h

lemma psiV_smul {z : ℂ} (hz : ‖z‖ = 1) (χ : Fin 2 → ℂ) (g n : ℂ) :
    psiV (z • χ) (z * g) (z ^ 3 * n) = z ^ 2 • psiV χ g n := by
  have h : conj z * z = 1 := by rw [Complex.conj_mul', hz]; norm_num
  unfold psiV
  rw [perp_smul]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (z ^ 2 * n * perp χ i) * h

/-- The parts of the difference of the two vectors at a wall, equation (A.9). -/
lemma psi_diff {A B : Fin 2 → ℂ} (hB : ip B B = 1) {c : ℝ} (hc : ip A B = (c : ℂ)) (g nA nB : ℂ) :
    psiV B g nB - psiV A g nA =
      jmp A B g nA nB • perp B + (((1 - c : ℝ) : ℂ) * nB) • perp B + (((1 - c : ℝ) : ℂ) * g - ip B (perp A) * nA) • B := by
  have hc' : conj (A 0) * B 0 + conj (A 1) * B 1 = (c : ℂ) := by rw [← ip_two]; exact hc
  have hc2 : A 0 * conj (B 0) + A 1 * conj (B 1) = (c : ℂ) := by
    have := congrArg conj hc'
    simpa using this
  have hB' : conj (B 0) * B 0 + conj (B 1) * B 1 = 1 := by rw [← ip_two]; exact hB
  funext i
  fin_cases i
  · simp only [psiV, jmp, det2, ip_two, perp_zero, perp_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
      Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination (A 0 * g - conj (A 1) * nA) * hB' - (B 0 * g) * hc2 + (conj (B 1) * nB) * hc2
  · simp only [psiV, jmp, det2, ip_two, perp_zero, perp_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one,
      Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination (A 1 * g + conj (A 0) * nA) * hB' - (B 1 * g) * hc2 - (conj (B 0) * nB) * hc2

/-- `|det(A, B)|² + |⟨A, B⟩|² = 1` for unit vectors. -/
lemma det2_sq {A B : Fin 2 → ℂ} (hA : ip A A = 1) (hB : ip B B = 1) : ‖det2 A B‖ ^ 2 + ‖ip A B‖ ^ 2 = 1 := by
  rw [ip_two] at hA hB
  have h : ((‖det2 A B‖ ^ 2 + ‖ip A B‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul', ip_two]
    simp only [det2, map_sub, map_mul, map_add, Complex.conj_conj]
    linear_combination (conj (B 0) * B 0 + conj (B 1) * B 1) * hA + hB
  exact_mod_cast h

lemma det2_perp_left (A B : Fin 2 → ℂ) : det2 (perp A) B = -ip A B := by
  simp only [det2, ip_two, perp_zero, perp_one]; ring

lemma det2_perp_right (A B : Fin 2 → ℂ) : det2 A (perp B) = conj (ip A B) := by
  simp only [det2, ip_two, perp_zero, perp_one, map_add, map_mul, Complex.conj_conj]; ring

lemma ip_perp_right (A B : Fin 2 → ℂ) : ip B (perp A) = conj (det2 A B) := by
  simp only [det2, ip_two, perp_zero, perp_one, map_sub, map_mul]; ring

/-- `t^{1/2} |g| ≤ |J| + |N_A| + |N_B|`. -/
lemma det_g_le {A B : Fin 2 → ℂ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : ip A B = (c : ℂ)) (g nA nB : ℂ) :
    ‖det2 A B‖ * ‖g‖ ≤ ‖jmp A B g nA nB‖ + ‖nA‖ + ‖nB‖ := by
  have hcn : ‖ip A B‖ = c := by rw [hc, Complex.norm_real, Real.norm_of_nonneg hc0]
  have e : det2 A B * g = jmp A B g nA nB + ip A B * nA - conj (ip A B) * nB := by
    unfold jmp
    rw [det2_perp_left, det2_perp_right]; ring
  calc ‖det2 A B‖ * ‖g‖ = ‖det2 A B * g‖ := by rw [norm_mul]
    _ = ‖jmp A B g nA nB + ip A B * nA - conj (ip A B) * nB‖ := by rw [e]
    _ ≤ ‖jmp A B g nA nB‖ + ‖ip A B * nA‖ + ‖conj (ip A B) * nB‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = ‖jmp A B g nA nB‖ + c * ‖nA‖ + c * ‖nB‖ := by rw [norm_mul, norm_mul, RCLike.norm_conj, hcn]
    _ ≤ ‖jmp A B g nA nB‖ + 1 * ‖nA‖ + 1 * ‖nB‖ := by gcongr
    _ = _ := by ring

/-- The difference of the two vectors at a wall is `J B^⊥` up to a rest that is small with the angle. -/
lemma psi_diff_rest {A B : Fin 2 → ℂ} (hA : ip A A = 1) (hB : ip B B = 1) {c : ℝ} (hc0 : 0 ≤ c) (hc : ip A B = (c : ℂ))
    (g nA nB : ℂ) :
    ‖psiV B g nB - psiV A g nA - jmp A B g nA nB • perp B‖ ≤
      ‖det2 A B‖ * (‖jmp A B g nA nB‖ + 2 * ‖nA‖ + 2 * ‖nB‖) := by
  have hdet := det2_sq hA hB
  have hcn : ‖ip A B‖ = c := by rw [hc, Complex.norm_real, Real.norm_of_nonneg hc0]
  rw [hcn] at hdet
  set d := ‖det2 A B‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hc1 : c ≤ 1 := by nlinarith
  have hd1 : d ≤ 1 := by nlinarith
  have h1c : 1 - c ≤ d ^ 2 := by nlinarith
  -- the size of `g`
  have hg : d * ‖g‖ ≤ ‖jmp A B g nA nB‖ + ‖nA‖ + ‖nB‖ := by
    have e : det2 A B * g = jmp A B g nA nB + ip A B * nA - conj (ip A B) * nB := by
      unfold jmp
      rw [det2_perp_left, det2_perp_right]; ring
    calc d * ‖g‖ = ‖det2 A B * g‖ := by rw [norm_mul]
      _ = ‖jmp A B g nA nB + ip A B * nA - conj (ip A B) * nB‖ := by rw [e]
      _ ≤ ‖jmp A B g nA nB‖ + ‖ip A B * nA‖ + ‖conj (ip A B) * nB‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ = ‖jmp A B g nA nB‖ + c * ‖nA‖ + c * ‖nB‖ := by rw [norm_mul, norm_mul, RCLike.norm_conj, hcn]
      _ ≤ ‖jmp A B g nA nB‖ + 1 * ‖nA‖ + 1 * ‖nB‖ := by gcongr
      _ = _ := by ring
  have hcast : ‖((1 - c : ℝ) : ℂ)‖ = 1 - c := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hBn := norm_unit_le hB
  have hBp : ‖perp B‖ ≤ 1 := by rw [norm_perp]; exact hBn
  rw [psi_diff hB hc]
  have e : jmp A B g nA nB • perp B + (((1 - c : ℝ) : ℂ) * nB) • perp B + (((1 - c : ℝ) : ℂ) * g - ip B (perp A) * nA) • B -
      jmp A B g nA nB • perp B = (((1 - c : ℝ) : ℂ) * nB) • perp B + (((1 - c : ℝ) : ℂ) * g - ip B (perp A) * nA) • B := by abel
  rw [e]
  have t1 : ‖(((1 - c : ℝ) : ℂ) * nB) • perp B‖ ≤ d * ‖nB‖ := by
    rw [norm_smul, norm_mul, hcast]
    calc (1 - c) * ‖nB‖ * ‖perp B‖ ≤ (1 - c) * ‖nB‖ * 1 := by
          have : 0 ≤ 1 - c := by linarith
          gcongr
      _ ≤ d * ‖nB‖ := by nlinarith [norm_nonneg nB, mul_nonneg hd0 (sub_nonneg.2 hd1)]
  have t2 : ‖(((1 - c : ℝ) : ℂ) * g - ip B (perp A) * nA) • B‖ ≤ d * (d * ‖g‖) + d * ‖nA‖ := by
    rw [norm_smul]
    calc ‖((1 - c : ℝ) : ℂ) * g - ip B (perp A) * nA‖ * ‖B‖ ≤ ‖((1 - c : ℝ) : ℂ) * g - ip B (perp A) * nA‖ * 1 := by gcongr
      _ ≤ ‖((1 - c : ℝ) : ℂ) * g‖ + ‖ip B (perp A) * nA‖ := by rw [mul_one]; exact norm_sub_le _ _
      _ = (1 - c) * ‖g‖ + d * ‖nA‖ := by rw [norm_mul, norm_mul, hcast, ip_perp_right, RCLike.norm_conj]
      _ ≤ d ^ 2 * ‖g‖ + d * ‖nA‖ := by gcongr
      _ = _ := by ring
  calc _ ≤ d * ‖nB‖ + (d * (d * ‖g‖) + d * ‖nA‖) := (norm_add_le _ _).trans (add_le_add t1 t2)
    _ ≤ d * ‖nB‖ + (d * (‖jmp A B g nA nB‖ + ‖nA‖ + ‖nB‖) + d * ‖nA‖) := by gcongr
    _ = _ := by ring

/-! ### The form of a pair of points -/

lemma sq2_chiP {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (v : Fin 2 → ℂ) : sq2 (chiP χ *ᵥ v) = ‖ip χ v‖ ^ 2 := by
  have h : ∀ i, (chiP χ *ᵥ v) i = χ i * ip χ v := by
    intro i
    simp only [chiP, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two, ip_two, Pi.star_apply, RCLike.star_def]
    ring
  rw [sq2_two, h, h, norm_mul, norm_mul]
  linear_combination ‖ip χ v‖ ^ 2 * sq2_unit hχ

lemma sq2_split {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (v : Fin 2 → ℂ) : sq2 v = ‖ip χ v‖ ^ 2 + ‖ip (perp χ) v‖ ^ 2 := by
  rw [ip_two] at hχ
  have h : ((sq2 v : ℝ) : ℂ) = ((‖ip χ v‖ ^ 2 + ‖ip (perp χ) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [sq2_two]
    push_cast
    simp only [← Complex.conj_mul', ip_two, perp_zero, perp_one, map_add, map_mul, map_neg, Complex.conj_conj]
    linear_combination (-(conj (v 0) * v 0 + conj (v 1) * v 1)) * hχ
  exact_mod_cast h

lemma trace_chiP (χ χ' : Fin 2 → ℂ) : (chiP χ * chiP χ').trace.re = ‖ip χ χ'‖ ^ 2 := by
  have h : (chiP χ * chiP χ').trace = ((‖ip χ χ'‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.conj_mul', ip_two]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, chiP, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      map_add, map_mul, Complex.conj_conj]
    ring
  rw [h, Complex.ofReal_re]

/-- The form is at most the square of the norm. -/
lemma formXY_le (δ : ℝ) {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) (v : Fin 2 → ℂ) :
    formXY δ (chiP χ) (chiP χ') v ≤ sq2 v := by
  unfold formXY
  split_ifs
  · rw [sq2_chiP hχ, sq2_chiP hχ']
    have h1 := sq2_split hχ v
    have h2 := sq2_split hχ' v
    have h3 := sq_nonneg ‖ip (perp χ) v‖
    have h4 := sq_nonneg ‖ip (perp χ') v‖
    unfold alpha0 theta0
    nlinarith
  · exact le_rfl

/-- The two parts of the form if the directions are close, equation (F.1). -/
lemma formXY_parts {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1)
    (hclose : ‖ip (perp χ') χ‖ ≤ δ) (v : Fin 2 → ℂ) :
    formXY δ (chiP χ) (chiP χ') v ≤ (1 + 2 * δ) * (‖ip χ' v‖ ^ 2 + alpha0 * ‖ip (perp χ') v‖ ^ 2) := by
  have hs := sq2_split hχ' v
  have hu := sq2_split hχ' χ
  rw [sq2_two, sq2_unit hχ] at hu
  have hd : projDist (chiP χ) (chiP χ') ≤ δ ^ 2 := by
    unfold projDist
    rw [trace_chiP]
    have e : ‖ip χ χ'‖ = ‖ip χ' χ‖ := by
      have : ip χ χ' = conj (ip χ' χ) := by simp only [ip_two, map_add, map_mul, Complex.conj_conj]; ring
      rw [this, RCLike.norm_conj]
    rw [e]
    nlinarith [norm_nonneg (ip (perp χ') χ)]
  have hp1 : ‖ip χ' χ‖ ≤ 1 := by nlinarith [norm_nonneg (ip χ' χ), sq_nonneg ‖ip (perp χ') χ‖]
  -- the component along the first direction
  have e : ip χ v = conj (ip χ' χ) * ip χ' v + conj (ip (perp χ') χ) * ip (perp χ') v := by
    rw [ip_two] at hχ'
    simp only [ip_two, perp_zero, perp_one, map_add, map_mul, map_neg, Complex.conj_conj]
    linear_combination (-(conj (χ 0) * v 0 + conj (χ 1) * v 1)) * hχ'
  set P := ‖ip χ' v‖ with hP
  set Q := ‖ip (perp χ') v‖ with hQ
  have hP0 : 0 ≤ P := norm_nonneg _
  have hQ0 : 0 ≤ Q := norm_nonneg _
  have h1 : ‖ip χ v‖ ≤ P + δ * Q := by
    rw [e]
    calc _ ≤ ‖conj (ip χ' χ) * ip χ' v‖ + ‖conj (ip (perp χ') χ) * ip (perp χ') v‖ := norm_add_le _ _
      _ = ‖ip χ' χ‖ * P + ‖ip (perp χ') χ‖ * Q := by simp only [norm_mul, RCLike.norm_conj, hP, hQ]
      _ ≤ 1 * P + δ * Q := by gcongr
      _ = _ := by ring
  have h2 : ‖ip χ v‖ ^ 2 ≤ (1 + δ) * P ^ 2 + 2 * δ * Q ^ 2 := by
    have : ‖ip χ v‖ ^ 2 ≤ (P + δ * Q) ^ 2 := by gcongr
    nlinarith [mul_nonneg hδ.le (sq_nonneg (P - Q)), mul_nonneg hδ.le (mul_nonneg (sub_nonneg.2 hδ1) (sq_nonneg Q))]
  unfold formXY
  rw [ite_eq_left hd, sq2_chiP hχ, sq2_chiP hχ', hs]
  unfold alpha0 theta0
  nlinarith [mul_nonneg hδ.le (sq_nonneg P), mul_nonneg hδ.le (sq_nonneg Q)]

/-- The complex conjugate of a vector. -/
def cj (χ : Fin 2 → ℂ) : Fin 2 → ℂ := fun i => conj (χ i)

lemma cj_unit {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) : ip (cj χ) (cj χ) = 1 := by
  rw [ip_two] at hχ ⊢
  simp only [cj, Complex.conj_conj]
  linear_combination hχ

/-- **The algebra of a good pair**, equations (F.1) to (F.6): if the vector `Ψ` changes by `χ (g' - g) + j χ^⊥ + E`, then the
form is bounded by the changes of `g`, by `j` and by the errors. The bound for the parallel part controls the phase of `⟨χ', χ⟩`. -/
lemma good_form {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1)
    (hclose : ‖χ - χ'‖ ≤ δ / 2) (g g' n n' j : ℂ) (E : Fin 2 → ℂ)
    (h : psiV χ' g' n' - psiV χ g n = (g' - g) • χ' + j • perp χ' + E) :
    formXY δ (chiP (cj χ)) (chiP (cj χ')) (fun i => cj χ' i * g' - cj χ i * g) ≤
      (1 + 2 * δ) * ((‖g' - g‖ + 2 * ‖E‖ + 2 * ‖n‖) ^ 2 + alpha0 * (‖j‖ + 2 * ‖E‖ + 2 * ‖n‖ + ‖n'‖) ^ 2) := by
  have hn : ‖χ‖ ≤ 1 := norm_unit_le hχ
  have hn' : ‖χ'‖ ≤ 1 := norm_unit_le hχ'
  have hp : ‖perp χ‖ ≤ 1 := by rw [norm_perp]; exact hn
  have hp' : ‖perp χ'‖ ≤ 1 := by rw [norm_perp]; exact hn'
  have hself : ip χ' (perp χ') = 0 := by simp only [ip_two, perp_zero, perp_one]; ring
  have hself' : ip (perp χ') χ' = 0 := by simp only [ip_two, perp_zero, perp_one, map_neg, Complex.conj_conj]; ring
  have hpp := ip_perp_unit hχ'
  have hadd : ∀ u v w : Fin 2 → ℂ, ip u (v + w) = ip u v + ip u w := by
    intro u v w; simp only [ip_two, Pi.add_apply]; ring
  have hsub : ∀ u v w : Fin 2 → ℂ, ip u (v - w) = ip u v - ip u w := by
    intro u v w; simp only [ip_two, Pi.sub_apply]; ring
  have hsm : ∀ (u v : Fin 2 → ℂ) (z : ℂ), ip u (z • v) = z * ip u v := by
    intro u v z; simp only [ip_two, Pi.smul_apply, smul_eq_mul]; ring
  -- the two components of the relation
  have c1 := congrArg (ip χ') h
  have c2 := congrArg (ip (perp χ')) h
  simp only [psiV, hadd, hsub, hsm, hself, hself', hχ', hpp] at c1 c2
  have bE1 : ‖ip χ' E‖ ≤ 2 * ‖E‖ := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg E, norm_nonneg χ'])
  have bE2 : ‖ip (perp χ') E‖ ≤ 2 * ‖E‖ := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg E, norm_nonneg (perp χ')])
  have bn1 : ‖n * ip χ' (perp χ)‖ ≤ 2 * ‖n‖ := by
    rw [norm_mul]
    have : ‖ip χ' (perp χ)‖ ≤ 2 := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg χ', norm_nonneg (perp χ)])
    nlinarith [norm_nonneg n]
  have bn2 : ‖n * ip (perp χ') (perp χ)‖ ≤ 2 * ‖n‖ := by
    rw [norm_mul]
    have : ‖ip (perp χ') (perp χ)‖ ≤ 2 := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg (perp χ'), norm_nonneg (perp χ)])
    nlinarith [norm_nonneg n]
  -- the phase of the overlap
  have hph : ‖(1 - ip χ' χ) * g‖ ≤ 2 * ‖E‖ + 2 * ‖n‖ := by
    have e : (1 - ip χ' χ) * g = ip χ' E + n * ip χ' (perp χ) := by linear_combination c1
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add bE1 bn1)
  have hperp : ‖ip (perp χ') χ * g‖ ≤ ‖j‖ + 2 * ‖E‖ + 2 * ‖n‖ + ‖n'‖ := by
    have e : ip (perp χ') χ * g = n' - n * ip (perp χ') (perp χ) - (j + ip (perp χ') E) := by linear_combination -c2
    rw [e]
    calc _ ≤ ‖n'‖ + ‖n * ip (perp χ') (perp χ)‖ + (‖j‖ + ‖ip (perp χ') E‖) :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
      _ ≤ _ := by linarith
  -- the components of the vector of the form
  set w : Fin 2 → ℂ := fun i => cj χ' i * g' - cj χ i * g with hw
  have w1 : ip (cj χ') w = g' - conj (ip χ' χ) * g := by
    rw [ip_two] at hχ'
    simp only [hw, ip_two, cj, map_add, map_mul, Complex.conj_conj]
    linear_combination g' * hχ'
  have w2 : ip (perp (cj χ')) w = -(conj (ip (perp χ') χ) * g) := by
    simp only [hw, ip_two, cj, perp_zero, perp_one, map_add, map_mul, map_neg, Complex.conj_conj]
    ring
  have b1 : ‖ip (cj χ') w‖ ≤ ‖g' - g‖ + 2 * ‖E‖ + 2 * ‖n‖ := by
    have e : ip (cj χ') w = (g' - g) + conj (1 - ip χ' χ) * g := by rw [w1, map_sub, map_one]; ring
    rw [e]
    calc _ ≤ ‖g' - g‖ + ‖conj (1 - ip χ' χ) * g‖ := norm_add_le _ _
      _ = ‖g' - g‖ + ‖(1 - ip χ' χ) * g‖ := by rw [norm_mul, norm_mul, RCLike.norm_conj]
      _ ≤ _ := by linarith
  have b2 : ‖ip (perp (cj χ')) w‖ ≤ ‖j‖ + 2 * ‖E‖ + 2 * ‖n‖ + ‖n'‖ := by
    rw [w2, norm_neg, norm_mul, RCLike.norm_conj, ← norm_mul]
    exact hperp
  have hcl : ‖ip (perp (cj χ')) (cj χ)‖ ≤ δ := by
    have e : ip (perp (cj χ')) (cj χ) = conj (ip (perp χ') (χ - χ')) := by
      simp only [ip_two, cj, perp_zero, perp_one, map_add, map_mul, map_neg, Complex.conj_conj, Pi.sub_apply, map_sub]
      ring
    rw [e, RCLike.norm_conj]
    calc _ ≤ 2 * ‖perp χ'‖ * ‖χ - χ'‖ := norm_ip_le _ _
      _ ≤ 2 * 1 * (δ / 2) := by gcongr
      _ = δ := by ring
  refine (formXY_parts hδ hδ1 (cj_unit hχ) (cj_unit hχ') hcl w).trans ?_
  have ha : (0 : ℝ) ≤ alpha0 := by unfold alpha0; norm_num
  gcongr

end HubbardPlane.Ln
