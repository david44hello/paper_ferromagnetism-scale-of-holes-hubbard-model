-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.Hilbert

/-! # Pairs in a bounded region: comparison with the pair function of Section 5.3

As a function of `𝒰` at fixed `𝒱`, `(𝒰 - 𝒱)² / (4 𝒰) = 𝒰 / 4 - 𝒱 / 2 + 𝒱² / (4 𝒰)` increases by at most `D / 4` if `𝒰` increases
by `D`. So the regularization costs only `D / 4`, and no estimate of the singularity at the Fermi surface is necessary. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

/-- The comparison for numbers. -/
theorem reg_compare {U₀ E₀ m₀ U E m D δ ε B : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hεδ : ε ≤ δ / 2) (hU₀ : 0 < U₀)
    (hE₀ : |E₀| ≤ B) (hD : δ ≤ D) (hD' : D ≤ 2 * δ) (hm : |m - m₀| ≤ ε) (hE : |E - E₀| ≤ ε)
    (hU : |U - (U₀ + D)| ≤ ε) :
    m₀ - (U₀ - E₀) ^ 2 / (4 * U₀) - δ / 2 - (2 * ε + (2 * B + ε) * ε / (2 * δ)) ≤ m - (U - E) ^ 2 / (4 * U) := by
  obtain ⟨a1, a2⟩ := abs_le.1 hE₀
  obtain ⟨b1, b2⟩ := abs_le.1 hm
  obtain ⟨c1, c2⟩ := abs_le.1 hE
  obtain ⟨d1, d2⟩ := abs_le.1 hU
  have hUl : U₀ + δ / 2 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hB : 0 ≤ B := (abs_nonneg _).trans hE₀
  have e : ∀ X F : ℝ, 0 < X → (X - F) ^ 2 / (4 * X) = X / 4 - F / 2 + F ^ 2 / (4 * X) := by
    intro X F hX; field_simp; ring
  rw [e _ _ hU₀, e _ _ hU0]
  have h1 : E ^ 2 ≤ E₀ ^ 2 + (2 * B + ε) * ε := by
    have : E ^ 2 = E₀ ^ 2 + 2 * E₀ * (E - E₀) + (E - E₀) ^ 2 := by ring
    have h2 : E₀ * (E - E₀) ≤ B * ε := by
      calc E₀ * (E - E₀) ≤ |E₀ * (E - E₀)| := le_abs_self _
        _ = |E₀| * |E - E₀| := abs_mul _ _
        _ ≤ B * ε := mul_le_mul hE₀ hE (abs_nonneg _) hB
    have h3 : (E - E₀) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hE 2
    nlinarith
  have h4 : E ^ 2 / (4 * U) ≤ E₀ ^ 2 / (4 * U₀) + (2 * B + ε) * ε / (2 * δ) := by
    have k0 : 0 ≤ (2 * B + ε) * ε := by positivity
    calc E ^ 2 / (4 * U) ≤ (E₀ ^ 2 + (2 * B + ε) * ε) / (4 * U) := div_le_div_of_nonneg_right h1 (by linarith)
      _ = E₀ ^ 2 / (4 * U) + (2 * B + ε) * ε / (4 * U) := add_div _ _ _
      _ ≤ E₀ ^ 2 / (4 * U₀) + (2 * B + ε) * ε / (2 * δ) :=
        add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith))
          (div_le_div_of_nonneg_left k0 (by linarith) (by linarith))
  linarith

theorem sq_norm_close' {H : Type*} [NormedAddCommGroup H] {x y : H} {a c : ℝ} (hy : ‖y‖ ≤ a) (h : ‖x - y‖ ≤ c) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ c * (2 * a + c) := by
  have h1 := (abs_norm_sub_norm_le x y).trans h
  have hc := (norm_nonneg _).trans h
  have hx : ‖x‖ ≤ a + c := by linarith [(abs_le.1 h1).2]
  have e : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
  exact mul_le_mul h1 (by linarith) (by positivity) hc

theorem sq_norm_close {H : Type*} [NormedAddCommGroup H] {x y : H} {A c : ℝ} (hA : 1 ≤ A) (hc1 : c ≤ 1) (hy : ‖y‖ ≤ A)
    (h : ‖x - y‖ ≤ c) : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 3 * A * c := by
  have hc := (norm_nonneg _).trans h
  refine (sq_norm_close' hy h).trans ?_
  nlinarith

theorem near_norms {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : Mom 3 →ₗᵢ[ℝ] H) {A c : ℝ} (hA : 1 ≤ A)
    (hc1 : c ≤ 1) {q : H} {p : Mom 3} (hp : ‖p‖ ≤ A) (hq : ‖q - j p‖ ≤ c) : |‖q‖ ^ 2 - ‖p‖ ^ 2| ≤ 3 * A * c := by
  have := sq_norm_close hA hc1 (by rw [j.norm_map]; exact hp) hq
  rwa [j.norm_map] at this

theorem near_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : Mom 3 →ₗᵢ[ℝ] H) {c : ℝ}
    {q q' : H} {p p' : Mom 3} (hq : ‖q - j p‖ ≤ c) (hq' : ‖q' - j p'‖ ≤ c) : ‖(q - q') - j (p - p')‖ ≤ 2 * c := by
  have : (q - q') - j (p - p') = (q - j p) - (q' - j p') := by rw [map_sub]; abel
  rw [this]; exact (norm_sub_le _ _).trans (by linarith)

theorem near_diff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : Mom 3 →ₗᵢ[ℝ] H) {A c : ℝ} (hA : 1 ≤ A)
    (hc1 : c ≤ 1) {q q' : H} {p p' : Mom 3} (hp : ‖p‖ ≤ A) (hp' : ‖p'‖ ≤ A) (hq : ‖q - j p‖ ≤ c) (hq' : ‖q' - j p'‖ ≤ c) :
    |‖q - q'‖ ^ 2 - ‖p - p'‖ ^ 2| ≤ 12 * A * c := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hq
  have hpp : ‖j (p - p')‖ ≤ 2 * A := by rw [j.norm_map]; exact (norm_sub_le _ _).trans (by linarith)
  have := sq_norm_close' hpp (near_sub j hq hq')
  rw [j.norm_map] at this
  refine this.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hc1 hc0, mul_le_mul_of_nonneg_right hA hc0]

theorem Phi0_sub (p p' : Mom 3) : Phi0 p - Phi0 p' = Real.sqrt theta0 • (p - p') + (rho p - rho p') := by
  unfold rho; module

theorem limit_near_phi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : Mom 3 →ₗᵢ[ℝ] H) {A c : ℝ} (hA : 1 ≤ A)
    (hc1 : c ≤ 1) {q q' : H} {p p' : Mom 3} (hp : ‖p‖ ≤ A) (hp' : ‖p'‖ ≤ A) (hq : ‖q - j p‖ ≤ c) (hq' : ‖q' - j p'‖ ≤ c) :
    |‖Real.sqrt theta0 • (q - q') + (j (rho p) - j (rho p'))‖ ^ 2 - ‖Phi0 p - Phi0 p'‖ ^ 2| ≤ 20 * A * c := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hq
  have hs1 : Real.sqrt theta0 ≤ 1 := Real.sqrt_le_one.2 (by unfold theta0; norm_num)
  have hs0 := Real.sqrt_nonneg theta0
  have hpp : ‖p - p'‖ ≤ 2 * A := (norm_sub_le _ _).trans (by linarith)
  have hV0n : ‖j (Phi0 p - Phi0 p')‖ ≤ 4 * A := by
    rw [j.norm_map, Phi0_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hs0]
    have h1 := norm_sub_le (rho p) (rho p')
    have h2 := norm_rho_le_one p
    have h3 := norm_rho_le_one p'
    have h4 := mul_le_mul_of_nonneg_right hs1 (norm_nonneg (p - p'))
    linarith
  have hd : ‖Real.sqrt theta0 • (q - q') + (j (rho p) - j (rho p')) - j (Phi0 p - Phi0 p')‖ ≤ 2 * c := by
    have h1 : j (Phi0 p - Phi0 p') = Real.sqrt theta0 • j (p - p') + (j (rho p) - j (rho p')) := by
      rw [Phi0_sub, map_add, map_smul, map_sub j (rho p)]
    have h2 : Real.sqrt theta0 • (q - q') + (j (rho p) - j (rho p')) - j (Phi0 p - Phi0 p') =
        Real.sqrt theta0 • ((q - q') - j (p - p')) := by
      rw [h1]; module
    rw [h2, norm_smul, Real.norm_of_nonneg hs0]
    have h3 := mul_le_mul_of_nonneg_right hs1 (norm_nonneg ((q - q') - j (p - p')))
    linarith [near_sub j hq hq']
  have := sq_norm_close' hV0n hd
  rw [j.norm_map] at this
  refine this.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hc1 hc0, mul_le_mul_of_nonneg_right hA hc0]

theorem max_close {x y : ℝ} : |max 0 (1 - x) - max 0 (1 - y)| ≤ |x - y| := by
  have := abs_max_sub_max_le_abs (1 - x) (1 - y) 0
  rwa [max_comm _ 0, max_comm _ 0, sub_sub_sub_cancel_left, abs_sub_comm y] at this

theorem abs_close {x y : ℝ} : abs (|x - 1| - |y - 1|) ≤ |x - y| := by
  have := abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)
  rwa [sub_sub_sub_cancel_right] at this

/-- `𝒰`, `𝒱` and `e_- + e'_-` for `q, q'` close to `j p, j p'`. -/
theorem near_all {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : Mom 3 →ₗᵢ[ℝ] H) (D : ℝ) {A c : ℝ}
    (hA : 1 ≤ A) (hc1 : c ≤ 1) {q q' : H} {p p' : Mom 3} (hp : ‖p‖ ≤ A) (hp' : ‖p'‖ ≤ A) (hq : ‖q - j p‖ ≤ c)
    (hq' : ‖q' - j p'‖ ≤ c) :
    |hU D q q' (j (rho p)) (j (rho p')) - (pairU wSq 1 Phi0 p p' + D)| ≤ 26 * A * c ∧
      |hE q q' - pairE theta0 wSq 1 p p'| ≤ 26 * A * c ∧
      |max 0 (1 - ‖q‖ ^ 2) + max 0 (1 - ‖q'‖ ^ 2) - (negE wSq 1 p + negE wSq 1 p')| ≤ 26 * A * c := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hq
  have hAc : 0 ≤ A * c := by positivity
  have n1 := near_norms j hA hc1 hp hq
  have n2 := near_norms j hA hc1 hp' hq'
  have n3 := near_diff j hA hc1 hp hp' hq hq'
  have n4 := limit_near_phi j hA hc1 hp hp' hq hq'
  obtain ⟨u1, u2⟩ := abs_le.1 (abs_close.trans n1)
  obtain ⟨u3, u4⟩ := abs_le.1 (abs_close.trans n2)
  obtain ⟨m1, m2⟩ := abs_le.1 (max_close.trans n1)
  obtain ⟨m3, m4⟩ := abs_le.1 (max_close.trans n2)
  obtain ⟨a1, a2⟩ := abs_le.1 n1
  obtain ⟨a3, a4⟩ := abs_le.1 n2
  obtain ⟨a5, a6⟩ := abs_le.1 n3
  obtain ⟨a7, a8⟩ := abs_le.1 n4
  refine ⟨?_, ?_, ?_⟩
  · rw [hU, pairU, wSq, wSq, abs_le]
    constructor <;> linarith
  · rw [hE, pairE, wSq, wSq, wSq, theta0, abs_le]
    constructor <;> linarith
  · rw [negE, negE, wSq, wSq, abs_le]
    constructor <;> linarith

theorem pairE_le {A : ℝ} (hA : 1 ≤ A) {p p' : Mom 3} (hp : ‖p‖ ≤ A) (hp' : ‖p'‖ ≤ A) :
    |pairE theta0 wSq 1 p p'| ≤ 8 * A ^ 2 := by
  have hpp : ‖p - p'‖ ≤ 2 * A := (norm_sub_le _ _).trans (by linarith)
  have b1 : ‖p‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have b2 : ‖p'‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp' 2
  have b3 : ‖p - p'‖ ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpp 2
  have b4 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have c1 := sq_nonneg ‖p‖
  have c2 := sq_nonneg ‖p'‖
  have c3 := sq_nonneg ‖p - p'‖
  rw [mul_pow] at b3
  rw [pairE, wSq, wSq, wSq, theta0, abs_le]
  constructor <;> linarith

theorem pairU_pos {p p' : Mom 3} (hp : ‖p‖ ≠ 1) : 0 < pairU wSq 1 Phi0 p p' := by
  refine lt_of_lt_of_le ?_ (lemma_5_4 p p')
  have h1 : wSq p - 1 ≠ 0 := by
    intro h
    apply hp
    have : ‖p‖ ^ 2 = 1 := by unfold wSq at h; linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have := abs_pos.2 h1
  have := abs_nonneg (wSq p' - 1)
  linarith

/-- If `q, q'` are close to `j p, j p'`, then the regularized `𝒰` is at least `δ / 2`, and `β` is at least `β₀(p, p') - δ / 2 - ε'`,
except for the pairs with both points on the Fermi surface. -/
theorem hB_near (A δ ε' : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ) (hε' : 0 < ε') : ∃ ε : ℝ, 0 < ε ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : Mom 3 →ₗᵢ[ℝ] H) (D : ℝ) (q q' : H) (p p' : Mom 3),
      ‖p‖ ≤ A → ‖p'‖ ≤ A → ‖q - j p‖ ≤ ε → ‖q' - j p'‖ ≤ ε → δ ≤ D → D ≤ 2 * δ →
      δ / 2 ≤ hU D q q' (j (rho p)) (j (rho p')) ∧
        (‖p‖ ≠ 1 → pairBeta theta0 wSq 1 Phi0 p p' - δ / 2 - ε' ≤ hB D q q' (j (rho p)) (j (rho p'))) := by
  set G := 2 + (2 * (8 * A ^ 2) + 1) / (2 * δ) with hG
  have hG0 : 0 < G := by positivity
  obtain ⟨ε₂, hε₂0, hε₂δ, hε₂1, hε₂G⟩ : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ δ / 2 ∧ ε₂ ≤ 1 ∧ ε₂ * G ≤ ε' := by
    refine ⟨min (δ / 2) (min 1 (ε' / G)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ hG0]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₂ / (26 * A), by positivity, ?_⟩
  intro H _ _ j D q q' p p' hp hp' hq hq' hD hD'
  have hcA : 26 * A * (ε₂ / (26 * A)) = ε₂ := by field_simp
  have hc1 : ε₂ / (26 * A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨hU, hE, hm⟩ := near_all j D hA hc1 hp hp' hq hq'
  rw [hcA] at hU hE hm
  constructor
  · obtain ⟨a1, a2⟩ := abs_le.1 hU
    have h0 : 0 ≤ 0.134 * (|wSq p - 1| + |wSq p' - 1|) := by positivity
    linarith [lemma_5_4 p p']
  · intro hp1
    have key := reg_compare hδ hε₂0.le hε₂δ (pairU_pos hp1) (pairE_le hA hp hp') hD hD' hm hE hU
    have hlast : 2 * ε₂ + (2 * (8 * A ^ 2) + ε₂) * ε₂ / (2 * δ) ≤ ε' := by
      refine le_trans ?_ hε₂G
      rw [hG, mul_add, mul_comm ε₂ 2, ← mul_div_assoc]
      refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by linarith))
      nlinarith
    rw [pairBeta, hB]
    linarith

end HubbardTexture
