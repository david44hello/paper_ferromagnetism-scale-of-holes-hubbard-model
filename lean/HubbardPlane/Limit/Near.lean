-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Hilbert
public import HubbardPlane.Limit.Compare
public import HubbardPlane.Pair.Certificate

/-! # Pairs in a bounded region: comparison with the pair function of Section 5.5

With `N = 2 F + 2 b - G` and `E = D - N` one has `β = F / 2 - (D - E)² / (8 D)`. As a function of `D` at fixed `E`, the last term
increases by at most `d / 8` if `D` increases by `d`. So the regularization costs only `d / 8`, and no estimate of the
singularity at the Fermi surface is necessary. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `|⟨x, x'⟩ - ⟨y, y'⟩| ≤ c (2 a + c)` for vectors with `‖y‖, ‖y'‖ ≤ a` and distances at most `c`. -/
theorem inner_close {x x' y y' : H} {a c : ℝ} (hy : ‖y‖ ≤ a) (hy' : ‖y'‖ ≤ a) (h : ‖x - y‖ ≤ c) (h' : ‖x' - y'‖ ≤ c) :
    |inner ℝ x x' - inner ℝ y y'| ≤ c * (2 * a + c) := by
  have hc := (norm_nonneg _).trans h
  have ha := (norm_nonneg _).trans hy
  have e : inner ℝ x x' - inner ℝ y y' = inner ℝ (x - y) (x' - y') + inner ℝ (x - y) y' + inner ℝ y (x' - y') := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have h1 := (abs_real_inner_le_norm (x - y) (x' - y')).trans (mul_le_mul h h' (norm_nonneg _) hc)
  have h2 := (abs_real_inner_le_norm (x - y) y').trans (mul_le_mul h hy' (norm_nonneg _) hc)
  have h3 := (abs_real_inner_le_norm y (x' - y')).trans (mul_le_mul hy h' (norm_nonneg _) ha)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans (le_of_eq (by ring)))

/-- The functions of Section 5.5 in terms of `p - ρ(p)`. -/
theorem pairD_rho (p p' : Mom 2) : pairD wSq 1 (Phi0 theta0) p p' = (|‖p‖ ^ 2 - 1| + |‖p'‖ ^ 2 - 1|) / 2 -
    theta0 / 2 * (‖p - rho p‖ ^ 2 + ‖p' - rho p'‖ ^ 2 - inner ℝ (p - rho p) (p' - rho p')) := by
  have hs : Real.sqrt (theta0 / 2) ^ 2 = theta0 / 2 := Real.sq_sqrt (by norm_num [theta0])
  have h0 := Real.sqrt_nonneg (theta0 / 2)
  rw [pairD, Phi0_rho, Phi0_rho, norm_smul, norm_smul, Real.norm_of_nonneg h0, inner_smul_left, inner_smul_right, mul_pow, mul_pow,
    hs, wSq, wSq]
  simp only [conj_trivial]
  linear_combination inner ℝ (p - rho p) (p' - rho p') * hs

/-- See `pairD_rho`. -/
theorem pairBG_rho (p p' : Mom 2) : 2 * pairB theta0 wSq p p' - pairG (Phi0 theta0) p p' =
    theta0 / 4 * (‖p - p'‖ ^ 2 - ‖(p - rho p) - (p' - rho p')‖ ^ 2) := by
  have hs : Real.sqrt (theta0 / 2) ^ 2 = theta0 / 2 := Real.sq_sqrt (by norm_num [theta0])
  have h0 := Real.sqrt_nonneg (theta0 / 2)
  rw [pairB, pairG, Phi0_rho, Phi0_rho, ← smul_sub, norm_smul, Real.norm_of_nonneg h0, mul_pow, hs, wSq]
  ring

theorem near_norms (j : Mom 2 →ₗᵢ[ℝ] H) {A c : ℝ} (hA : 1 ≤ A) (hc1 : c ≤ 1) {q : H} {p : Mom 2} (hp : ‖p‖ ≤ A)
    (hq : ‖q - j p‖ ≤ c) : |‖q‖ ^ 2 - ‖p‖ ^ 2| ≤ 3 * A * c := by
  have := sq_norm_close hA hc1 (by rw [j.norm_map]; exact hp) hq
  rwa [j.norm_map] at this

/-- `d`, `F` and `2 b - G` for `q, q'` close to `j p, j p'`. -/
theorem near_all (j : Mom 2 →ₗᵢ[ℝ] H) (d : ℝ) {A c : ℝ} (hA : 1 ≤ A) (hc1 : c ≤ 1) {q q' : H} {p p' : Mom 2} (hp : ‖p‖ ≤ A)
    (hp' : ‖p'‖ ≤ A) (hq : ‖q - j p‖ ≤ c) (hq' : ‖q' - j p'‖ ≤ c) :
    |hU d q q' (j (rho p)) (j (rho p')) - (pairD wSq 1 (Phi0 theta0) p p' + d)| ≤ 8 * (A * c) ∧
      |hF q q' - pairF wSq 1 p p'| ≤ 3 * (A * c) ∧
      |hM q q' (j (rho p)) (j (rho p')) - (2 * pairB theta0 wSq p p' - pairG (Phi0 theta0) p p')| ≤ 5 * (A * c) := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hq
  have hcc : c * c ≤ A * c := mul_le_mul_of_nonneg_right (hc1.trans hA) hc0
  have g1 : ‖p - rho p‖ ≤ 2 * A := (norm_sub_le _ _).trans (by linarith [norm_rho_le_one p])
  have g2 : ‖p' - rho p'‖ ≤ 2 * A := (norm_sub_le _ _).trans (by linarith [norm_rho_le_one p'])
  have j1 : ‖j (p - rho p)‖ ≤ 2 * A := by rw [j.norm_map]; exact g1
  have j2 : ‖j (p' - rho p')‖ ≤ 2 * A := by rw [j.norm_map]; exact g2
  have x1 : ‖(q - j (rho p)) - j (p - rho p)‖ ≤ c := by
    rw [map_sub, sub_sub_sub_cancel_right]; exact hq
  have x2 : ‖(q' - j (rho p')) - j (p' - rho p')‖ ≤ c := by
    rw [map_sub, sub_sub_sub_cancel_right]; exact hq'
  -- the squares
  have n1 := near_norms j hA hc1 hp hq
  have n2 := near_norms j hA hc1 hp' hq'
  have s1 := sq_norm_close' j1 x1
  have s2 := sq_norm_close' j2 x2
  have s3 := inner_close j1 j2 x1 x2
  rw [j.norm_map] at s1 s2
  rw [j.inner_map_map] at s3
  -- the differences
  have y1 : ‖(q - q') - j (p - p')‖ ≤ 2 * c := by
    have e : (q - q') - j (p - p') = (q - j p) - (q' - j p') := by rw [map_sub]; abel
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  have y2 : ‖((q - j (rho p)) - (q' - j (rho p'))) - j ((p - rho p) - (p' - rho p'))‖ ≤ 2 * c := by
    have e : ((q - j (rho p)) - (q' - j (rho p'))) - j ((p - rho p) - (p' - rho p')) = (q - j p) - (q' - j p') := by
      simp only [map_sub]; abel
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  have k1 : ‖j (p - p')‖ ≤ 2 * A := by rw [j.norm_map]; exact (norm_sub_le _ _).trans (by linarith)
  have k2 : ‖j ((p - rho p) - (p' - rho p'))‖ ≤ 4 * A := by rw [j.norm_map]; exact (norm_sub_le _ _).trans (by linarith)
  have s4 := sq_norm_close' k1 y1
  have s5 := sq_norm_close' k2 y2
  rw [j.norm_map] at s4 s5
  obtain ⟨u1, u2⟩ := abs_le.1 (abs_close.trans n1)
  obtain ⟨u3, u4⟩ := abs_le.1 (abs_close.trans n2)
  obtain ⟨m1, m2⟩ := abs_le.1 (max_close.trans n1)
  obtain ⟨m3, m4⟩ := abs_le.1 (max_close.trans n2)
  obtain ⟨a1, a2⟩ := abs_le.1 s1
  obtain ⟨a3, a4⟩ := abs_le.1 s2
  obtain ⟨a5, a6⟩ := abs_le.1 s3
  obtain ⟨a7, a8⟩ := abs_le.1 s4
  obtain ⟨a9, a10⟩ := abs_le.1 s5
  refine ⟨?_, ?_, ?_⟩
  · rw [hU, pairD_rho, theta0, abs_le]
    constructor <;> linarith
  · rw [hF, pairF, negE, negE, wSq, wSq, abs_le]
    constructor <;> linarith
  · rw [hM, pairBG_rho, theta0, abs_le]
    constructor <;> linarith

/-- `D₀` and `N₀ = 2 F + 2 b - G` are bounded for points in a ball. -/
theorem near_bound {A : ℝ} (hA : 1 ≤ A) {p p' : Mom 2} (hp : ‖p‖ ≤ A) (hp' : ‖p'‖ ≤ A) :
    |pairD wSq 1 (Phi0 theta0) p p' -
      (2 * pairF wSq 1 p p' + 2 * pairB theta0 wSq p p' - pairG (Phi0 theta0) p p')| ≤ 12 * A ^ 2 := by
  have b0 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have g1 : ‖p - rho p‖ ≤ 2 * A := (norm_sub_le _ _).trans (by linarith [norm_rho_le_one p])
  have g2 : ‖p' - rho p'‖ ≤ 2 * A := (norm_sub_le _ _).trans (by linarith [norm_rho_le_one p'])
  have b1 : ‖p‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have b2 : ‖p'‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp' 2
  have b3 : ‖p - p'‖ ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  have b4 : ‖p - rho p‖ ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) g1 2
  have b5 : ‖p' - rho p'‖ ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) g2 2
  have b6 : ‖(p - rho p) - (p' - rho p')‖ ^ 2 ≤ (4 * A) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  obtain ⟨b7, b8⟩ := abs_le.1 ((abs_real_inner_le_norm (p - rho p) (p' - rho p')).trans
    (mul_le_mul g1 g2 (norm_nonneg _) (by linarith)))
  have e1 : |‖p‖ ^ 2 - 1| ≤ A ^ 2 := abs_le.2 ⟨by linarith [sq_nonneg ‖p‖], by linarith⟩
  have e2 : |‖p'‖ ^ 2 - 1| ≤ A ^ 2 := abs_le.2 ⟨by linarith [sq_nonneg ‖p'‖], by linarith⟩
  have f1 : max 0 (1 - ‖p‖ ^ 2) ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg ‖p‖])
  have f2 : max 0 (1 - ‖p'‖ ^ 2) ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg ‖p'‖])
  have f3 := le_max_left 0 (1 - ‖p‖ ^ 2)
  have f4 := le_max_left 0 (1 - ‖p'‖ ^ 2)
  have e3 := abs_nonneg (‖p‖ ^ 2 - 1)
  have e4 := abs_nonneg (‖p'‖ ^ 2 - 1)
  have hG := pairBG_rho p p'
  have e : 2 * pairF wSq 1 p p' + 2 * pairB theta0 wSq p p' - pairG (Phi0 theta0) p p' =
      (max 0 (1 - ‖p‖ ^ 2) + max 0 (1 - ‖p'‖ ^ 2)) + theta0 / 4 * (‖p - p'‖ ^ 2 - ‖(p - rho p) - (p' - rho p')‖ ^ 2) := by
    rw [← hG, pairF, negE, negE, wSq, wSq]; ring
  rw [mul_pow] at b3 b4 b5 b6
  have h1 := sq_nonneg ‖p - p'‖
  have h2 := sq_nonneg ‖p - rho p‖
  have h3 := sq_nonneg ‖p' - rho p'‖
  have h4 := sq_nonneg ‖(p - rho p) - (p' - rho p')‖
  have h5 : 2 * A * (2 * A) = 4 * A ^ 2 := by ring
  rw [h5] at b7 b8
  rw [e, pairD_rho, theta0, abs_le]
  constructor <;> linarith

theorem pairD_pos {p p' : Mom 2} (hp : ‖p‖ ≠ 1) : 0 < pairD wSq 1 (Phi0 theta0) p p' := by
  refine lt_of_lt_of_le ?_ (lemma_5_5.2 p p')
  have h1 : ‖p‖ ^ 2 - 1 ≠ 0 := by
    intro h
    exact hp ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith))
  have := abs_pos.2 h1
  have := abs_nonneg (‖p'‖ ^ 2 - 1)
  linarith

/-- If `q, q'` are close to `j p, j p'`, then the regularized `D` is at least `δ / 2`, and `β` is at least `β₀(p, p') - δ / 2 - ε'`,
except for the pairs with both points on the Fermi surface. -/
theorem hB_near (A δ ε' : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ) (hε' : 0 < ε') : ∃ ε : ℝ, 0 < ε ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : Mom 2 →ₗᵢ[ℝ] H) (d : ℝ) (q q' : H) (p p' : Mom 2),
      ‖p‖ ≤ A → ‖p'‖ ≤ A → ‖q - j p‖ ≤ ε → ‖q' - j p'‖ ≤ ε → δ ≤ d → d ≤ 2 * δ →
      δ / 2 ≤ hU d q q' (j (rho p)) (j (rho p')) ∧
        (‖p‖ ≠ 1 → pairBeta theta0 wSq 1 (Phi0 theta0) p p' - δ / 2 - ε' ≤ hB d q q' (j (rho p)) (j (rho p'))) := by
  set G := 2 + (2 * (12 * A ^ 2) + 1) / (2 * δ) with hG
  have hG0 : 0 < G := by positivity
  obtain ⟨ε₂, hε₂0, hε₂δ, hε₂1, hε₂G⟩ : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ δ / 2 ∧ ε₂ ≤ 1 ∧ ε₂ * G ≤ ε' := by
    refine ⟨min (δ / 2) (min 1 (ε' / G)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ hG0]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₂ / (20 * A), by positivity, ?_⟩
  intro H _ _ j d q q' p p' hp hp' hq hq' hd hd'
  have hcA : A * (ε₂ / (20 * A)) = ε₂ / 20 := by field_simp
  have hc1 : ε₂ / (20 * A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨kU, kF, kM⟩ := near_all j d hA hc1 hp hp' hq hq'
  rw [hcA] at kU kF kM
  obtain ⟨a1, a2⟩ := abs_le.1 kU
  obtain ⟨a3, a4⟩ := abs_le.1 kF
  obtain ⟨a5, a6⟩ := abs_le.1 kM
  constructor
  · have h0 : 0 ≤ 0.025 * (|‖p‖ ^ 2 - 1| + |‖p'‖ ^ 2 - 1|) := by positivity
    linarith [lemma_5_5.2 p p']
  · intro hp1
    set U := hU d q q' (j (rho p)) (j (rho p'))
    set N := 2 * hF q q' + hM q q' (j (rho p)) (j (rho p')) + d with hN
    set U₀ := pairD wSq 1 (Phi0 theta0) p p'
    set N₀ := 2 * pairF wSq 1 p p' + 2 * pairB theta0 wSq p p' - pairG (Phi0 theta0) p p' with hN₀
    have key := reg_compare (E₀ := U₀ - N₀) (E := U - N) (m₀ := pairF wSq 1 p p') (m := hF q q') hδ hε₂0.le hε₂δ (pairD_pos hp1)
      (near_bound hA hp hp') hd hd' (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by rw [hN, hN₀]; linarith, by rw [hN, hN₀]; linarith⟩) (kU.trans (by linarith))
    have hlast : 2 * ε₂ + (2 * (12 * A ^ 2) + ε₂) * ε₂ / (2 * δ) ≤ ε' := by
      refine le_trans ?_ hε₂G
      rw [hG, mul_add, mul_comm ε₂ 2, ← mul_div_assoc]
      refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by linarith))
      nlinarith
    rw [sub_sub_cancel, sub_sub_cancel] at key
    have e : ∀ x y : ℝ, x ^ 2 / (4 * y) = 2 * (x ^ 2 / (8 * y)) := by
      intro x y
      rw [show 8 * y = 2 * (4 * y) by ring, ← div_div, div_right_comm]; ring
    rw [e, e] at key
    rw [pairBeta, hB]
    linarith

end HubbardPlane
