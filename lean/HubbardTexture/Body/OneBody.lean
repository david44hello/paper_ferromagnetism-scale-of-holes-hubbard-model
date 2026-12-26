-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Body.FlipStep
public import HubbardTexture.Body.Geo
public import HubbardTexture.Body.Dir

/-! # The energy of one hole for fixed positions of the others (equation (A.9)) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body

open Classical in
/-- The bracket of equation (A.8) for one label and one `Y`. -/
def bracket {L : ℕ} [NeZero L] (b : ℕ) (κ δ w β₁ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ) : ℝ :=
  freeE l v ω β - (1 - δ) * kap0 * dipE b l v Y ω β +
    w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
    β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) +
    alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2

open Classical in
/-- What Lemma A.6 has on the right side for all lines in the three directions. -/
private lemma line_sum {L : ℕ} [NeZero L] (b : ℕ) (hb : 1 ≤ b) (κ w β₁ : ℝ) (hw : 0 ≤ w) (hβ₁ : 0 ≤ β₁) (l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β M : T3 L → ℂ) (hβ : ∀ y, Flipped l v ω y → β y = 0)
    (hM : NearFlips b l v Y ω β M) :
    ∑ a, (∑ x, (if WeakB κ l v Y ω a x then w else if DropS b κ l v Y ω a x then 0 else 1) *
          ‖M (x + ee a) - bondPhase l v ω a x * M x‖ ^ 2 +
        β₁ / 3 * (∑ x, if DropS b κ l v Y ω a x ∨ DropS b κ l v Y ω a (x - ee a) then ‖M x‖ ^ 2 else 0) +
        ∑ x, alpha3 * potV κ l v Y ω a x * ‖M x‖ ^ 2) ≤
      freeStarE b l v Y ω M +
        w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
        β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) +
        alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖M x‖ ^ 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) (le_of_eq ?_)
  · unfold freeStarE
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h0 : 0 ≤ (if freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
        (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) then ‖M (x + ee a) - M x‖ ^ 2 else 0) := by
      split_ifs <;> positivity
    by_cases hW : WeakB κ l v Y ω a x
    · obtain ⟨h1, h2⟩ := weak_end b hb κ l v Y ω β M hM a x hW
      have e : ‖M (x + ee a) - bondPhase l v ω a x * M x‖ ^ 2 = ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 := by
        rw [h1, h2]
      rw [ite_eq_left hW, ite_eq_left hW, e]
      linarith
    · rw [ite_eq_right hW, ite_eq_right hW, mul_zero, add_zero]
      by_cases hD : DropS b κ l v Y ω a x
      · rw [ite_eq_left hD, zero_mul]
        exact h0
      · obtain ⟨h1, h2⟩ := (bond_cases b hb κ l v Y ω a x).2 hW hD
        have h3 : bondPhase l v ω a x = 1 := by
          unfold bondPhase
          exact ite_eq_left h2
        rw [ite_eq_right hD, ite_eq_left h1, h3, one_mul, one_mul]
  · have h1 : ∀ a ∈ (Finset.univ : Finset (Fin 3)), β₁ / 3 * (∑ x, if DropS b κ l v Y ω a x ∨ DropS b κ l v Y ω a (x - ee a)
        then ‖M x‖ ^ 2 else 0) ≤ β₁ / 3 * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) := by
      intro a _
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
      by_cases hD : DropS b κ l v Y ω a x ∨ DropS b κ l v Y ω a (x - ee a)
      · rw [ite_eq_left hD]
        by_cases h0 : M x = 0
        · rw [h0, norm_zero, zero_pow two_ne_zero]
          split_ifs <;> positivity
        · obtain ⟨h2, h3⟩ := drop_end b hb κ l v Y ω β M hβ hM a x hD h0
          rw [ite_eq_left h2, h3]
      · rw [ite_eq_right hD]
        split_ifs <;> positivity
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

private lemma prod_le {δ p q r : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (1 + p * δ) * (1 + q * δ) * (1 + r * δ) ≤ 1 + ((1 + p) * (1 + q) * (1 + r) - 1) * δ := by
  have h2 : δ ^ 2 ≤ δ := by nlinarith
  have h3 : δ ^ 3 ≤ δ := by nlinarith [sq_nonneg δ]
  have a1 : (p * q + p * r + q * r) * δ ^ 2 ≤ (p * q + p * r + q * r) * δ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have a2 : p * q * r * δ ^ 3 ≤ p * q * r * δ := mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-- The last step: `X` is the energy on the bonds of `freeStarE`, `E` the free energy, `E₁` the free energy without the
dipoles, `R` the other three terms, `S` the sum over the lines, and `J` the error of the comparison. -/
private lemma one_arith {δ p q r X E E₁ R S J Q t N : ℝ} (hδ : 0 < δ) (hδ8 : δ < 1 / 8) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hX : 0 ≤ X) (hE : 0 ≤ E) (hR : 0 ≤ R) (ht : 0 ≤ t) (hN : 0 ≤ N)
    (h1 : (1 - δ) * X + δ / 4 * E ≤ E₁) (h2 : S ≤ X + δ / 16 * E + (1 + r * δ) * R)
    (h3 : Q ≤ (1 + p * δ) * (1 + q * δ) * S + J) (h4 : J ≤ δ ^ 2 / 4 * E + 2 * δ * t * N) {C : ℝ}
    (hC : C = (1 + p) * (1 + q) * (3 + r) + 8) :
    0 ≤ E₁ + R ∧ Q ≤ (1 + C * δ) * (E₁ + R) + C * δ * t * N := by
  have hE₁ : 0 ≤ E₁ := le_trans (by nlinarith [mul_nonneg hδ.le hE, mul_nonneg hδ.le hX]) h1
  have hδE : δ / 4 * E ≤ E₁ := by nlinarith
  have hS : S ≤ (1 + (2 + r) * δ) * (E₁ + R) := by
    have h5 : X + δ / 16 * E ≤ (1 + 2 * δ) * E₁ := by
      have h6 : (1 + 2 * δ) * ((1 - δ) * X + δ / 4 * E) ≤ (1 + 2 * δ) * E₁ := mul_le_mul_of_nonneg_left h1 (by linarith)
      have h7 : X ≤ (1 + 2 * δ) * (1 - δ) * X := le_mul_of_one_le_left hX (by nlinarith)
      have h8 : δ / 16 * E ≤ (1 + 2 * δ) * (δ / 4 * E) := by nlinarith [mul_nonneg hδ.le hE, mul_nonneg hδ.le (mul_nonneg hδ.le hE)]
      linarith
    nlinarith [mul_nonneg (mul_nonneg hr hδ.le) hE₁, mul_nonneg hδ.le hR]
  have hJ : δ ^ 2 / 4 * E ≤ δ * (E₁ + R) := by
    have := mul_le_mul_of_nonneg_left hδE hδ.le
    nlinarith [mul_nonneg hδ.le hR]
  have hP := prod_le (r := 2 + r) hδ.le (by linarith) hp hq (by linarith)
  have hB : 0 ≤ E₁ + R := by linarith
  have h9 : (1 + p * δ) * (1 + q * δ) * S ≤ (1 + p * δ) * (1 + q * δ) * ((1 + (2 + r) * δ) * (E₁ + R)) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have h10 := mul_le_mul_of_nonneg_right hP hB
  have h11 : 0 ≤ δ * t * N := by positivity
  have h12 : 0 ≤ (1 + p) * (1 + q) * (3 + r) := by positivity
  refine ⟨hB, ?_⟩
  have h13 : 2 * δ * t * N ≤ C * δ * t * N := by
    have : 2 * (δ * t * N) ≤ C * (δ * t * N) := mul_le_mul_of_nonneg_right (by linarith) h11
    linarith
  have h14 : (1 + ((1 + p) * (1 + q) * (1 + (2 + r)) - 1) * δ) * (E₁ + R) + δ * (E₁ + R) ≤ (1 + C * δ) * (E₁ + R) := by
    rw [hC, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hB
  linarith

set_option maxHeartbeats 1000000 in
/-- **Equation (A.9)** for one label and one `Y`. -/
theorem one_body : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (Cw : ℝ), 1 ≤ b ∧ 0 < Cw ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε₀ C₂ : ℝ, 0 < ε₀ ∧ 0 < C₂ ∧
    ∀ (ε w β₁ : ℝ) (s₀ l L : ℕ) [NeZero L] (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ),
      0 < ε → ε ≤ ε₀ → 1 ≤ s₀ → 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 → 2 ^ (n₀ + 2) * s₀ ≤ L → C₂ ≤ l → C₂ * l ≤ L →
      0 < w → w ≤ 1 → Cw ≤ w * l → C₂ * ε * l ≤ 1 → C₂ * ε ≤ β₁ → (∀ x, Flipped l v ω x → β x = 0) →
      0 ≤ bracket b κ δ w β₁ l v Y ω β ∧
      torQbar n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * β x) ≤
        (1 + C * δ) * bracket b κ δ w β₁ l v Y ω β + C * δ * ε ^ 2 * ∑ x, ‖β x‖ ^ 2 := by
  classical
  obtain ⟨κg, hκg, hgeo⟩ := geo_field
  obtain ⟨Cd, hCd, hdir⟩ := dir_step
  obtain ⟨Cf, hCf, hflip⟩ := flip_step
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (1 + 12) * (1 + Cd) * (3 + Cf) + 8 := ⟨_, rfl⟩
  have hC8 : 8 ≤ C := by
    have : 0 ≤ (1 + 12) * (1 + Cd) * (3 + Cf) := by positivity
    linarith
  refine ⟨C, by linarith, ?_⟩
  intro δ hδ hδC
  have hδ8 : δ < 1 / 8 := hδC.trans_le (one_div_le_one_div_of_le (by norm_num) hC8)
  obtain ⟨n₀, hn₀, hdir⟩ := hdir δ hδ hδ8
  obtain ⟨b₀, hflip⟩ := hflip δ hδ hδ8
  refine ⟨n₀, hn₀, ?_⟩
  intro A hA
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 500 / δ * A := ⟨_, rfl⟩
  have hδ500 : 500 ≤ 500 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hH1 : 500 ≤ H := by
    rw [hH]
    exact hδ500.trans (le_mul_of_one_le_right (by linarith) hA)
  have hH0 : 0 < H := by linarith
  obtain ⟨b, hb₀, hb1, hbH⟩ : ∃ b : ℕ, b₀ ≤ b ∧ 1 ≤ b ∧ 3 * H ≤ b := by
    refine ⟨max b₀ (max 1 ⌈3 * H⌉₊), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_right 1 ⌈3 * H⌉₊).trans (le_max_right b₀ _)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  obtain ⟨Cb, hCb, hflip⟩ := hflip b hb₀ hb1
  refine ⟨b, Cd / δ ^ 2, hb1, by positivity, min κg (δ / (3 * H)), lt_min hκg (by positivity), ?_⟩
  intro κ hκ hκκ
  have hκ1 : κ ≤ κg := hκκ.trans (min_le_left _ _)
  have hκ2 : κ * (3 * H) ≤ δ := (le_div_iff₀ (by positivity)).1 (hκκ.trans (min_le_right _ _))
  have hκδ : 2 * κ ≤ δ := (by linarith [mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ 3 * H) hκ.le] : 2 * κ ≤ δ)
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 8 * b + 4 + 16 * Cb / δ + H + 3 * (Cd / δ ^ 2 * H) := ⟨_, rfl⟩
  have t1 : 0 < 16 * Cb / δ := by positivity
  have t2 : 0 < 3 * (Cd / δ ^ 2 * H) := by positivity
  have hC20 : 0 < C₂ := by rw [hC₂]; positivity
  have hCb4 : 8 * (b : ℝ) + 4 ≤ C₂ := by linarith
  have hCH : H ≤ C₂ := by linarith
  have hCc : 16 * Cb / δ ≤ C₂ := by linarith
  have hCd' : 3 * (Cd / δ ^ 2 * H) ≤ C₂ := by linarith
  have hC21 : C₂ ≤ C₂ ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  clear hC₂
  refine ⟨min 1 (δ ^ 2 / (12 * H * Cb)), C₂, lt_min one_pos (by positivity), hC20, ?_⟩
  intro ε w β₁ s₀ l L _ v Y ω β hε hεε hs₀ hsA hL hl hlL hw hw1 hwl hεl hεβ hβ
  have hε1 : ε ≤ 1 := hεε.trans (min_le_left _ _)
  have hε2 : ε * (12 * H * Cb) ≤ δ ^ 2 := (le_div_iff₀ (by positivity)).1 (hεε.trans (min_le_right _ _))
  have hεs : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1 two_ne_zero
  have hl4 : (4 : ℝ) ≤ l := by linarith
  have hl4' : 4 ≤ l := by exact_mod_cast hl4
  have hl0 : (0 : ℝ) < l := by linarith
  have h4l : 4 * l ≤ L := by
    have : (4 : ℝ) * l ≤ L := le_trans (mul_le_mul_of_nonneg_right (by linarith) hl0.le) hlL
    exact_mod_cast this
  have h8b : 8 * b + 4 ≤ L := by
    have h1 : (8 * (b : ℝ) + 4) ≤ C₂ * l := hCb4.trans (le_mul_of_one_le_right hC20.le (by linarith))
    have : (8 * (b : ℝ) + 4) ≤ L := h1.trans hlL
    exact_mod_cast this
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le (by positivity) hεβ
  obtain ⟨Λ₀, hΛ⟩ : ∃ Λ₀ : ℝ, Λ₀ = H * ε ^ 2 := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ₀ := by rw [hΛ]; positivity
  have hΛl : Λ₀ * (l : ℝ) ^ 2 ≤ 1 := by
    have h1 : (C₂ * ε * l) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hεl
    have h2 : H ≤ C₂ ^ 2 := hCH.trans hC21
    have h3 : H * (ε ^ 2 * (l : ℝ) ^ 2) ≤ C₂ ^ 2 * (ε ^ 2 * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [hΛ]
    linarith
  have hΛ1 : Λ₀ ≤ 1 := (le_mul_of_one_le_right hΛ0.le (one_le_pow₀ (by linarith))).trans hΛl
  have hΛs : Cd / δ ^ 2 * Real.sqrt Λ₀ ≤ β₁ / 3 := by
    have h1 : Real.sqrt Λ₀ ≤ H * ε := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [hΛ, mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) two_ne_zero) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Cd / δ ^ 2)
    have h3 : 3 * (Cd / δ ^ 2 * H) * ε ≤ C₂ * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    linarith
  obtain ⟨M, hM, hM1, hM2, hM3⟩ := hflip κ L l v Y ω β h8b (by omega) (by omega) hβ
  have hEn := freeE_nonneg l v ω β
  -- the lines in one direction
  have hline : ∀ a, scaleAvg n₀ s₀ (torQ (cbar l v ω) (fun x i => cbar l v ω x i * β x) a) ≤
      (1 + 12 * δ) * (1 + Cd * δ) * (∑ x, (if WeakB κ l v Y ω a x then w else if DropS b κ l v Y ω a x then 0 else 1) *
          ‖M (x + ee a) - bondPhase l v ω a x * M x‖ ^ 2 +
        β₁ / 3 * (∑ x, if DropS b κ l v Y ω a x ∨ DropS b κ l v Y ω a (x - ee a) then ‖M x‖ ^ 2 else 0) +
        ∑ x, alpha3 * potV κ l v Y ω a x * ‖M x‖ ^ 2) + Λ₀ * (∑ x, ‖M x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2) := by
    intro a
    obtain ⟨χt, ϑ, hχt, hdiff, hbond⟩ := hgeo κ L l v Y ω a hκ hκ1 (by omega) h4l
    have hcell : ∀ x, ¬DropS b κ l v Y ω a x →
        cellIdx l v x = cellIdx l v (x + ee a) ∨ WeakWall κ l v Y ω (cellIdx l v x) (cellIdx l v (x + ee a)) := by
      intro x hx
      by_cases hW : WeakB κ l v Y ω a x
      · exact Or.inr hW.2.2.2
      · exact Or.inl ((bond_cases b hb1 κ l v Y ω a x).2 hW hx).2
    obtain ⟨h, hh⟩ := hdir L a s₀ l (bondPhase l v ω a) M (WeakB κ l v Y ω a) (DropS b κ l v Y ω a) χt ϑ
      (fun x => alpha3 * potV κ l v Y ω a x) κ w (β₁ / 3) Λ₀ hs₀ hL (bondPhase_unit l v ω a) (by omega) h4l hκ.le hκδ hw hw1
      (by positivity) hΛ0 hΛ1 (fun x => (bond_cases b hb1 κ l v Y ω a x).1)
      (fun x i hi h1 h2 => wall_separated l (by omega) (by omega) v x a i hi h1.1 h2.1) hwl hΛl hΛs hχt
      (fun x hx => ⟨(hbond x (hcell x hx)).1, (hbond x (hcell x hx)).2.1, (hbond x (hcell x hx)).2.2.1⟩)
      (fun x => by
        have h1 := potV_nonneg κ l v Y ω a x
        have h2 := potV_le κ l (by omega) (by omega) v Y ω a x
        have h3 : 0 ≤ κ ^ 2 / (l : ℝ) ^ 2 := by positivity
        have h4 : 4 * κ ^ 2 / (l : ℝ) ^ 2 = 4 * (κ ^ 2 / (l : ℝ) ^ 2) := by ring
        rw [h4]
        unfold alpha3
        constructor
        · positivity
        · have h5 : 0.7901 / 1.2099 * potV κ l v Y ω a x ≤ 1 * potV κ l v Y ω a x :=
            mul_le_mul_of_nonneg_right (by norm_num) h1
          linarith)
      (fun x hx => (hbond x (hcell x hx)).2.2.2)
    have hcmp := avg_compare n₀ s₀ hn₀ hs₀ (cbar l v ω) χt (cbar_unit l v ω) hχt hκ.le (by linarith) hδ (by linarith) hdiff a β M h
    have hU : 0 ≤ scaleAvg n₀ s₀ (torQ χt (fun x i => χt x i * h x) a) := scaleAvg_nonneg n₀ s₀ fun s => torQ_nonneg _ _ _ _
    have hJ : 0 ≤ ∑ x, ‖M x - h x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hT : 0 ≤ ∑ x, ‖M x - h x‖ ^ 2 + ∑ x, ‖M x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2 := by positivity
    have h5 : 500 / δ * (1 / (s₀ : ℝ) ^ 2) ≤ Λ₀ := by
      rw [hΛ, hH, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsA (by positivity)
    have h6 := mul_le_mul_of_nonneg_right h5 hT
    have h7 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 + 12 * δ)
    have h8 : 0 ≤ 12 * δ * (Λ₀ * ∑ x, ‖M x - h x‖ ^ 2) := by positivity
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun a _ => hline a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hLS := line_sum b hb1 κ w β₁ hw.le hβ₁.le l v Y ω β M hβ hM
  have hN : 0 ≤ ∑ x, ‖β x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hWk : 0 ≤ ∑ a, ∑ x, (if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have hMk : 0 ≤ ∑ x, (if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) :=
    Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have hPt : 0 ≤ ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => mul_nonneg (potV_nonneg κ l v Y ω a x) (sq_nonneg _)
  have hX : 0 ≤ freeStarE b l v Y ω M :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have hα : 0 ≤ alpha3 ∧ alpha3 ≤ 1 := by unfold alpha3; constructor <;> norm_num
  have hκ1' : κ ≤ 1 := by linarith
  have hCbκ : Cb * κ ^ 2 / (l : ℝ) ^ 2 ≤ δ / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 16 * Cb / δ ≤ l := by linarith
    have h2 : 16 * Cb ≤ l * δ := (div_le_iff₀ hδ).1 h1
    have h3 : (l : ℝ) ≤ (l : ℝ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    have h4 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1'
    have h5 : Cb * κ ^ 2 ≤ Cb := mul_le_of_le_one_right hCb.le h4
    have h6 : (l : ℝ) * δ ≤ (l : ℝ) ^ 2 * δ := mul_le_mul_of_nonneg_right h3 hδ.le
    linarith
  have hJ : 3 * (Λ₀ * (∑ x, ‖M x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2)) ≤
      δ ^ 2 / 4 * freeE l v ω β + 2 * δ * ε ^ 2 * ∑ x, ‖β x‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hM2 (by positivity : 0 ≤ 3 * Λ₀)
    have h2 : 3 * Λ₀ * (δ / b) ≤ δ * ε ^ 2 := by
      rw [hΛ, mul_div_assoc', div_le_iff₀ hb0]
      have := mul_le_mul_of_nonneg_left hbH (by positivity : 0 ≤ δ * ε ^ 2)
      linarith
    have h3 : 3 * Λ₀ * κ ^ 2 ≤ δ * ε ^ 2 := by
      have h4 : κ ^ 2 ≤ κ := pow_le_of_le_one hκ.le hκ1' two_ne_zero
      have h5 : κ ^ 2 * (3 * H) ≤ δ := (mul_le_mul_of_nonneg_right h4 (by positivity)).trans hκ2
      have := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ ε ^ 2)
      rw [hΛ]
      linarith
    have h4 : 3 * Λ₀ * Cb ≤ δ ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right hεs (by positivity : 0 ≤ 12 * H * Cb)
      rw [hΛ]
      linarith
    have h5 := mul_le_mul_of_nonneg_right h2 hN
    have h6 := mul_le_mul_of_nonneg_right h3 hN
    have h7 := mul_le_mul_of_nonneg_right h4 hEn
    linarith
  have hS : ∑ a, (∑ x, (if WeakB κ l v Y ω a x then w else if DropS b κ l v Y ω a x then 0 else 1) *
          ‖M (x + ee a) - bondPhase l v ω a x * M x‖ ^ 2 +
        β₁ / 3 * (∑ x, if DropS b κ l v Y ω a x ∨ DropS b κ l v Y ω a (x - ee a) then ‖M x‖ ^ 2 else 0) +
        ∑ x, alpha3 * potV κ l v Y ω a x * ‖M x‖ ^ 2) ≤ freeStarE b l v Y ω M + δ / 16 * freeE l v ω β + (1 + Cf * δ) *
      (w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
        β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) +
        alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hM3 hα.1
    have h2 := mul_le_mul_of_nonneg_right hCbκ hEn
    have h3 : alpha3 * (Cb * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β) ≤ 1 * (Cb * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β) :=
      mul_le_mul_of_nonneg_right hα.2 (by positivity)
    have h4 : 0 ≤ Cf * δ * (w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
        β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg hw.le hWk) (mul_nonneg hβ₁.le hMk))
    linarith
  have hfin := one_arith (t := ε ^ 2) hδ hδ8 (by norm_num : (0 : ℝ) ≤ 12) (by linarith : 0 ≤ Cd) (by linarith : 0 ≤ Cf) hX hEn
    (add_nonneg (add_nonneg (mul_nonneg hw.le hWk) (mul_nonneg hβ₁.le hMk)) (mul_nonneg hα.1 hPt)) (sq_nonneg ε) hN hM1 hS
    (by exact_mod_cast hsum) hJ hC
  have e : bracket b κ δ w β₁ l v Y ω β = freeE l v ω β - (1 - δ) * kap0 * dipE b l v Y ω β +
      (w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) +
        β₁ * (∑ x, if Marked b κ l v Y ω x then ‖β x‖ ^ 2 else 0) +
        alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2) := by
    unfold bracket
    ring
  rw [e]
  exact hfin

end HubbardTexture
