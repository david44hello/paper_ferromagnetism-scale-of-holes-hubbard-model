-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.PhiNode
public import HubbardFerro.Cert2D.Check

/-! # The small functions of the checker as real numbers -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open Set Cert

/-- `2³²` as a real number. -/
def oR : ℝ := 4294967296

theorem oR_pos : 0 < oR := by norm_num [oR]

theorem oR_cast : ((4294967296 : ℕ) : ℝ) = oR := by norm_num [oR]

theorem two96 : (2 : ℝ) ^ 96 = oR ^ 3 := by norm_num [oR]

theorem ndiv (x y : ℕ) : Nat.div x y = x / y := rfl

theorem bif_ble (x y : ℕ) {α : Type*} (p q : α) : (bif Nat.ble x y then p else q) = if x ≤ y then p else q := by
  by_cases h : x ≤ y
  · rw [Nat.ble_eq.mpr h, ite_eq_left h]; rfl
  · have : Nat.ble x y = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact h
    rw [this, ite_eq_right h]; rfl

theorem bif_blt (x y : ℕ) {α : Type*} (p q : α) : (bif Nat.blt x y then p else q) = if x < y then p else q := by
  by_cases h : x < y
  · rw [Nat.blt_eq.mpr h, ite_eq_left h]; rfl
  · have : Nat.blt x y = false := by rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; exact h
    rw [this, ite_eq_right h]; rfl

theorem mx_eq (x y : ℕ) : mx x y = max x y := by
  unfold mx; rw [bif_ble]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (by omega)).symm

theorem dist_cast (x y : ℕ) : (Cert.dist x y : ℝ) = |(x : ℝ) - y| := by
  unfold Cert.dist
  simp only [Nat.add_eq, Nat.sub_eq]
  rcases Nat.le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, abs_of_nonpos (by rw [sub_nonpos]; exact_mod_cast h)]
    push_cast [Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, abs_of_nonneg (by rw [sub_nonneg]; exact_mod_cast h)]
    push_cast [Nat.cast_sub h]; ring

/-- Division, rounded up. -/
theorem div_le_succ (x y : ℕ) : (x : ℝ) / y ≤ ((x / y + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos y with h | h
  · subst h; simp
  · have h1 : x < (x / y + 1) * y := by
      have := Nat.div_add_mod x y; have := Nat.mod_lt x h; nlinarith
    rw [div_le_iff₀ (by exact_mod_cast h)]
    exact_mod_cast h1.le

/-- Division, rounded down. -/
theorem floor_le (x y : ℕ) : ((x / y : ℕ) : ℝ) ≤ (x : ℝ) / y := Nat.cast_div_le

theorem uN_eq (a : ℕ) : uN a = if a ≤ 4294967296 then 0 else 4294967296 - 2 ^ 96 / (a * a) := by
  unfold uN; rw [bif_ble]; simp only [Nat.sub_eq, Nat.mul_eq, Nat.pow_eq, ndiv]

/-- The value at a node. -/
theorem uN_spec (a : ℕ) : hh ((a : ℝ) / oR) ≤ (uN a : ℝ) / oR ∧ (uN a : ℝ) / oR ≤ hh ((a : ℝ) / oR) + 1 / oR := by
  have ho := oR_pos
  rw [uN_eq]
  split_ifs with h
  · have h1 : (a : ℝ) / oR ≤ 1 := by rw [div_le_one ho, ← oR_cast]; exact_mod_cast h
    rw [hh_le_one' h1]
    constructor
    · simp
    · simp only [Nat.cast_zero, zero_div, zero_add]; positivity
  · have h0 : 4294967296 < a := by omega
    have hr : oR < a := by rw [← oR_cast]; exact_mod_cast h0
    have ha : (0 : ℝ) < a := by linarith
    have h1 : 1 ≤ (a : ℝ) / oR := by rw [le_div_iff₀ ho]; linarith
    have hle : 2 ^ 96 / (a * a) ≤ 4294967296 := by
      apply Nat.div_le_of_le_mul
      calc 2 ^ 96 = 4294967296 * 4294967296 * 4294967296 := by norm_num
        _ ≤ a * a * 4294967296 := by gcongr
    rw [hh_out h1, Nat.cast_sub hle, oR_cast]
    have f1 := floor_le (2 ^ 96) (a * a)
    have f2 := div_le_succ (2 ^ 96) (a * a)
    have e : ((2 ^ 96 : ℕ) : ℝ) / ((a * a : ℕ) : ℝ) = oR * (1 / ((a : ℝ) / oR) ^ 2) := by
      push_cast
      rw [show (79228162514264337593543950336 : ℝ) = oR ^ 3 by norm_num [oR]]; field_simp
    rw [e] at f1 f2
    rw [Nat.cast_add, Nat.cast_one] at f2
    constructor
    · rw [le_div_iff₀ ho]; linarith
    · rw [div_le_iff₀ ho]
      have : (1 - 1 / ((a : ℝ) / oR) ^ 2 + 1 / oR) * oR = oR - oR * (1 / ((a : ℝ) / oR) ^ 2) + 1 := by field_simp
      rw [this]; linarith

theorem uN_zero {a : ℕ} (h : a ≤ 4294967296) : uN a = 0 := by rw [uN_eq, ite_eq_left h]

theorem eN_eq (x₀ x₁ : ℕ) : eN x₀ x₁ = if x₁ ≤ 4294967296 then 0 else (x₁ - x₀) ^ 2 * 2 ^ 126 / x₀ ^ 3 + 1 := by
  unfold eN; rw [bif_ble]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.pow_eq, ndiv]

/-- The errors of the interpolations. -/
theorem eN_spec {x₀ x₁ : ℕ} (h : x₀ < x₁) (hs : x₁ ≤ 4294967296 ∨ 4294967296 ≤ x₀) :
    SideI ((x₀ : ℝ) / oR) ((x₁ : ℝ) / oR) ((eN x₀ x₁ : ℝ) / 2 ^ 96) := by
  have ho := oR_pos
  have hr : (x₀ : ℝ) < x₁ := by exact_mod_cast h
  have hab : (x₀ : ℝ) / oR < x₁ / oR := by gcongr
  rw [eN_eq]
  split_ifs with h1
  · have : (x₁ : ℝ) / oR ≤ 1 := by rw [div_le_one ho, ← oR_cast]; exact_mod_cast h1
    simpa using sideI_in hab this
  · have h2 : 4294967296 ≤ x₀ := hs.resolve_left h1
    have h2r : oR ≤ x₀ := by rw [← oR_cast]; exact_mod_cast h2
    have h0 : (0 : ℝ) < x₀ := by linarith
    refine sideI_out hab (by rw [le_div_iff₀ ho]; linarith) ?_
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (div_le_succ _ _)
    push_cast [Nat.cast_sub h.le]
    rw [two96]
    have e : (85070591730234615865843651857942052864 : ℝ) = oR ^ 4 / 4 := by norm_num [oR]
    rw [e]; field_simp

theorem vN_cast (a b k : ℕ) : (vN a b k : ℝ) = ((a : ℝ) + b - k) ^ 2 := by
  unfold vN
  simp only [Nat.add_eq, Nat.pow_eq]
  rw [Nat.cast_pow, dist_cast, sq_abs]; push_cast; ring

/-- `W²` at a corner. -/
theorem w2_cast (a b k : ℕ) :
    w2 ((a : ℝ) / oR) ((b : ℝ) / oR) ((k : ℝ) / oR) * oR ^ 2 = ((4 * a * b : ℕ) : ℝ) - (vN a b k : ℝ) := by
  have ho := oR_pos.ne'
  rw [vN_cast]; unfold w2; push_cast; field_simp

/-- The pair term at a corner. -/
theorem phiN_spec {tn k a b u v M ET ED : ℕ} (h : phiN tn k a b u v M ET ED < 2 ^ 600) :
    0 < 2 * (|(a : ℝ) / oR - 1| + |(b : ℝ) / oR - 1|) - (tn : ℝ) / 1000 * (nnA (a / oR) (u / oR) (b / oR) (v / oR) (k / oR)
      + ((a : ℝ) / oR * (u / oR) ^ 2 + (b : ℝ) / oR * (v / oR) ^ 2)) - (ED : ℝ) / (1000 * 2 ^ 96) ∧
    (|(M : ℝ) / (1000 * 2 ^ 96) + (tn : ℝ) / 1000 * ((k : ℝ) / oR - nnA (a / oR) (u / oR) (b / oR) (v / oR) (k / oR))|
        + (ET : ℝ) / (1000 * 2 ^ 96)) ^ 2 /
      (8 * (2 * (|(a : ℝ) / oR - 1| + |(b : ℝ) / oR - 1|) - (tn : ℝ) / 1000 * (nnA (a / oR) (u / oR) (b / oR) (v / oR) (k / oR)
      + ((a : ℝ) / oR * (u / oR) ^ 2 + (b : ℝ) / oR * (v / oR) ^ 2)) - (ED : ℝ) / (1000 * 2 ^ 96)))
      ≤ (phiN tn k a b u v M ET ED : ℝ) / 2 ^ 96 := by
  have ho := oR_pos
  obtain ⟨P, hP⟩ : ∃ P, P = a * u ^ 2 + b * v ^ 2 + k * (u * v) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (a + b) * (u * v) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2000 * (Cert.dist a 4294967296 + Cert.dist b 4294967296) * 2 ^ 64 + tn * N := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = tn * (P + a * u ^ 2 + b * v ^ 2) + ED := ⟨_, rfl⟩
  have e : phiN tn k a b u v M ET ED = if E < D then
      (Cert.dist (M + tn * (k * 2 ^ 64 + N)) (tn * P) + ET) ^ 2 / (8000 * (D - E)) + 1 else 2 ^ 600 := by
    unfold phiN; rw [bif_blt]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.pow_eq, ndiv]
    rw [hE, hD, hN, hP]
  rw [e] at h ⊢
  split_ifs at h ⊢ with hc
  swap
  · exact absurd h (lt_irrefl _)
  clear h e
  have hDE : (E : ℝ) < D := by exact_mod_cast hc
  -- the denominator
  have d1 : (D : ℝ) - E = 1000 * 2 ^ 96 * (2 * (|(a : ℝ) / oR - 1| + |(b : ℝ) / oR - 1|)
      - (tn : ℝ) / 1000 * (nnA (a / oR) (u / oR) (b / oR) (v / oR) (k / oR)
      + ((a : ℝ) / oR * (u / oR) ^ 2 + (b : ℝ) / oR * (v / oR) ^ 2)) - (ED : ℝ) / (1000 * 2 ^ 96)) := by
    have a1 : ∀ x : ℕ, |(x : ℝ) / oR - 1| = |(x : ℝ) - oR| / oR := by
      intro x
      rw [show (x : ℝ) / oR - 1 = (x - oR) / oR by field_simp, abs_div, abs_of_pos ho]
    rw [a1, a1, hD, hE, hN, hP]
    push_cast
    rw [dist_cast, dist_cast, oR_cast, two96]
    have e64 : (18446744073709551616 : ℝ) = oR ^ 2 := by norm_num [oR]
    rw [e64]; unfold nnA; field_simp; ring
  have d2 : (Cert.dist (M + tn * (k * 2 ^ 64 + N)) (tn * P) : ℝ) = 1000 * 2 ^ 96 *
      |(M : ℝ) / (1000 * 2 ^ 96) + (tn : ℝ) / 1000 * ((k : ℝ) / oR - nnA (a / oR) (u / oR) (b / oR) (v / oR) (k / oR))| := by
    rw [dist_cast, hN, hP]
    have hpos : (0 : ℝ) < 1000 * 2 ^ 96 := by positivity
    have habs : ∀ x : ℝ, 1000 * 2 ^ 96 * |x| = |1000 * 2 ^ 96 * x| := fun x => by rw [abs_mul, abs_of_pos hpos]
    rw [habs]
    congr 1
    push_cast
    have e64 : (18446744073709551616 : ℝ) = oR ^ 2 := by norm_num [oR]
    rw [e64, two96]; unfold nnA; field_simp; ring
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 2 * (|(a : ℝ) / oR - 1| + |(b : ℝ) / oR - 1|)
      - (tn : ℝ) / 1000 * (nnA (a / oR) (u / oR) (b / oR) (v / oR) (k / oR)
      + ((a : ℝ) / oR * (u / oR) ^ 2 + (b : ℝ) / oR * (v / oR) ^ 2)) - (ED : ℝ) / (1000 * 2 ^ 96) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = |(M : ℝ) / (1000 * 2 ^ 96) + (tn : ℝ) / 1000 *
      ((k : ℝ) / oR - nnA (a / oR) (u / oR) (b / oR) (v / oR) (k / oR))| := ⟨_, rfl⟩
  rw [← hΔ] at d1 ⊢
  rw [← hT] at d2 ⊢
  have hΔ0 : 0 < Δ := by
    have h1 : 0 < 1000 * 2 ^ 96 * Δ := by rw [← d1]; linarith
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h1
  refine ⟨hΔ0, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (div_le_succ _ _)
  rw [Nat.cast_pow, Nat.cast_add, d2, Nat.cast_mul, Nat.cast_sub hc.le, d1]
  push_cast
  field_simp
  ring

end HubbardFerro.Cert2D
