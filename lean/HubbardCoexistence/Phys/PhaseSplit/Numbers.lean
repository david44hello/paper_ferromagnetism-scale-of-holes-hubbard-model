-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
import Mathlib

/-! # Section 8: the error terms in units of the volume

`P` is `J N`, so `P R^(D+2) = N`. The side `l` of the cells satisfies `R ≪ l^D` and `l^(D+1) ≪ R^2`. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Split

variable {D l : ℕ} {P R N σ : ℝ}

lemma kin_extra (hl : 1 ≤ l) (hP : 0 ≤ P) (h1 : R ^ 2 / (l : ℝ) ^ (2 * D) ≤ σ) {t g c H : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hH : H ≤ 4 * c * (P * R ^ 2)) :
    t * (g / (l : ℝ) ^ D) ^ 2 * H ≤ t * g ^ 2 * (4 * c) * σ * P := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have e : (g / (l : ℝ) ^ D) ^ 2 = g ^ 2 / (l : ℝ) ^ (2 * D) := by
    rw [div_pow, ← pow_mul, mul_comm D 2]
  rw [e]
  calc t * (g ^ 2 / (l : ℝ) ^ (2 * D)) * H
      ≤ t * (g ^ 2 / (l : ℝ) ^ (2 * D)) * (4 * c * (P * R ^ 2)) := by gcongr
    _ = t * g ^ 2 * (4 * c) * P * (R ^ 2 / (l : ℝ) ^ (2 * D)) := by ring
    _ ≤ t * g ^ 2 * (4 * c) * P * σ := by gcongr
    _ = _ := by ring

lemma side_sq (hl : 1 ≤ l) (hD : 1 ≤ D) (h2 : (l : ℝ) ^ (D + 1) / R ^ 2 ≤ σ) :
    (l : ℝ) ^ 2 / R ^ 2 ≤ σ := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  refine le_trans ?_ h2
  gcongr
  omega

lemma leak_bound (hl : 1 ≤ l) (hD : 1 ≤ D) (hR : 0 < R) (hN : 0 ≤ N) (hPN : P * (R ^ D * R ^ 2) = N)
    (h2 : (l : ℝ) ^ (D + 1) / R ^ 2 ≤ σ) {E g c c' x K H δ : ℝ} (hE : 0 ≤ E) (hg : 0 ≤ g)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hx : 0 ≤ x) (hδ : 1 / δ ^ 2 = E * R ^ D) (hK : K ≤ 2 * (c' * c) * P)
    (hH : H ≤ 4 * c * (P * R ^ 2)) :
    4 / δ ^ 2 * (g * (l : ℝ) ^ 2 * K + x * H) ≤ (8 * E * g * (c' * c) * σ + 16 * E * c * x) * N := by
  have h3 := side_sq hl hD h2
  have e1 : 4 / δ ^ 2 = 4 * (E * R ^ D) := by rw [← hδ]; ring
  rw [e1]
  calc 4 * (E * R ^ D) * (g * (l : ℝ) ^ 2 * K + x * H)
      ≤ 4 * (E * R ^ D) * (g * (l : ℝ) ^ 2 * (2 * (c' * c) * P) + x * (4 * c * (P * R ^ 2))) := by
        gcongr
    _ = 8 * E * g * (c' * c) * ((l : ℝ) ^ 2 / R ^ 2) * (P * (R ^ D * R ^ 2)) +
        16 * E * c * x * (P * (R ^ D * R ^ 2)) := by field_simp; ring
    _ ≤ 8 * E * g * (c' * c) * σ * (P * (R ^ D * R ^ 2)) +
        16 * E * c * x * (P * (R ^ D * R ^ 2)) := by
        rw [hPN]; gcongr
    _ = _ := by rw [hPN]; ring

lemma mixed_bound (hR : 0 < R) (hN : 0 ≤ N) (hPN : P * (R ^ D * R ^ 2) = N)
    (h2 : (l : ℝ) ^ (D + 1) / R ^ 2 ≤ σ) {E g c K δ : ℝ} (hE : 0 ≤ E) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hδ : 1 / δ ^ 2 = E * R ^ D) (hK : K ≤ 5 * c * P) :
    g * (l : ℝ) ^ (D + 1) / δ ^ 2 * K ≤ g * E * (5 * c) * σ * N := by
  have e1 : g * (l : ℝ) ^ (D + 1) / δ ^ 2 = g * (l : ℝ) ^ (D + 1) * (E * R ^ D) := by rw [← hδ]; ring
  rw [e1]
  calc g * (l : ℝ) ^ (D + 1) * (E * R ^ D) * K
      ≤ g * (l : ℝ) ^ (D + 1) * (E * R ^ D) * (5 * c * P) := by gcongr
    _ = g * E * (5 * c) * ((l : ℝ) ^ (D + 1) / R ^ 2) * (P * (R ^ D * R ^ 2)) := by field_simp
    _ ≤ g * E * (5 * c) * σ * (P * (R ^ D * R ^ 2)) := by rw [hPN]; gcongr
    _ = _ := by rw [hPN]

/-- The bound of the variational test. -/
lemma small_bound (hR : 0 < R) (hN : 0 ≤ N) {J : ℝ} (hJ : 0 < J) (hP : P = J * N)
    (hJR : J * (R ^ D * R ^ 2) = 1) {m K : ℕ} (hm : R / 2 ≤ m) (hm' : (m : ℝ) ≤ R) {g ε ε₀ X k c x y A : ℝ}
    (hg : 0 ≤ g) (hε : ε ^ 2 = ε₀ ^ 2 / R ^ D) (hX : X ≤ x * P) (hk : k ≤ 5 * c * P)
    (hy : N / l ≤ y * N)
    (h : J * A ≤ g * X + g * (k / (K : ℝ) ^ 2 + ε ^ 2 * N / (m : ℝ) ^ 2) +
      g * J * (ε ^ 2 * (m : ℝ) ^ D * N + N / l)) :
    A ≤ g * (x + 5 * c / (K : ℝ) ^ 2 + 5 * ε₀ ^ 2 + y) * N := by
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 : ε ^ 2 * N / (m : ℝ) ^ 2 ≤ 4 * ε₀ ^ 2 * P := by
    have e : J = 1 / (R ^ D * R ^ 2) := by
      rw [eq_div_iff (by positivity)]; exact hJR
    rw [hε, hP, e]
    calc ε₀ ^ 2 / R ^ D * N / (m : ℝ) ^ 2 ≤ ε₀ ^ 2 / R ^ D * N / (R / 2) ^ 2 := by gcongr
      _ = _ := by field_simp; norm_num
  have h2 : ε ^ 2 * (m : ℝ) ^ D * N ≤ ε₀ ^ 2 * N := by
    rw [hε]
    calc ε₀ ^ 2 / R ^ D * (m : ℝ) ^ D * N ≤ ε₀ ^ 2 / R ^ D * R ^ D * N := by gcongr
      _ = _ := by field_simp
  have h3 : k / (K : ℝ) ^ 2 ≤ 5 * c * P / (K : ℝ) ^ 2 := by gcongr
  refine le_of_mul_le_mul_left ?_ hJ
  refine h.trans ?_
  calc g * X + g * (k / (K : ℝ) ^ 2 + ε ^ 2 * N / (m : ℝ) ^ 2) +
        g * J * (ε ^ 2 * (m : ℝ) ^ D * N + N / l)
      ≤ g * (x * P) + g * (5 * c * P / (K : ℝ) ^ 2 + 4 * ε₀ ^ 2 * P) +
        g * J * (ε₀ ^ 2 * N + y * N) := by gcongr
    _ = _ := by rw [hP]; ring

/-- The lower bound for the volume with large amplitude. -/
lemma volume_bound (hR : 0 < R) (hN : 0 ≤ N) (hP : 0 ≤ P) (hPN : P * (R ^ D * R ^ 2) = N)
    {m : ℕ} {b g c c' δ ε₀ H k V : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hbg : 40 * (g * c') * b ≤ 1)
    (hg : 0 < g) (hc : 0 < c) (hc' : 0 < c') (hm : b * R / 2 ≤ m) (hm' : (m : ℝ) ≤ b * R) (hV : 0 ≤ V)
    (hδ : δ ^ 2 ≤ ε₀ / R ^ D) (hε₀ : g * ε₀ ≤ c / 8) (hH : c / 2 * N ≤ H * R ^ D)
    (hk0 : 0 ≤ k) (hk : k ≤ 5 * (c' * c) * P)
    (h : H ≤ g * (m : ℝ) ^ 2 * k + g * δ ^ 2 * N + g / (m : ℝ) ^ D * V) :
    2 * ((b / 2) ^ D / (8 * g)) * c * N ≤ V := by
  have hm0 : (0 : ℝ) < m := by nlinarith [mul_pos hb hR]
  have hRD : 0 < R ^ D := by positivity
  have h1 : g * (m : ℝ) ^ 2 * k * R ^ D ≤ c / 8 * N := by
    have hb2 : b ^ 2 ≤ b := by nlinarith
    calc g * (m : ℝ) ^ 2 * k * R ^ D ≤ g * (b * R) ^ 2 * (5 * (c' * c) * P) * R ^ D := by gcongr
      _ = 5 * (g * c') * b ^ 2 * c * (P * (R ^ D * R ^ 2)) := by ring
      _ ≤ 5 * (g * c') * b * c * (P * (R ^ D * R ^ 2)) := by gcongr
      _ = (40 * (g * c') * b) * (c / 8 * N) := by rw [hPN]; ring
      _ ≤ 1 * (c / 8 * N) := by gcongr
      _ = _ := one_mul _
  have h2 : g * δ ^ 2 * N * R ^ D ≤ c / 8 * N := by
    calc g * δ ^ 2 * N * R ^ D ≤ g * (ε₀ / R ^ D) * N * R ^ D := by gcongr
      _ = g * ε₀ * N := by field_simp
      _ ≤ _ := by gcongr
  have h3 : g / (m : ℝ) ^ D * V * R ^ D ≤ g / (b / 2) ^ D * V := by
    calc g / (m : ℝ) ^ D * V * R ^ D ≤ g / (b * R / 2) ^ D * V * R ^ D := by gcongr
      _ = g / (b / 2) ^ D * V := by
        rw [show b * R / 2 = b / 2 * R by ring, mul_pow]; field_simp
  have h4 := mul_le_mul_of_nonneg_right h hRD.le
  have h5 : c / 4 * N ≤ g / (b / 2) ^ D * V := by
    rw [add_mul, add_mul] at h4; linarith
  have hbD : 0 < (b / 2) ^ D := by positivity
  calc 2 * ((b / 2) ^ D / (8 * g)) * c * N = (b / 2) ^ D / g * (c / 4 * N) := by field_simp; ring
    _ ≤ (b / 2) ^ D / g * (g / (b / 2) ^ D * V) := by gcongr
    _ = V := by field_simp

end HubbardCoexistence.Phys.Split
