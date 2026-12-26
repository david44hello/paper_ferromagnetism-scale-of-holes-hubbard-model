-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Comparison of two values of the pair function: estimates for numbers and vectors

As a function of `U` at fixed `E`, `(U - E)² / (4 U) = U / 4 - E / 2 + E² / (4 U)` increases by at most `D / 4` if `U` increases
by `D`. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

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

theorem max_close {x y : ℝ} : |max 0 (1 - x) - max 0 (1 - y)| ≤ |x - y| := by
  have := abs_max_sub_max_le_abs (1 - x) (1 - y) 0
  rwa [max_comm _ 0, max_comm _ 0, sub_sub_sub_cancel_left, abs_sub_comm y] at this

theorem abs_close {x y : ℝ} : abs (|x - 1| - |y - 1|) ≤ |x - y| := by
  have := abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)
  rwa [sub_sub_sub_cancel_right] at this

end HubbardPlane
