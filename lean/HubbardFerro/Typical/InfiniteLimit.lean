-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Typical.Section41

/-!
# Thermodynamic limit first for the projected model at infinite repulsion

If no uniform threshold worked, take successively smaller target densities and
a counterexample on a torus large enough for the joint limit. The actual density
can vary by half the target density, so increasing the observation radius by
a fixed factor covers the difference between the two length scales.
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Assembly

open Filter Topology HubbardCoexistence

/-- At infinite repulsion, the conclusion of the remark after Theorem 1.1
holds with relative density tolerance one half. -/
theorem theorem_1_1_iterated_infU_proved (d : Dim) (ℓ ζ : ℝ) (hℓ : 0 < ℓ) (hζ : 0 < ζ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L] (h : ℕ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → L₀ ≤ L → h ≤ torusSites d L →
        |holeDensity d L h - δ| ≤ δ / 2 →
        IsInfUGround d L h ρ →
        ∀ y : Site d.toNat L, 0 < torusDist y →
          torusDist y ≤ ℓ * δ ^ (-(1 : ℝ) / d.toReal) →
          (1 / 4 : ℝ) - ζ ≤ avgSpinDot ρ y := by
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  let a : ℝ := 1 / d.toReal
  have ha : 0 < a := by unfold a; positivity
  by_contra hnot
  push Not at hnot
  have bad : ∀ n : ℕ, ∃ (δ : ℝ) (L h : ℕ) (_ : NeZero L)
      (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (y : Site d.toNat L),
      0 < δ ∧ δ ≤ 1 / ((n : ℝ) + 1) ∧ IsEvenTorusSize L ∧
      (n : ℝ) / (δ / 2) ^ a ≤ (L : ℝ) ∧ h ≤ torusSites d L ∧
      |holeDensity d L h - δ| ≤ δ / 2 ∧ IsInfUGround d L h ρ ∧
      0 < torusDist y ∧ torusDist y ≤ ℓ * δ ^ (-(1 : ℝ) / d.toReal) ∧
      avgSpinDot ρ y < (1 / 4 : ℝ) - ζ := by
    intro n
    obtain ⟨δ, hδ, hsmall, hfail⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨L, hL, h, ρ, hev, hlarge, hh, hdens, hgr, y, hy, hr, hb⟩ :=
      hfail ⌈(n : ℝ) / (δ / 2) ^ a⌉₊
    exact ⟨δ, L, h, hL, ρ, y, hδ, hsmall, hev,
      (Nat.le_ceil _).trans (by exact_mod_cast hlarge), hh, hdens, hgr, hy, hr, hb⟩
  choose δ L h hL ρ y hδ hsmall hev hlarge hh hdens hgr hy hr hb using bad
  let : ∀ n, NeZero (L n) := hL
  let t := fun n => holeDensity d (L n) (h n)
  have bounds (n : ℕ) : δ n / 2 ≤ t n ∧ t n ≤ 2 * δ n := by
    unfold t
    obtain ⟨hl, hu⟩ := abs_le.mp (hdens n)
    constructor <;> linarith [hδ n]
  have ht (n : ℕ) : 0 < t n := lt_of_lt_of_le (half_pos (hδ n)) (bounds n).1
  have hh₁ (n : ℕ) : 1 ≤ h n := by
    by_contra! hn
    have hz : h n = 0 := by omega
    simpa [t, holeDensity, hz] using ht n
  have hzero : Tendsto t atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (ht n).le)
      (fun n => (bounds n).2.trans (mul_le_mul_of_nonneg_left (hsmall n) (by norm_num))) ?_
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htop : Tendsto (fun n => (L n : ℝ) * t n ^ a) atTop atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have hhalf := half_pos (hδ n)
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos hhalf a)).mp (hlarge n)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hhalf.le (bounds n).1 ha.le) (by positivity))
  obtain ⟨n, hn⟩ := (theorem_1_1_infU_proved d L hev h (fun n => ⟨hh₁ n, hh n⟩)
    ρ hgr hzero htop (ℓ * 2 ^ a) (by positivity) ζ hζ).exists
  have hscale : δ n ^ (-(1 : ℝ) / d.toReal) ≤ 2 ^ a * t n ^ (-(1 : ℝ) / d.toReal) := by
    rw [neg_div, Real.rpow_neg (hδ n).le, Real.rpow_neg (ht n).le]
    change (δ n ^ a)⁻¹ ≤ 2 ^ a * (t n ^ a)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ht n) a), mul_comm,
      ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos (hδ n) a),
      ← Real.mul_rpow (by norm_num) (hδ n).le]
    exact Real.rpow_le_rpow (ht n).le (bounds n).2 ha.le
  have hdist := (hr n).trans (mul_le_mul_of_nonneg_left hscale hℓ.le)
  rw [← mul_assoc] at hdist
  linarith [(abs_le.mp (hn (y n) (hy n) hdist)).2, hb n]

end HubbardFerro.Assembly
