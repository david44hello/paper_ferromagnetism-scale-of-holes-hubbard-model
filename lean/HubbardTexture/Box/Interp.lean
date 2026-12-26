-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Linear interpolation on an interval -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open Set

/-- The linear function with the values `u` at `a` and `v` at `b`. -/
def lin (a b u v x : ℝ) : ℝ := ((b - x) * u + (x - a) * v) / (b - a)

private lemma convexOn_of_nonneg_second_derivative
    {g g' g'' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ y ∈ Icc a b, HasDerivAt g (g' y) y)
    (hg' : ∀ y ∈ Icc a b, HasDerivAt g' (g'' y) y)
    (hg'' : ∀ y ∈ Icc a b, 0 ≤ g'' y) :
    ConvexOn ℝ (Icc a b) g := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
    (f' := g') (f'' := g'')
  · exact fun y hy => (hg y hy).continuousAt.continuousWithinAt
  · intro y hy
    have hy' : y ∈ Icc a b := by
      first
      | exact hy
      | exact interior_subset hy
    exact (hg y hy').hasDerivWithinAt
  · intro y hy
    have hy' : y ∈ Icc a b := by
      first
      | exact hy
      | exact interior_subset hy
    exact (hg' y hy').hasDerivWithinAt
  · intro y hy
    apply hg'' y
    first
    | exact hy
    | exact interior_subset hy

/-- The error of linear interpolation is at most `M (b - a)² / 8`
if the second derivative is at most `M`. -/
theorem interp_bound {f f' f'' : ℝ → ℝ} {a b M x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hf : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y) (hf' : ∀ y ∈ Icc a b, HasDerivAt f' (f'' y) y)
    (hM : ∀ y ∈ Icc a b, |f'' y| ≤ M) : |f x - lin a b (f a) (f b) x| ≤ M * (b - a) ^ 2 / 8 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba0 : b - a ≠ 0 := ne_of_gt hba
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f'' a)) (hM a ha)
  have hc_sub : ConvexOn ℝ (Icc a b) (fun y : ℝ => M / 2 * y ^ 2 - f y) := by
    apply convexOn_of_nonneg_second_derivative
      (g' := fun y => M * y - f' y)
      (g'' := fun y => M - f'' y)
    · intro y hy
      convert ((((hasDerivAt_id y).pow 2).const_mul (M / 2)).sub (hf y hy)) using 1 <;>
        (try funext z) <;> simp <;> ring
    · intro y hy
      convert (((hasDerivAt_id y).const_mul M).sub (hf' y hy)) using 1 <;>
        (try funext z) <;> simp <;> ring
    · intro y hy
      have hh := (abs_le.mp (hM y hy)).2
      linarith only [hh]
  have hc_add : ConvexOn ℝ (Icc a b) (fun y : ℝ => M / 2 * y ^ 2 + f y) := by
    apply convexOn_of_nonneg_second_derivative
      (g' := fun y => M * y + f' y)
      (g'' := fun y => M + f'' y)
    · intro y hy
      convert ((((hasDerivAt_id y).pow 2).const_mul (M / 2)).add (hf y hy)) using 1 <;>
        (try funext z) <;> simp <;> ring
    · intro y hy
      convert (((hasDerivAt_id y).const_mul M).add (hf' y hy)) using 1 <;>
        (try funext z) <;> simp <;> ring
    · intro y hy
      have hh := (abs_le.mp (hM y hy)).1
      linarith only [hh]
  let u : ℝ := (b - x) / (b - a)
  let v : ℝ := (x - a) / (b - a)
  have hu : 0 ≤ u := by
    dsimp [u]
    exact div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have hv : 0 ≤ v := by
    dsimp [v]
    exact div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    field_simp [hba0] <;> ring
  have hxuv : u * a + v * b = x := by
    dsimp [u, v]
    field_simp [hba0] <;> ring
  have h_sub := hc_sub.2 ha hb hu hv huv
  have h_add := hc_add.2 ha hb hu hv huv
  simp only [smul_eq_mul, hxuv] at h_sub h_add
  have hlin : lin a b (f a) (f b) x = u * f a + v * f b := by
    dsimp [lin, u, v]
    ring
  have hsq : u * a ^ 2 + v * b ^ 2 - x ^ 2 = (x - a) * (b - x) := by
    dsimp [u, v]
    field_simp [hba0] <;> ring
  have hsqM :
      M / 2 * (u * a ^ 2 + v * b ^ 2 - x ^ 2) =
        M / 2 * ((x - a) * (b - x)) :=
    congrArg (fun z : ℝ => M / 2 * z) hsq
  have hlower :
      -(M / 2 * ((x - a) * (b - x))) ≤ f x - lin a b (f a) (f b) x := by
    rw [hlin]
    nlinarith only [h_sub, hsqM]
  have hupper :
      f x - lin a b (f a) (f b) x ≤ M / 2 * ((x - a) * (b - x)) := by
    rw [hlin]
    nlinarith only [h_add, hsqM]
  have hprod : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    nlinarith only [sq_nonneg ((x - a) - (b - x))]
  have hcap : M / 2 * ((x - a) * (b - x)) ≤ M * (b - a) ^ 2 / 8 := by
    have hm : 0 ≤ M / 2 := by positivity
    calc
      M / 2 * ((x - a) * (b - x)) ≤ M / 2 * ((b - a) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hprod hm
      _ = M * (b - a) ^ 2 / 8 := by ring
  exact abs_le.mpr
    ⟨le_trans (neg_le_neg hcap) hlower, le_trans hupper hcap⟩

/-- The error for a square root, if the square is known up to `ε`. -/
theorem sqrt_interp {a b x s₀ s₁ s ε : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hpos : 0 < s₀ + s₁)
    (hs : (s₀ ≤ s ∧ s ≤ s₁) ∨ (s₁ ≤ s ∧ s ≤ s₀)) (hε : |s ^ 2 - lin a b (s₀ ^ 2) (s₁ ^ 2) x| ≤ ε) :
    |s - lin a b s₀ s₁ x| ≤ (ε + (s₁ - s₀) ^ 2 / 4) / (s₀ + s₁) := by
  have hba0 : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hp0 : 0 ≤ (s - s₀) * (s₁ - s) := by
    rcases hs with hs | hs
    · exact mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr hs.2) (sub_nonpos.mpr hs.1)
  have hp1 : (s - s₀) * (s₁ - s) ≤ (s₁ - s₀) ^ 2 / 4 := by
    nlinarith only [sq_nonneg (2 * s - s₀ - s₁)]
  have hid :
      (s₀ + s₁) * (s - lin a b s₀ s₁ x) =
        (s - s₀) * (s₁ - s) + (s ^ 2 - lin a b (s₀ ^ 2) (s₁ ^ 2) x) := by
    dsimp [lin]
    field_simp [hba0] <;> ring
  rcases abs_le.mp hε with ⟨hεlo, hεhi⟩
  have hmul :
      |(s₀ + s₁) * (s - lin a b s₀ s₁ x)| ≤ ε + (s₁ - s₀) ^ 2 / 4 := by
    rw [hid]
    apply abs_le.mpr
    constructor
    · nlinarith only [hεlo, hp0, sq_nonneg (s₁ - s₀)]
    · nlinarith only [hεhi, hp1]
  rw [abs_mul, abs_of_pos hpos] at hmul
  apply (le_div_iff₀ hpos).2
  simpa only [mul_comm] using hmul

end HubbardTexture
