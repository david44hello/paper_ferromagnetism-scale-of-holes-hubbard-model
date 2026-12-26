-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.CellBound
public import HubbardFerro.Cert3D.Check

/-! # What the checks of the nodes and the error bounds mean -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open Set Cert

/-! ### Arithmetic of natural numbers and real numbers -/

theorem ndiv (u v : ℕ) : Nat.div u v = u / v := rfl

theorem nmod (u v : ℕ) : Nat.mod u v = u % v := rfl

theorem mx_eq (u v : ℕ) : mx u v = max u v := by
  unfold mx; rcases Nat.le_total u v with h | h
  · simp [Nat.ble_eq.mpr h, h]
  · rcases Nat.eq_or_lt_of_le h with h1 | h1
    · subst h1; simp
    · have : Nat.ble u v = false := by rw [Bool.eq_false_iff]; intro h2; have := Nat.ble_eq.mp h2; omega
      simp [this, h]

theorem mn_eq (u v : ℕ) : mn u v = min u v := by
  unfold mn; rcases Nat.le_total u v with h | h
  · simp [Nat.ble_eq.mpr h, h]
  · rcases Nat.eq_or_lt_of_le h with h1 | h1
    · subst h1; simp
    · have : Nat.ble u v = false := by rw [Bool.eq_false_iff]; intro h2; have := Nat.ble_eq.mp h2; omega
      simp [this, h]

theorem dist_cast (u v : ℕ) : (Cert.dist u v : ℝ) = |(u : ℝ) - v| := by
  unfold Cert.dist
  simp only [Nat.add_eq, Nat.sub_eq]
  rcases Nat.le_total u v with h | h
  · rw [Nat.sub_eq_zero_of_le h, abs_of_nonpos (by rw [sub_nonpos]; exact_mod_cast h)]
    push_cast [Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, abs_of_nonneg (by rw [sub_nonneg]; exact_mod_cast h)]
    push_cast [Nat.cast_sub h]; ring

/-- Division with rounding. -/
theorem div_le_floor (m n : ℕ) : (m : ℝ) / n ≤ ((m / n : ℕ) : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h1 : m < (m / n + 1) * n := by
      have := Nat.div_add_mod m n; have := Nat.mod_lt m h; nlinarith
    rw [div_le_iff₀ (by exact_mod_cast h)]
    exact_mod_cast h1.le

theorem oR_cast : ((4294967296 : ℕ) : ℝ) = oR := by norm_num [oR]

/-- The side of a squared radius `a / O`. -/
def SideOK (i : Bool) (a : ℝ) : Prop := if i then a ≤ oR else oR ≤ a

theorem isRoot_spec {num den y : ℕ} (h : isRoot num den y = true) :
    y * y * den ≤ num ∧ num < (y + 1) * (y + 1) * den := by
  unfold isRoot at h
  simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.mul_eq, Nat.add_eq] using h

theorem yS_nonneg {i : Bool} {A : ℝ} (h : SideOK i A) : 0 ≤ yS i A := by
  unfold yS
  refine mul_nonneg oR_pos.le ?_
  cases i
  · exact yOut_nonneg (by rw [le_div_iff₀ oR_pos]; simpa [SideOK] using h)
  · unfold ySide yIn; simp only [Bool.cond_true]; positivity

theorem root_bounds {Y num den : ℝ} {n d y : ℕ} (hd : 0 < den) (hY : 0 ≤ Y) (hsq : Y ^ 2 * den = num) (hn : (n : ℝ) = num)
    (hdn : (d : ℝ) = den) (h : isRoot n d y = true) : (y : ℝ) ≤ Y ∧ Y < y + 1 := by
  obtain ⟨h1, h2⟩ := isRoot_spec h
  have h1' : (y : ℝ) * y * d ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) < ((y : ℝ) + 1) * (y + 1) * d := by exact_mod_cast h2
  rw [hn, hdn, ← hsq] at h1' h2'
  constructor
  · have : (y : ℝ) * y ≤ Y ^ 2 := le_of_mul_le_mul_right h1' hd
    exact abs_le_of_sq_le_sq' (by nlinarith) hY |>.2
  · have : Y ^ 2 < ((y : ℝ) + 1) * (y + 1) := lt_of_mul_lt_mul_right h2' hd.le
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    nlinarith

/-- A checked node has the value of the radial function up to rounding. -/
theorem node_spec {i : Bool} {a y : ℕ} (h : nodeOK i a y = true) :
    SideOK i a ∧ (y : ℝ) ≤ yS i a ∧ yS i a < y + 1 := by
  cases i
  · simp only [nodeOK, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : oR ≤ (a : ℝ) := by rw [← oR_cast]; exact_mod_cast h1
    have hs : SideOK false (a : ℝ) := by simpa [SideOK] using h1'
    have ha : (0 : ℝ) < a := lt_of_lt_of_le oR_pos h1'
    refine ⟨hs, root_bounds (Y := yS false a)
      (num := 348 * ((a : ℝ) - oR) * (10000 * a * a + 5000 * oR * a - 5355 * oR ^ 2) ^ 2 * oR ^ 2)
      (den := (a : ℝ) ^ 5 * 100000000000) (by positivity) (yS_nonneg hs) ?_ ?_ ?_ h2⟩
    · have hA : (1 : ℝ) ≤ a / oR := by rw [le_div_iff₀ oR_pos]; linarith
      have ho := oR_pos
      have e1 : yS false a ^ 2 = oR ^ 2 * (theta0 * (1 - 1 / (a / oR)) *
          (1 + 1 / (2 * (a / oR)) - 0.5355 / (a / oR) ^ 2) ^ 2) := by
        unfold yS ySide yOut; simp only [Bool.cond_false]
        rw [mul_pow, mul_pow, Real.sq_sqrt]
        refine mul_nonneg (by norm_num [theta0]) ?_
        rw [sub_nonneg, div_le_one (by linarith)]; exact hA
      rw [e1]; unfold theta0; field_simp; ring
    · have e2 : (98782314514714648903680 : ℕ) ≤ 10000 * a * a + 21474836480000 * a := by
        have h3 := Nat.mul_le_mul h1 h1
        have h4 : 10000 * a * a = 10000 * (a * a) := by ring
        omega
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.pow_eq]
      push_cast [Nat.cast_sub h1, Nat.cast_sub e2]
      unfold oR; ring
    · simp only [Nat.mul_eq, Nat.pow_eq]; push_cast; ring
  · simp only [nodeOK, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : (a : ℝ) ≤ oR := by rw [← oR_cast]; exact_mod_cast h1
    have hs : SideOK true (a : ℝ) := by simpa [SideOK] using h1'
    refine ⟨hs, root_bounds (Y := yS true a) (num := 38025 * oR * (oR - a)) (den := 1000000) (by norm_num)
      (yS_nonneg hs) ?_ ?_ (by norm_num) h2⟩
    · have e1 : yS true a ^ 2 = oR ^ 2 * (0.038025 * (1 - a / oR)) := by
        unfold yS ySide; simp only [Bool.cond_true]
        rw [mul_pow, yIn_sq (by rw [div_le_one oR_pos]; exact h1')]
      have ho := oR_pos
      rw [e1]; field_simp; ring
    · simp only [Nat.sub_eq, Nat.mul_eq]; push_cast [Nat.cast_sub h1]; unfold oR; ring

/-! ### The interpolation data -/

theorem lin_scale {a b : ℝ} (u v x : ℝ) {c : ℝ} (hc : c ≠ 0) :
    lin (a / c) (b / c) u v (x / c) = lin a b u v x := by
  unfold lin
  rw [div_sub_div_same, div_sub_div_same, div_sub_div_same]
  rcases eq_or_ne (b - a) 0 with h | h
  · simp [h]
  · field_simp

theorem lin_mul (a b u v x c : ℝ) : c * lin a b u v x = lin a b (c * u) (c * v) x := by
  unfold lin; ring

theorem lin_sub_le {a b u v u' v' x e : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hu : |u - u'| ≤ e) (hv : |v - v'| ≤ e) :
    |lin a b u v x - lin a b u' v' x| ≤ e := by
  have h1 : 0 < b - a := by linarith
  have h : lin a b u v x - lin a b u' v' x
      = (1 - (x - a) / (b - a)) * (u - u') + (x - a) / (b - a) * (v - v') := by
    rw [lin_eq hab, lin_eq hab]; ring
  rw [h]
  exact abs_convex_le (div_nonneg (by linarith [hx.1]) h1.le) (by rw [div_le_one h1]; linarith [hx.2]) hu hv

/-- The error of the values, before rounding. -/
theorem yS_interp {i : Bool} {a₀ a₁ x : ℝ} (hab : a₀ < a₁) (hs₀ : SideOK i a₀) (hs₁ : SideOK i a₁)
    (hx : x ∈ Icc a₀ a₁) :
    |yS i x - lin a₀ a₁ (yS i a₀) (yS i a₁) x|
      ≤ ((bif i then 0 else theta0 * min 1 (11 * oR ^ 4 / a₀ ^ 4) * (a₁ - a₀) ^ 2 / 8)
          + (yS i a₁ - yS i a₀) ^ 2 / 4) / (yS i a₀ + yS i a₁) := by
  have ho := oR_pos
  have hab' : a₀ / oR < a₁ / oR := by gcongr
  have hx' : x / oR ∈ Icc (a₀ / oR) (a₁ / oR) := ⟨by have := hx.1; gcongr, by have := hx.2; gcongr⟩
  have key : ∀ e : ℝ, |ySide i (x / oR) - lin (a₀ / oR) (a₁ / oR) (ySide i (a₀ / oR)) (ySide i (a₁ / oR)) (x / oR)| ≤ e →
      |yS i x - lin a₀ a₁ (yS i a₀) (yS i a₁) x| ≤ oR * e := by
    intro e he
    rw [lin_scale _ _ _ ho.ne'] at he
    unfold yS
    rw [← lin_mul, ← mul_sub, abs_mul, abs_of_pos ho]
    gcongr
  cases i
  · have h1 : 1 ≤ a₀ / oR := by rw [le_div_iff₀ ho]; simpa [SideOK] using hs₀
    refine le_trans (key _ (yOut_interp hab' h1 hx')) (le_of_eq ?_)
    have e1 : (11 : ℝ) / (a₀ / oR) ^ 4 = 11 * oR ^ 4 / a₀ ^ 4 := by
      rw [div_pow]; field_simp
    simp only [Bool.cond_false, yS, ySide, e1]
    set m := min 1 (11 * oR ^ 4 / a₀ ^ 4)
    set p := yOut (a₀ / oR)
    set q := yOut (a₁ / oR)
    rcases eq_or_ne (p + q) 0 with h | h
    · have : oR * p + oR * q = 0 := by rw [← mul_add, h, mul_zero]
      rw [h, this]; simp
    · have h2 : oR * p + oR * q ≠ 0 := by rw [← mul_add]; exact mul_ne_zero ho.ne' h
      field_simp
  · have h1 : a₁ / oR ≤ 1 := by rw [div_le_one ho]; simpa [SideOK] using hs₁
    refine le_trans (key _ (yIn_interp hab' h1 hx')) (le_of_eq ?_)
    simp only [Bool.cond_true, yS, ySide]
    set p := yIn (a₀ / oR)
    set q := yIn (a₁ / oR)
    rcases eq_or_ne (p + q) 0 with h | h
    · have : oR * p + oR * q = 0 := by rw [← mul_add, h, mul_zero]
      rw [h, this]; simp
    · have h2 : oR * p + oR * q ≠ 0 := by rw [← mul_add]; exact mul_ne_zero ho.ne' h
      field_simp; ring

/-- The error of `A y²`, before rounding. -/
theorem xS_interp {i : Bool} {a₀ a₁ x : ℝ} (hab : a₀ < a₁) (hs₀ : SideOK i a₀) (hs₁ : SideOK i a₁)
    (hx : x ∈ Icc a₀ a₁) :
    |x * yS i x ^ 2 - lin a₀ a₁ (a₀ * yS i a₀ ^ 2) (a₁ * yS i a₁ ^ 2) x|
      ≤ bif i then 38025 * (a₁ - a₀) ^ 2 * oR / 4000000 else 12876 * (a₁ - a₀) ^ 2 * oR ^ 4 / (80000 * a₀ ^ 3) := by
  have ho := oR_pos
  have hab' : a₀ / oR < a₁ / oR := by gcongr
  have hx' : x / oR ∈ Icc (a₀ / oR) (a₁ / oR) := ⟨by have := hx.1; gcongr, by have := hx.2; gcongr⟩
  have key : ∀ e : ℝ, |x / oR * ySide i (x / oR) ^ 2 - lin (a₀ / oR) (a₁ / oR) (a₀ / oR * ySide i (a₀ / oR) ^ 2)
      (a₁ / oR * ySide i (a₁ / oR) ^ 2) (x / oR)| ≤ e →
      |x * yS i x ^ 2 - lin a₀ a₁ (a₀ * yS i a₀ ^ 2) (a₁ * yS i a₁ ^ 2) x| ≤ oR ^ 3 * e := by
    intro e he
    rw [lin_scale _ _ _ ho.ne'] at he
    have e1 : ∀ A : ℝ, A * yS i A ^ 2 = oR ^ 3 * (A / oR * ySide i (A / oR) ^ 2) := by
      intro A; unfold yS; field_simp
    rw [e1, e1, e1, ← lin_mul, ← mul_sub, abs_mul, abs_of_pos (pow_pos ho 3)]
    gcongr
  cases i
  · have h1 : 1 ≤ a₀ / oR := by rw [le_div_iff₀ ho]; simpa [SideOK] using hs₀
    have ha : 0 < a₀ := by have : oR ≤ a₀ := by simpa [SideOK] using hs₀
                           linarith
    refine le_trans (key _ (xOut_interp hab' h1 hx')) (le_of_eq ?_)
    simp only [Bool.cond_false, theta0]; field_simp; ring
  · have h1 : a₁ / oR ≤ 1 := by rw [div_le_one ho]; simpa [SideOK] using hs₁
    refine le_trans (key _ (xIn_interp hab' h1 hx')) (le_of_eq ?_)
    simp only [Bool.cond_true]; field_simp; ring

theorem errY_ge {i : Bool} {a₀ a₁ y₀ y₁ : ℕ} (hlt : a₀ < a₁) (hpos : 0 < y₀ + y₁) (h₀ : i = false → 0 < a₀) :
    ((bif i then 0 else theta0 * min 1 (11 * oR ^ 4 / (a₀ : ℝ) ^ 4) * ((a₁ : ℝ) - a₀) ^ 2 / 8)
      + (|(y₀ : ℝ) - y₁| + 1) ^ 2 / 4) / (y₀ + y₁) + 1 ≤ errY i a₀ a₁ y₀ y₁ := by
  have hp : (0 : ℝ) < y₀ + y₁ := by exact_mod_cast hpos
  cases i
  · have ha : (0 : ℝ) < a₀ := by exact_mod_cast h₀ rfl
    simp only [errY, Bool.cond_false, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.pow_eq, ndiv]
    set m := mn (11 * 2 ^ 128) (a₀ ^ 4) with hm
    set eg := 348 * (a₁ - a₀) ^ 2 * m / (2000 * a₀ ^ 4) + 1 with heg
    have h1 : 4 * (theta0 * min 1 (11 * oR ^ 4 / (a₀ : ℝ) ^ 4) * ((a₁ : ℝ) - a₀) ^ 2 / 8) ≤ (eg : ℝ) := by
      have h2 := div_le_floor (348 * (a₁ - a₀) ^ 2 * m) (2000 * a₀ ^ 4)
      rw [heg]; push_cast at h2 ⊢
      refine le_trans (le_of_eq ?_) h2
      have h3 : (m : ℝ) = min 1 (11 * oR ^ 4 / (a₀ : ℝ) ^ 4) * (a₀ : ℝ) ^ 4 := by
        have : (0 : ℝ) < (a₀ : ℝ) ^ 4 := by positivity
        rw [min_mul_of_nonneg _ _ this.le, one_mul, div_mul_cancel₀ _ this.ne', min_comm, hm, mn_eq, Nat.cast_min]
        congr 1
        · unfold oR; norm_num
        · push_cast; rfl
      rw [Nat.cast_sub hlt.le, h3]; unfold theta0; field_simp; ring
    have h2 := div_le_floor (eg + (Cert.dist y₀ y₁ + 1) ^ 2) (4 * (y₀ + y₁))
    push_cast at h2 ⊢
    rw [dist_cast] at h2
    have h4 : (theta0 * min 1 (11 * oR ^ 4 / (a₀ : ℝ) ^ 4) * ((a₁ : ℝ) - a₀) ^ 2 / 8 + (|(y₀ : ℝ) - y₁| + 1) ^ 2 / 4)
        / (y₀ + y₁) ≤ ((eg : ℝ) + (|(y₀ : ℝ) - y₁| + 1) ^ 2) / (4 * (y₀ + y₁)) := by
      rw [div_le_div_iff₀ hp (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]
    linarith
  · simp only [errY, Bool.cond_true, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, ndiv]
    have h2 := div_le_floor ((Cert.dist y₀ y₁ + 1) ^ 2) (4 * (y₀ + y₁))
    push_cast at h2 ⊢
    rw [dist_cast] at h2
    have h4 : (0 + (|(y₀ : ℝ) - y₁| + 1) ^ 2 / 4) / (y₀ + y₁) = (|(y₀ : ℝ) - y₁| + 1) ^ 2 / (4 * (y₀ + y₁)) := by
      field_simp; ring
    rw [h4]; linarith

/-- The distance from 1 in the units of the certificate. -/
theorem dist_oR (a : ℕ) : (Cert.dist a 4294967296 : ℝ) = |(a : ℝ) - oR| := by rw [dist_cast, oR_cast]

theorem errZ_cast (a₀ a₁ y₀ y₁ e₀ e₁ ey : ℕ) :
    (errZ a₀ a₁ y₀ y₁ e₀ e₁ ey : ℝ)
      = (((a₁ - a₀) * Cert.dist y₀ y₁ / 4 : ℕ) : ℝ) + 1 + max (e₀ : ℝ) e₁ * ey := by
  have h : errZ a₀ a₁ y₀ y₁ e₀ e₁ ey = (a₁ - a₀) * Cert.dist y₀ y₁ / 4 + 1 + mx e₀ e₁ * ey := rfl
  rw [h, mx_eq]; push_cast; rfl

theorem errX_in (a₀ a₁ y₀ y₁ : ℕ) :
    errX true a₀ a₁ y₀ y₁ = 38025 * (a₁ - a₀) ^ 2 * 2 ^ 32 / 4000000 + 1 + a₁ * (2 * (y₀ + y₁) + 1) := by
  unfold errX
  rw [Bool.cond_true, Nat.add_eq, Nat.add_eq, ndiv, Nat.mul_eq, Nat.mul_eq, Nat.pow_eq, Nat.pow_eq, Nat.sub_eq,
    Nat.mul_eq, Nat.add_eq, Nat.mul_eq, Nat.add_eq]

theorem errX_out (a₀ a₁ y₀ y₁ : ℕ) :
    errX false a₀ a₁ y₀ y₁ = 12876 * (a₁ - a₀) ^ 2 * 2 ^ 128 / (80000 * a₀ ^ 3) + 1 + a₁ * (2 * (y₀ + y₁) + 1) := by
  simp only [errX, Bool.cond_false, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, ndiv, Nat.pow_eq]

theorem errX_ge {i : Bool} {a₀ a₁ y₀ y₁ : ℕ} (hlt : a₀ < a₁) :
    (bif i then 38025 * ((a₁ : ℝ) - a₀) ^ 2 * oR / 4000000 else 12876 * ((a₁ : ℝ) - a₀) ^ 2 * oR ^ 4 / (80000 * (a₀ : ℝ) ^ 3))
      + a₁ * (2 * ((y₀ : ℝ) + y₁) + 1) ≤ errX i a₀ a₁ y₀ y₁ := by
  cases i
  · have h := errX_out a₀ a₁ y₀ y₁
    have m3 := div_le_floor (12876 * (a₁ - a₀) ^ 2 * 2 ^ 128) (80000 * a₀ ^ 3)
    have ho : oR ^ 4 = (2 : ℝ) ^ 128 := by unfold oR; norm_num
    rw [h, Bool.cond_false, ho]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at m3
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    push_cast at m3 ⊢
    linarith
  · have h := errX_in a₀ a₁ y₀ y₁
    have m3 := div_le_floor (38025 * (a₁ - a₀) ^ 2 * 2 ^ 32) 4000000
    have ho : oR = (2 : ℝ) ^ 32 := by unfold oR; norm_num
    rw [h, Bool.cond_true, ho]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hlt.le, Nat.cast_pow] at m3
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    push_cast at m3 ⊢
    linarith

/-- The error of the values. -/
theorem jet_hy {i : Bool} {a₀ a₁ y₀ y₁ : ℕ} (s₀ : SideOK i a₀) (l₀ : (y₀ : ℝ) ≤ yS i a₀) (u₀ : yS i a₀ < y₀ + 1)
    (s₁ : SideOK i a₁) (l₁ : (y₁ : ℝ) ≤ yS i a₁) (u₁ : yS i a₁ < y₁ + 1)
    (hlt : a₀ < a₁) (hpos : 0 < y₀ + y₁) {A : ℝ} (hA : A ∈ Icc (a₀ : ℝ) a₁) :
    |yS i A - lin a₀ a₁ y₀ y₁ A| ≤ errY i a₀ a₁ y₀ y₁ := by
  have hlt' : (a₀ : ℝ) < a₁ := by exact_mod_cast hlt
  have h0 : (0 : ℝ) ≤ a₀ := Nat.cast_nonneg _
  have hp : (0 : ℝ) < (y₀ : ℝ) + y₁ := by exact_mod_cast hpos
  have e1 := yS_interp hlt' s₀ s₁ hA
  have e2 : |lin a₀ a₁ (yS i a₀) (yS i a₁) A - lin a₀ a₁ y₀ y₁ A| ≤ 1 :=
    lin_sub_le hlt' hA (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  refine le_trans ?_ (errY_ge (i := i) hlt hpos ?_)
  · have e3 : |yS i A - lin a₀ a₁ y₀ y₁ A| ≤ |yS i A - lin a₀ a₁ (yS i a₀) (yS i a₁) A|
        + |lin a₀ a₁ (yS i a₀) (yS i a₁) A - lin a₀ a₁ y₀ y₁ A| := abs_sub_le _ _ _
    refine le_trans e3 (add_le_add (le_trans e1 ?_) e2)
    have h5 : (yS i a₁ - yS i a₀) ^ 2 ≤ (|(y₀ : ℝ) - y₁| + 1) ^ 2 := by
      rw [← sq_abs (yS i a₁ - yS i a₀)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := abs_le.mp (le_refl |(y₀ : ℝ) - y₁|)
      rw [abs_le]; constructor <;> linarith
    have h6 : (0 : ℝ) ≤ bif i then 0 else theta0 * min 1 (11 * oR ^ 4 / (a₀ : ℝ) ^ 4) * ((a₁ : ℝ) - a₀) ^ 2 / 8 := by
      have := oR_pos
      cases i <;> simp only [Bool.cond_true, Bool.cond_false, le_refl]
      have : (0 : ℝ) ≤ min 1 (11 * oR ^ 4 / (a₀ : ℝ) ^ 4) := le_min zero_le_one (by positivity)
      have : (0 : ℝ) ≤ theta0 := by norm_num [theta0]
      positivity
    exact div_le_div₀ (by positivity) (by linarith) hp (by linarith)
  · rintro rfl
    have : oR ≤ (a₀ : ℝ) := by simpa [SideOK] using s₀
    have : (0 : ℝ) < a₀ := lt_of_lt_of_le oR_pos this
    exact_mod_cast this

/-- The error of `(A - 1) y` from that of `y`. -/
theorem jet_hz {a₀ a₁ y₀ y₁ e A Y : ℝ} (hlt : a₀ < a₁) (hA : A ∈ Icc a₀ a₁) (h : |Y - lin a₀ a₁ y₀ y₁ A| ≤ e) :
    |(A - oR) * Y - lin a₀ a₁ ((a₀ - oR) * y₀) ((a₁ - oR) * y₁) A|
      ≤ (a₁ - a₀) * |y₀ - y₁| / 4 + max |a₀ - oR| |a₁ - oR| * e := by
  have hba : 0 < a₁ - a₀ := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (A - a₀) / (a₁ - a₀) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith [hA.1]) hba.le
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hba]; linarith [hA.2]
  have hA' : A = (1 - s) * a₀ + s * a₁ := by rw [hs]; field_simp; ring
  rw [lin_eq hlt, ← hs] at h ⊢
  have key : (A - oR) * Y - ((1 - s) * ((a₀ - oR) * y₀) + s * ((a₁ - oR) * y₁))
      = (A - oR) * (Y - ((1 - s) * y₀ + s * y₁)) - s * (1 - s) * ((a₁ - a₀) * (y₁ - y₀)) := by
    rw [hA']; ring
  rw [key]
  have m1 : |A - oR| ≤ max |a₀ - oR| |a₁ - oR| := by
    have : A - oR = (1 - s) * (a₀ - oR) + s * (a₁ - oR) := by rw [hA']; ring
    rw [this]; exact abs_convex_le hs0 hs1 (le_max_left _ _) (le_max_right _ _)
  have m2 : |s * (1 - s) * ((a₁ - a₀) * (y₁ - y₀))| ≤ (a₁ - a₀) * |y₀ - y₁| / 4 := by
    rw [abs_mul, abs_mul (a₁ - a₀), abs_of_pos hba, abs_sub_comm y₁]
    have h1 : |s * (1 - s)| ≤ 1 / 4 := by
      rw [abs_of_nonneg (mul_nonneg hs0 (by linarith))]; nlinarith [sq_nonneg (s - 1 / 2)]
    have h2 : 0 ≤ (a₁ - a₀) * |y₀ - y₁| := mul_nonneg hba.le (abs_nonneg _)
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul]
  have m4 := mul_le_mul m1 h (abs_nonneg _) (le_trans (abs_nonneg _) m1)
  linarith

/-- The error of `A y²`. -/
theorem jet_hx {i : Bool} {a₀ a₁ y₀ y₁ : ℕ} (s₀ : SideOK i a₀) (l₀ : (y₀ : ℝ) ≤ yS i a₀) (u₀ : yS i a₀ < y₀ + 1)
    (s₁ : SideOK i a₁) (l₁ : (y₁ : ℝ) ≤ yS i a₁) (u₁ : yS i a₁ < y₁ + 1) (hlt : a₀ < a₁)
    {A : ℝ} (hA : A ∈ Icc (a₀ : ℝ) a₁) :
    |A * yS i A ^ 2 - lin a₀ a₁ (a₀ * (y₀ : ℝ) ^ 2) (a₁ * (y₁ : ℝ) ^ 2) A| ≤ errX i a₀ a₁ y₀ y₁ := by
  have hlt' : (a₀ : ℝ) < a₁ := by exact_mod_cast hlt
  have h0 : (0 : ℝ) ≤ a₀ := Nat.cast_nonneg _
  have e1 := xS_interp hlt' s₀ s₁ hA
  have ha1 : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ y₀ := Nat.cast_nonneg _
  have q1 : (0 : ℝ) ≤ y₁ := Nat.cast_nonneg _
  have e2 : |lin a₀ a₁ (a₀ * yS i a₀ ^ 2) (a₁ * yS i a₁ ^ 2) A - lin a₀ a₁ (a₀ * (y₀ : ℝ) ^ 2) (a₁ * (y₁ : ℝ) ^ 2) A|
      ≤ a₁ * (2 * ((y₀ : ℝ) + y₁) + 1) := by
    refine lin_sub_le hlt' hA ?_ ?_
    · rw [← mul_sub, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by nlinarith)]
      have : yS i a₀ ^ 2 - (y₀ : ℝ) ^ 2 ≤ 2 * ((y₀ : ℝ) + y₁) + 1 := by nlinarith
      have h7 : 0 ≤ yS i a₀ ^ 2 - (y₀ : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul hlt'.le this h7 ha1
    · rw [← mul_sub, abs_mul, abs_of_nonneg ha1, abs_of_nonneg (by nlinarith)]
      have : yS i a₁ ^ 2 - (y₁ : ℝ) ^ 2 ≤ 2 * ((y₀ : ℝ) + y₁) + 1 := by nlinarith
      gcongr
  exact le_trans (abs_sub_le _ _ _) (le_trans (add_le_add e1 e2) (errX_ge hlt))

/-- The checked nodes and the computed errors give interpolation data. -/
theorem jet_of_nodes {i : Bool} {a₀ a₁ y₀ y₁ : ℕ} (hn₀ : nodeOK i a₀ y₀ = true) (hn₁ : nodeOK i a₁ y₁ = true)
    (hlt : a₀ < a₁) (hpos : 0 < y₀ + y₁) :
    Jet i a₀ a₁ y₀ y₁ (errY i a₀ a₁ y₀ y₁)
      (errZ a₀ a₁ y₀ y₁ (Cert.dist a₀ 4294967296) (Cert.dist a₁ 4294967296) (errY i a₀ a₁ y₀ y₁))
      (errX i a₀ a₁ y₀ y₁) := by
  obtain ⟨s₀, l₀, u₀⟩ := node_spec hn₀
  obtain ⟨s₁, l₁, u₁⟩ := node_spec hn₁
  have hlt' : (a₀ : ℝ) < a₁ := by exact_mod_cast hlt
  refine ⟨hlt', Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, ?_,
    fun A hA => jet_hy s₀ l₀ u₀ s₁ l₁ u₁ hlt hpos hA, ?_, fun A hA => jet_hx s₀ l₀ u₀ s₁ l₁ u₁ hlt hA⟩
  · cases i
    · simpa [SideOK] using s₀
    · simpa [SideOK] using s₁
  · intro A hA
    refine le_trans (jet_hz hlt' hA (jet_hy s₀ l₀ u₀ s₁ l₁ u₁ hlt hpos hA)) ?_
    rw [errZ_cast, dist_oR, dist_oR]
    have m3 := div_le_floor ((a₁ - a₀) * Cert.dist y₀ y₁) 4
    rw [Nat.cast_mul, Nat.cast_sub hlt.le, dist_cast] at m3
    push_cast at m3 ⊢
    linarith

end HubbardFerro.Cert3D
