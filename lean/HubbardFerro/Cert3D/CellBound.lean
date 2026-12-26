-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.OneDim
public import HubbardTexture.Box.Jensen

/-! # The bound of `phi` on a rectangle by the values at the corners

Lengths are measured in the units of the certificate: `O = 2³²`, the squared radii are `A / O`, `k = |K|²` is `k / O`, and
the values of the radial function are `y / O`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- `2³²` as a real number. -/
def oR : ℝ := 4294967296

theorem oR_pos : 0 < oR := by norm_num [oR]

/-- `|ξ(r)| / r` in the units of the certificate. -/
def yS (i : Bool) (A : ℝ) : ℝ := oR * ySide i (A / oR)

/-- The interpolation data of one interval of squared radii: the values `y₀, y₁` at the ends `a₀, a₁`, and the errors
of the linear interpolations of `y`, `(A - 1) y` and `A y²`. -/
structure Jet (i : Bool) (a₀ a₁ y₀ y₁ ey ez ex : ℝ) : Prop where
  lt : a₀ < a₁
  a_nonneg : 0 ≤ a₀
  y0_nonneg : 0 ≤ y₀
  y1_nonneg : 0 ≤ y₁
  side : if i then a₁ ≤ oR else oR ≤ a₀
  hy : ∀ A ∈ Icc a₀ a₁, |yS i A - lin a₀ a₁ y₀ y₁ A| ≤ ey
  hz : ∀ A ∈ Icc a₀ a₁, |(A - oR) * yS i A - lin a₀ a₁ ((a₀ - oR) * y₀) ((a₁ - oR) * y₁) A| ≤ ez
  hx : ∀ A ∈ Icc a₀ a₁, |A * yS i A ^ 2 - lin a₀ a₁ (a₀ * y₀ ^ 2) (a₁ * y₁ ^ 2) A| ≤ ex

theorem lin_eq {a b : ℝ} (hab : a < b) (u v x : ℝ) :
    lin a b u v x = (1 - (x - a) / (b - a)) * u + (x - a) / (b - a) * v := by
  have h : b - a ≠ 0 := by linarith
  unfold lin; field_simp; ring

theorem abs_convex_le {s u v M : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |(1 - s) * u + s * v| ≤ M := by
  rw [abs_le] at *
  constructor <;> nlinarith

theorem prod_err {p q p' q' P Q e f : ℝ} (hp : |p - p'| ≤ e) (hq : |q - q'| ≤ f) (hP : |p'| ≤ P) (hQ : |q'| ≤ Q) :
    |p * q - p' * q'| ≤ P * f + (Q + f) * e := by
  have h1 : p * q - p' * q' = p' * (q - q') + q * (p - p') := by ring
  have h2 : |q| ≤ Q + f := by
    calc |q| = |q' + (q - q')| := by ring_nf
      _ ≤ |q'| + |q - q'| := abs_add_le _ _
      _ ≤ Q + f := by linarith
  rw [h1]
  calc |p' * (q - q') + q * (p - p')| ≤ |p' * (q - q')| + |q * (p - p')| := abs_add_le _ _
    _ = |p'| * |q - q'| + |q| * |p - p'| := by rw [abs_mul, abs_mul]
    _ ≤ P * f + (Q + f) * e := by
        have := abs_nonneg p'; have := abs_nonneg q; have := abs_nonneg (p - p'); have := abs_nonneg (q - q')
        gcongr <;> linarith

/-- `|Φ₀(p) - Φ₀(p')|²` in the units of the certificate, from the values of `y` and `v`. -/
def nR (σ A B y v k : ℝ) : ℝ := A * y ^ 2 + B * v ^ 2 - σ * (y * v * (A + B - k))

theorem nSide_eq (i j : Bool) (A B k : ℝ) :
    nSide i j (A / oR) (B / oR) (k / oR) * oR ^ 3 = nR (sgn2 i j) A B (yS i A) (yS j B) k := by
  have h : oR ≠ 0 := oR_pos.ne'
  unfold nSide nR yS; field_simp

theorem abs_sgn2 (i j : Bool) : |sgn2 i j| = 1 := by
  cases i <;> cases j <;> simp [sgn2]

/-- The error of the bilinear interpolation of `|Φ₀(p) - Φ₀(p')|²`. -/
theorem nR_interp {i j : Bool} {a₀ a₁ y₀ y₁ ey ez ex b₀ b₁ v₀ v₁ fy fz fx : ℝ} (J₁ : Jet i a₀ a₁ y₀ y₁ ey ez ex)
    (J₂ : Jet j b₀ b₁ v₀ v₁ fy fz fx) {Y Z V W h k A B s t : ℝ} (hY₀ : y₀ ≤ Y) (hY₁ : y₁ ≤ Y) (hV₀ : v₀ ≤ V) (hV₁ : v₁ ≤ V)
    (hZ₀ : |a₀ - oR| * y₀ ≤ Z) (hZ₁ : |a₁ - oR| * y₁ ≤ Z) (hW₀ : |b₀ - oR| * v₀ ≤ W) (hW₁ : |b₁ - oR| * v₁ ≤ W)
    (hk : |2 * oR - k| ≤ h) (hA : A ∈ Icc a₀ a₁) (hB : B ∈ Icc b₀ b₁) (hs : s = (A - a₀) / (a₁ - a₀))
    (ht : t = (B - b₀) / (b₁ - b₀)) :
    |nR (sgn2 i j) A B (yS i A) (yS j B) k
        - ((1 - s) * ((1 - t) * nR (sgn2 i j) a₀ b₀ y₀ v₀ k + t * nR (sgn2 i j) a₀ b₁ y₀ v₁ k)
          + s * ((1 - t) * nR (sgn2 i j) a₁ b₀ y₁ v₀ k + t * nR (sgn2 i j) a₁ b₁ y₁ v₁ k))|
      ≤ ex + fx + (Z * fy + (V + fy) * ez) + (Y * fz + (W + fz) * ey) + h * (Y * fy + (V + fy) * ey) := by
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith [hA.1]) (by linarith [J₁.lt])
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith [J₁.lt])]; linarith [hA.2]
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith [hB.1]) (by linarith [J₂.lt])
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith [J₂.lt])]; linarith [hB.2]
  have e1 := J₁.hy A hA
  have e2 := J₁.hz A hA
  have e3 := J₁.hx A hA
  have f1 := J₂.hy B hB
  have f2 := J₂.hz B hB
  have f3 := J₂.hx B hB
  rw [lin_eq J₁.lt, ← hs] at e1 e2 e3
  rw [lin_eq J₂.lt, ← ht] at f1 f2 f3
  set y := yS i A with hyd
  set v := yS j B with hvd
  have bY : |(1 - s) * y₀ + s * y₁| ≤ Y :=
    abs_convex_le hs0 hs1 (by rwa [abs_of_nonneg J₁.y0_nonneg]) (by rwa [abs_of_nonneg J₁.y1_nonneg])
  have bV : |(1 - t) * v₀ + t * v₁| ≤ V :=
    abs_convex_le ht0 ht1 (by rwa [abs_of_nonneg J₂.y0_nonneg]) (by rwa [abs_of_nonneg J₂.y1_nonneg])
  have bZ : |(1 - s) * ((a₀ - oR) * y₀) + s * ((a₁ - oR) * y₁)| ≤ Z :=
    abs_convex_le hs0 hs1 (by rwa [abs_mul, abs_of_nonneg J₁.y0_nonneg]) (by rwa [abs_mul, abs_of_nonneg J₁.y1_nonneg])
  have bW : |(1 - t) * ((b₀ - oR) * v₀) + t * ((b₁ - oR) * v₁)| ≤ W :=
    abs_convex_le ht0 ht1 (by rwa [abs_mul, abs_of_nonneg J₂.y0_nonneg]) (by rwa [abs_mul, abs_of_nonneg J₂.y1_nonneg])
  have p1 := prod_err e2 f1 bZ bV
  have p2 := prod_err e1 f2 bY bW
  have p3 := prod_err e1 f1 bY bV
  have hσ := abs_sgn2 i j
  set σ := sgn2 i j
  have key : nR σ A B y v k
        - ((1 - s) * ((1 - t) * nR σ a₀ b₀ y₀ v₀ k + t * nR σ a₀ b₁ y₀ v₁ k)
          + s * ((1 - t) * nR σ a₁ b₀ y₁ v₀ k + t * nR σ a₁ b₁ y₁ v₁ k))
      = (A * y ^ 2 - ((1 - s) * (a₀ * y₀ ^ 2) + s * (a₁ * y₁ ^ 2)))
        + (B * v ^ 2 - ((1 - t) * (b₀ * v₀ ^ 2) + t * (b₁ * v₁ ^ 2)))
        - σ * (((A - oR) * y * v - ((1 - s) * ((a₀ - oR) * y₀) + s * ((a₁ - oR) * y₁)) * ((1 - t) * v₀ + t * v₁))
          + (y * ((B - oR) * v) - ((1 - s) * y₀ + s * y₁) * ((1 - t) * ((b₀ - oR) * v₀) + t * ((b₁ - oR) * v₁)))
          + (2 * oR - k) * (y * v - ((1 - s) * y₀ + s * y₁) * ((1 - t) * v₀ + t * v₁))) := by
    unfold nR; ring
  rw [key]
  have p4 : |(2 * oR - k) * (y * v - ((1 - s) * y₀ + s * y₁) * ((1 - t) * v₀ + t * v₁))| ≤ h * (Y * fy + (V + fy) * ey) := by
    rw [abs_mul]
    exact mul_le_mul hk p3 (abs_nonneg _) (le_trans (abs_nonneg _) hk)
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul, hσ, one_mul]
  refine le_trans (add_le_add (abs_add_le _ _) (le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl))) ?_
  linarith

/-- The numerator `b` in the units of the certificate, as a function of the number `n = |Φ₀(p) - Φ₀(p')|²`. -/
def bR (i j : Bool) (A B k n : ℝ) : ℝ :=
  bif i && j then n + theta0 * k * oR ^ 2
  else 2 * ((bif i then oR - A else 0) + (bif j then oR - B else 0)) * oR ^ 2 + theta0 * k * oR ^ 2 - n

/-- `|e| + |e'|` in the units of the certificate. -/
def sR (i j : Bool) (A B : ℝ) : ℝ := ((bif i then oR - A else A - oR) + (bif j then oR - B else B - oR)) * oR ^ 2

theorem phiSide_eq (i j : Bool) (A B k : ℝ) :
    phiSide i j (A / oR) (B / oR) (k / oR)
      = bR i j A B k (nR (sgn2 i j) A B (yS i A) (yS j B) k) ^ 2
        / (4 * (sR i j A B - nR (sgn2 i j) A B (yS i A) (yS j B) k)) / oR ^ 3 := by
  have h : oR ≠ 0 := oR_pos.ne'
  have hb : bR i j A B k (nR (sgn2 i j) A B (yS i A) (yS j B) k) = bSide i j (A / oR) (B / oR) (k / oR) * oR ^ 3 := by
    rw [← nSide_eq]
    cases i <;> cases j <;> simp only [bR, bSide, mSide, Bool.and_self, Bool.and_false, Bool.false_and, Bool.and_true,
      Bool.cond_true, Bool.cond_false] <;> field_simp <;> ring
  have hu : sR i j A B - nR (sgn2 i j) A B (yS i A) (yS j B) k = uSide i j (A / oR) (B / oR) (k / oR) * oR ^ 3 := by
    rw [← nSide_eq]
    cases i <;> cases j <;> simp only [sR, uSide, eSide, Bool.cond_true, Bool.cond_false] <;> field_simp <;> ring
  rw [hb, hu]
  unfold phiSide
  rcases eq_or_ne (uSide i j (A / oR) (B / oR) (k / oR)) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- What a corner of a rectangle contributes: `t ≥ (|b| + E)² / (U - E)`, and `U - E > 0`. -/
def CornerOK (i j : Bool) (a y b v k E t : ℝ) : Prop :=
  0 < sR i j a b - nR (sgn2 i j) a b y v k - E ∧
    (|bR i j a b k (nR (sgn2 i j) a b y v k)| + E) ^ 2 / (sR i j a b - nR (sgn2 i j) a b y v k - E) ≤ t

/-- The bound at a point of a rectangle, for `k` between `k₁` and `k₂`. -/
theorem phi_cell {i j : Bool} {a₀ a₁ y₀ y₁ ey ez ex b₀ b₁ v₀ v₁ fy fz fx : ℝ} (J₁ : Jet i a₀ a₁ y₀ y₁ ey ez ex)
    (J₂ : Jet j b₀ b₁ v₀ v₁ fy fz fx) {Y Z V W h k₁ k₂ E : ℝ} (hY₀ : y₀ ≤ Y) (hY₁ : y₁ ≤ Y) (hV₀ : v₀ ≤ V) (hV₁ : v₁ ≤ V)
    (hZ₀ : |a₀ - oR| * y₀ ≤ Z) (hZ₁ : |a₁ - oR| * y₁ ≤ Z) (hW₀ : |b₀ - oR| * v₀ ≤ W) (hW₁ : |b₁ - oR| * v₁ ≤ W)
    (hk₁ : |2 * oR - k₁| ≤ h) (hk₂ : |2 * oR - k₂| ≤ h)
    (hE : ex + fx + (Z * fy + (V + fy) * ez) + (Y * fz + (W + fz) * ey) + h * (Y * fy + (V + fy) * ey) ≤ E)
    {t₀₀ t₀₁ t₁₀ t₁₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ : ℝ}
    (c₀₀ : CornerOK i j a₀ y₀ b₀ v₀ k₁ E t₀₀) (c₀₁ : CornerOK i j a₀ y₀ b₁ v₁ k₁ E t₀₁)
    (c₁₀ : CornerOK i j a₁ y₁ b₀ v₀ k₁ E t₁₀) (c₁₁ : CornerOK i j a₁ y₁ b₁ v₁ k₁ E t₁₁)
    (c'₀₀ : CornerOK i j a₀ y₀ b₀ v₀ k₂ E t'₀₀) (c'₀₁ : CornerOK i j a₀ y₀ b₁ v₁ k₂ E t'₀₁)
    (c'₁₀ : CornerOK i j a₁ y₁ b₀ v₀ k₂ E t'₁₀) (c'₁₁ : CornerOK i j a₁ y₁ b₁ v₁ k₂ E t'₁₁)
    {A B l : ℝ} (hA : A ∈ Icc a₀ a₁) (hB : B ∈ Icc b₀ b₁) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    phiSide i j (A / oR) (B / oR) (((1 - l) * k₁ + l * k₂) / oR)
      ≤ ((1 - l) * bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ A B + l * bilin a₀ a₁ b₀ b₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ A B) / (4 * oR ^ 3) := by
  obtain ⟨s, hs⟩ : ∃ s, s = (A - a₀) / (a₁ - a₀) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (B - b₀) / (b₁ - b₀) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith [hA.1]) (by linarith [J₁.lt])
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith [J₁.lt])]; linarith [hA.2]
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith [hB.1]) (by linarith [J₂.lt])
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith [J₂.lt])]; linarith [hB.2]
  have hA' : A = (1 - s) * a₀ + s * a₁ := by
    have : a₁ - a₀ ≠ 0 := by linarith [J₁.lt]
    rw [hs]; field_simp; ring
  have hB' : B = (1 - t) * b₀ + t * b₁ := by
    have : b₁ - b₀ ≠ 0 := by linarith [J₂.lt]
    rw [ht]; field_simp; ring
  have hbil : ∀ u₀₀ u₀₁ u₁₀ u₁₁ : ℝ, bilin a₀ a₁ b₀ b₁ u₀₀ u₀₁ u₁₀ u₁₁ A B
      = (1 - s) * ((1 - t) * u₀₀ + t * u₀₁) + s * ((1 - t) * u₁₀ + t * u₁₁) := by
    intro u₀₀ u₀₁ u₁₀ u₁₁
    have h1 : a₁ - a₀ ≠ 0 := by linarith [J₁.lt]
    have h2 : b₁ - b₀ ≠ 0 := by linarith [J₂.lt]
    rw [hs, ht]; unfold bilin; field_simp; ring
  set k := (1 - l) * k₁ + l * k₂ with hkd
  have hk : |2 * oR - k| ≤ h := by
    have : 2 * oR - k = (1 - l) * (2 * oR - k₁) + l * (2 * oR - k₂) := by rw [hkd]; ring
    rw [this]; exact abs_convex_le hl0 hl1 hk₁ hk₂
  have hN := nR_interp J₁ J₂ hY₀ hY₁ hV₀ hV₁ hZ₀ hZ₁ hW₀ hW₁ hk hA hB hs ht
  have hN := le_trans hN hE
  set σ := sgn2 i j with hσ
  set n := nR σ A B (yS i A) (yS j B) k with hn
  -- the eight corners
  let a : Bool → ℝ := fun p => bif p then a₁ else a₀
  let y : Bool → ℝ := fun p => bif p then y₁ else y₀
  let b : Bool → ℝ := fun q => bif q then b₁ else b₀
  let v : Bool → ℝ := fun q => bif q then v₁ else v₀
  let κ : Bool → ℝ := fun e => bif e then k₂ else k₁
  let w : Bool × Bool × Bool → ℝ := fun x =>
    (bif x.1 then s else 1 - s) * ((bif x.2.1 then t else 1 - t) * (bif x.2.2 then l else 1 - l))
  let m : Bool × Bool × Bool → ℝ := fun x => nR σ (a x.1) (b x.2.1) (y x.1) (v x.2.1) (κ x.2.2)
  let β : Bool × Bool × Bool → ℝ := fun x => |bR i j (a x.1) (b x.2.1) (κ x.2.2) (m x)| + E
  let u : Bool × Bool × Bool → ℝ := fun x => sR i j (a x.1) (b x.2.1) - m x - E
  let T : Bool × Bool × Bool → ℝ := fun x => bif x.1 then (bif x.2.1 then (bif x.2.2 then t'₁₁ else t₁₁) else
    (bif x.2.2 then t'₁₀ else t₁₀)) else (bif x.2.1 then (bif x.2.2 then t'₀₁ else t₀₁) else (bif x.2.2 then t'₀₀ else t₀₀))
  have hc : ∀ x, 0 < u x ∧ β x ^ 2 / u x ≤ T x := by
    rintro ⟨p, q, e⟩
    cases p <;> cases q <;> cases e
    · exact c₀₀
    · exact c'₀₀
    · exact c₀₁
    · exact c'₀₁
    · exact c₁₀
    · exact c'₁₀
    · exact c₁₁
    · exact c'₁₁
  have hw : ∀ x ∈ Finset.univ, 0 ≤ w x := by
    rintro ⟨p, q, e⟩ -
    have h1 : 0 ≤ 1 - s := by linarith
    have h2 : 0 ≤ 1 - t := by linarith
    have h3 : 0 ≤ 1 - l := by linarith
    cases p <;> cases q <;> cases e <;> simp only [w, Bool.cond_true, Bool.cond_false] <;> positivity
  have hw1 : ∑ x, w x = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, Bool.cond_true, Bool.cond_false]; ring
  have hm : ∑ x, w x * m x = (1 - s) * ((1 - t) * nR σ a₀ b₀ y₀ v₀ k + t * nR σ a₀ b₁ y₀ v₁ k)
          + s * ((1 - t) * nR σ a₁ b₀ y₁ v₀ k + t * nR σ a₁ b₁ y₁ v₁ k) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, m, a, b, y, v, κ, Bool.cond_true, Bool.cond_false, nR, hkd]; ring
  rw [← hm] at hN
  have hEE : ∑ x, w x * E = E := by rw [← Finset.sum_mul, hw1, one_mul]
  have hbsum : bR i j A B k n = ∑ x, w x * bR i j (a x.1) (b x.2.1) (κ x.2.2) (m x)
      + (bif i && j then 1 else -1) * (n - ∑ x, w x * m x) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, a, b, κ, Bool.cond_true, Bool.cond_false]
    rw [hA', hB', hkd]
    cases i <;> cases j <;> simp only [bR, Bool.and_self, Bool.and_false, Bool.false_and, Bool.and_true, Bool.cond_true,
      Bool.cond_false] <;> ring
  have hβ : |bR i j A B k n| ≤ ∑ x, w x * β x := by
    have e1 : ∑ x, w x * β x = ∑ x, w x * |bR i j (a x.1) (b x.2.1) (κ x.2.2) (m x)| + E := by
      simp only [β, mul_add, Finset.sum_add_distrib, hEE]
    rw [e1, hbsum]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x hx => ?_)
      rw [abs_mul, abs_of_nonneg (hw x hx)]
    · rw [abs_mul]
      have : |(bif i && j then (1 : ℝ) else -1)| = 1 := by cases i <;> cases j <;> simp
      rw [this, one_mul]; exact hN
  have hυ : ∑ x, w x * u x ≤ sR i j A B - n := by
    have e1 : ∑ x, w x * u x = sR i j A B - ∑ x, w x * m x - E := by
      have : ∑ x, w x * sR i j (a x.1) (b x.2.1) = sR i j A B := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, a, b, Bool.cond_true, Bool.cond_false]
        rw [hA', hB']
        cases i <;> cases j <;> simp only [sR, Bool.cond_true, Bool.cond_false] <;> ring
      simp only [u, mul_sub, Finset.sum_sub_distrib, hEE, this]
    rw [e1]; have := (abs_le.mp hN).2; linarith
  have main := sq_div_le_sum Finset.univ w β u hw hw1 (fun x _ => (hc x).1) hβ hυ
  have hT : ∑ x, w x * (β x ^ 2 / (4 * u x)) ≤ ∑ x, w x * (T x / 4) := by
    refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x hx)
    have h1 : β x ^ 2 / (4 * u x) = β x ^ 2 / u x / 4 := by rw [div_div, mul_comm]
    rw [h1]; linarith [(hc x).2]
  have hTs : ∑ x, w x * (T x / 4) = ((1 - l) * bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ A B
      + l * bilin a₀ a₁ b₀ b₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ A B) / 4 := by
    rw [hbil, hbil]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, T, Bool.cond_true, Bool.cond_false]; ring
  rw [phiSide_eq]
  have ho : (0 : ℝ) < oR ^ 3 := pow_pos oR_pos 3
  calc _ ≤ (((1 - l) * bilin a₀ a₁ b₀ b₁ t₀₀ t₀₁ t₁₀ t₁₁ A B
      + l * bilin a₀ a₁ b₀ b₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ A B) / 4) / oR ^ 3 := by
        apply div_le_div_of_nonneg_right _ ho.le
        exact le_trans main (le_trans hT hTs.le)
    _ = _ := by rw [div_div]

end HubbardFerro.Cert3D
