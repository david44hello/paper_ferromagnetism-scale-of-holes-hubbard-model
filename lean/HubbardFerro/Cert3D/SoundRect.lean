-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SoundCorner
public import HubbardFerro.Cert3D.Near

/-! # What the computed bounds of a rectangle mean -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set Cert
open scoped ENNReal

/-- The unit of the certificate. -/
def unitW : ℝ := 32000 * oR ^ 5

theorem unitW_pos : 0 < unitW := mul_pos (by norm_num) (pow_pos oR_pos 5)

/-- The squared radius of the node `n / 2¹⁶`. -/
def rr (n : ℕ) : ℝ := ((n * n : ℕ) : ℝ) / oR

theorem rr_le {m n : ℕ} (h : m ≤ n) : rr m ≤ rr n := by
  unfold rr
  have : ((m * m : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul h h
  exact div_le_div_of_nonneg_right this oR_pos.le

theorem rr_one : rr 65536 = 1 := by unfold rr oR; norm_num

/-- The rectangle of squared radii between the nodes `m₀, m₁` and `n₀, n₁`. -/
def cellS (m₀ m₁ n₀ n₁ : ℕ) : Set (ℝ × ℝ) := Ico (rr m₀) (rr m₁) ×ˢ Ico (rr n₀) (rr n₁)

/-- A node with its value, on the side on which it lies. -/
def NodeP (n y : ℕ) : Prop := nodeOK (inside n) (n * n) y = true

theorem inside_iff {n : ℕ} : inside n = true ↔ n ≤ 65536 := by unfold inside; rw [Nat.ble_eq]

theorem inside_false_iff {n : ℕ} : inside n = false ↔ 65536 < n := by
  rw [Bool.eq_false_iff, Ne, inside_iff]; omega

theorem oneSide_spec {m n : ℕ} (h : oneSide m n = true) : m < n ∧ (n ≤ 65536 ∨ 65536 ≤ m) := by
  unfold oneSide at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] using h

/-- At the radius 1 both formulas give the value 0. -/
theorem node_one {y : ℕ} (h : nodeOK true (65536 * 65536) y = true) : nodeOK false (65536 * 65536) y = true := by
  have h1 := (node_spec h).2.1
  have h2 : yS true ((65536 * 65536 : ℕ) : ℝ) = 0 := by
    have : ((65536 * 65536 : ℕ) : ℝ) / oR = 1 := by unfold oR; norm_num
    unfold yS ySide yIn; rw [this]; simp
  rw [h2] at h1
  have h3 : y = 0 := by have : (y : ℝ) = 0 := le_antisymm h1 (Nat.cast_nonneg y); exact_mod_cast this
  subst h3; decide

/-- The two ends of an interval are correct nodes on the side of the interval. -/
theorem nodes_side {m n y v : ℕ} (h : oneSide m n = true) (h0 : NodeP m y) (h1 : NodeP n v) :
    nodeOK (inside n) (m * m) y = true ∧ nodeOK (inside n) (n * n) v = true := by
  refine ⟨?_, h1⟩
  obtain ⟨hlt, h2 | h2⟩ := oneSide_spec h
  · have e1 : inside n = true := inside_iff.mpr h2
    have e2 : inside m = true := inside_iff.mpr (by omega)
    unfold NodeP at h0; rw [e2] at h0; rw [e1]; exact h0
  · have e1 : inside n = false := inside_false_iff.mpr (by omega)
    rw [e1]
    rcases Nat.eq_or_lt_of_le h2 with h3 | h3
    · subst h3
      have e2 : inside 65536 = true := inside_iff.mpr le_rfl
      unfold NodeP at h0; rw [e2] at h0; exact node_one h0
    · have e2 : inside m = false := inside_false_iff.mpr h3
      unfold NodeP at h0; rw [e2] at h0; exact h0

/-- In an interval on one side the case distinction of `phi` is constant. -/
theorem side_of_mem {m n : ℕ} (h : oneSide m n = true) {A : ℝ} (hA : A ∈ Ico (rr m) (rr n)) :
    decide (A < 1) = inside n := by
  obtain ⟨hlt, h2 | h2⟩ := oneSide_spec h
  · rw [inside_iff.mpr h2, decide_eq_true_iff, ← rr_one]; exact lt_of_lt_of_le hA.2 (rr_le h2)
  · rw [inside_false_iff.mpr (by omega), decide_eq_false_iff_not, not_lt, ← rr_one]; exact le_trans (rr_le h2) hA.1

/-- `|K| = κ` lies between `κ₁ / 2¹⁶` and `κ₂ / 2¹⁶`, and `|K|²` divides the interval of the squares in the ratio `l`. -/
structure Mix (κ : ℝ) (κ₁ κ₂ : ℕ) (l : ℝ) : Prop where
  pos : 0 < κ
  l0 : 0 ≤ l
  l1 : l ≤ 1
  sq : κ ^ 2 = ((1 - l) * ((κ₁ * κ₁ : ℕ) : ℝ) + l * ((κ₂ * κ₂ : ℕ) : ℝ)) / oR
  low : (κ₁ : ℝ) ≤ 65536 * κ
  upp : 65536 * κ ≤ κ₂

/-- The bound of a rectangle in a column, for one end of the interval of `|K|`. -/
def rectOf (m₀ m₁ y₀ y₁ κ₁ κ₂ : ℕ) (e : Bool) (n₀ n₁ v₀ v₁ : ℕ) : ℕ :=
  withData m₀ m₁ y₀ y₁ fun a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex =>
    rect m₀ m₁ y₀ y₁ a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex n₀ n₁ v₀ v₁ (bif e then κ₁ * κ₁ else κ₂ * κ₂) (κ₂ * κ₂)
      (gap (κ₁ * κ₁) (κ₂ * κ₂))

/-- The maximum of `phi` on a rectangle in a column. -/
def maxOf (m₀ m₁ y₀ y₁ κ₁ κ₂ : ℕ) (n₀ n₁ v₀ v₁ : ℕ) : ℕ :=
  withData m₀ m₁ y₀ y₁ fun a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex =>
    rectMax m₀ m₁ y₀ y₁ a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex n₀ n₁ v₀ v₁ (κ₁ * κ₁) (κ₂ * κ₂) (gap (κ₁ * κ₁) (κ₂ * κ₂))

/-- The error on a rectangle. -/
def errOf (m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ h : ℕ) : ℕ :=
  withData m₀ m₁ y₀ y₁ fun _ _ e₀ e₁ _ _ ey ez ex => withData n₀ n₁ v₀ v₁ fun _ _ f₀ f₁ _ _ fy fz fx =>
    errN (mx y₀ y₁) (mx (e₀ * y₀) (e₁ * y₁)) ey ez ex (mx v₀ v₁) (mx (f₀ * v₀) (f₁ * v₁)) fy fz fx h

theorem rectOf_eq {m₀ m₁ y₀ y₁ κ₁ κ₂ : ℕ} {e : Bool} {n₀ n₁ v₀ v₁ : ℕ} (hn : oneSide n₀ n₁ = true) (hv : 0 < v₀ + v₁)
    (ht : (touches m₀ m₁ && touches n₀ n₁) = false) :
    rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ e n₀ n₁ v₀ v₁
      = 2 * ((m₁ * m₁ - m₀ * m₀) * (n₁ * n₁ - n₀ * n₀)) * cornersOf Nat.add (inside m₁) (inside n₁) (m₀ * m₀) (m₁ * m₁)
          y₀ y₁ (n₀ * n₀) (n₁ * n₁) v₀ v₁ (bif e then κ₁ * κ₁ else κ₂ * κ₂)
          (errOf m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ (gap (κ₁ * κ₁) (κ₂ * κ₂))) := by
  have hv' : Nat.blt 0 (Nat.add v₀ v₁) = true := by rw [Nat.blt_eq]; exact hv
  unfold rectOf errOf cornersOf rect withData
  generalize (4294967296 : ℕ) = o
  rw [hn, hv', ht, Bool.true_and]
  dsimp only
  rw [Bool.cond_true, Bool.cond_false]
  simp only [Nat.mul_eq, Nat.sub_eq]

theorem maxOf_eq {m₀ m₁ y₀ y₁ κ₁ κ₂ : ℕ} {n₀ n₁ v₀ v₁ : ℕ} (hn : oneSide n₀ n₁ = true) (hv : 0 < v₀ + v₁)
    (ht : (touches m₀ m₁ && touches n₀ n₁) = false) :
    maxOf m₀ m₁ y₀ y₁ κ₁ κ₂ n₀ n₁ v₀ v₁
      = mx (cornersOf mx (inside m₁) (inside n₁) (m₀ * m₀) (m₁ * m₁) y₀ y₁ (n₀ * n₀) (n₁ * n₁) v₀ v₁ (κ₁ * κ₁)
          (errOf m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ (gap (κ₁ * κ₁) (κ₂ * κ₂))))
        (cornersOf mx (inside m₁) (inside n₁) (m₀ * m₀) (m₁ * m₁) y₀ y₁ (n₀ * n₀) (n₁ * n₁) v₀ v₁ (κ₂ * κ₂)
          (errOf m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ (gap (κ₁ * κ₁) (κ₂ * κ₂)))) := by
  have hv' : Nat.blt 0 (Nat.add v₀ v₁) = true := by rw [Nat.blt_eq]; exact hv
  unfold maxOf errOf cornersOf rectMax withData
  generalize (4294967296 : ℕ) = o
  rw [hn, hv', ht, Bool.not_false, Bool.true_and, Bool.true_and]
  dsimp only
  rw [Bool.cond_true]
  simp only [Nat.mul_eq]

theorem rectOf_big {m₀ m₁ y₀ y₁ κ₁ κ₂ : ℕ} {e : Bool} {n₀ n₁ v₀ v₁ : ℕ}
    (h : rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ e n₀ n₁ v₀ v₁ < big) : oneSide n₀ n₁ = true ∧ 0 < v₀ + v₁ := by
  simp only [rectOf, withData, rect] at h
  rcases hc : (oneSide n₀ n₁ && Nat.blt 0 (Nat.add v₀ v₁)) with _ | _
  · rw [hc, Bool.cond_false] at h; exact absurd h (lt_irrefl _)
  · rw [Bool.and_eq_true, Nat.blt_eq] at hc; exact hc

theorem maxOf_big {m₀ m₁ y₀ y₁ κ₁ κ₂ : ℕ} {n₀ n₁ v₀ v₁ : ℕ} (h : maxOf m₀ m₁ y₀ y₁ κ₁ κ₂ n₀ n₁ v₀ v₁ < big) :
    oneSide n₀ n₁ = true ∧ 0 < v₀ + v₁ ∧ (touches m₀ m₁ && touches n₀ n₁) = false := by
  simp only [maxOf, withData, rectMax] at h
  rcases hc : (oneSide n₀ n₁ && (Nat.blt 0 (Nat.add v₀ v₁) && !(touches m₀ m₁ && touches n₀ n₁))) with _ | _
  · rw [hc, Bool.cond_false] at h; exact absurd h (lt_irrefl _)
  · rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hc; exact hc

theorem gap_spec (k₁ k₂ k : ℕ) (h1 : k₁ ≤ k) (h2 : k ≤ k₂) : |2 * oR - (k : ℝ)| ≤ (gap k₁ k₂ : ℝ) := by
  have e : gap k₁ k₂ = max (8589934592 - k₁) (k₂ - 8589934592) := by unfold gap; rw [mx_eq]; rfl
  have ho : 2 * oR = ((8589934592 : ℕ) : ℝ) := by unfold oR; norm_num
  rw [e, ho, abs_le]
  have a1 : (8589934592 : ℕ) ≤ max (8589934592 - k₁) (k₂ - 8589934592) + k := by
    have := le_max_left (8589934592 - k₁) (k₂ - 8589934592); omega
  have a2 : k ≤ max (8589934592 - k₁) (k₂ - 8589934592) + 8589934592 := by
    have := le_max_right (8589934592 - k₁) (k₂ - 8589934592); omega
  have b1 : ((8589934592 : ℕ) : ℝ) ≤ ((max (8589934592 - k₁) (k₂ - 8589934592) : ℕ) : ℝ) + k := by exact_mod_cast a1
  have b2 : (k : ℝ) ≤ ((max (8589934592 - k₁) (k₂ - 8589934592) : ℕ) : ℝ) + ((8589934592 : ℕ) : ℝ) := by exact_mod_cast a2
  constructor <;> linarith

/-- The error in the form of the real estimate. -/
theorem errOf_cast (m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ h : ℕ) :
    let ey := errY (inside m₁) (m₀ * m₀) (m₁ * m₁) y₀ y₁
    let fy := errY (inside n₁) (n₀ * n₀) (n₁ * n₁) v₀ v₁
    let Y : ℝ := max (y₀ : ℝ) y₁
    let V : ℝ := max (v₀ : ℝ) v₁
    let Z : ℝ := max (|((m₀ * m₀ : ℕ) : ℝ) - oR| * y₀) (|((m₁ * m₁ : ℕ) : ℝ) - oR| * y₁)
    let W : ℝ := max (|((n₀ * n₀ : ℕ) : ℝ) - oR| * v₀) (|((n₁ * n₁ : ℕ) : ℝ) - oR| * v₁)
    let ez := errZ (m₀ * m₀) (m₁ * m₁) y₀ y₁ (Cert.dist (m₀ * m₀) 4294967296) (Cert.dist (m₁ * m₁) 4294967296) ey
    let fz := errZ (n₀ * n₀) (n₁ * n₁) v₀ v₁ (Cert.dist (n₀ * n₀) 4294967296) (Cert.dist (n₁ * n₁) 4294967296) fy
    let ex := errX (inside m₁) (m₀ * m₀) (m₁ * m₁) y₀ y₁
    let fx := errX (inside n₁) (n₀ * n₀) (n₁ * n₁) v₀ v₁
    (ex : ℝ) + fx + (Z * fy + (V + fy) * ez) + (Y * fz + (W + fz) * ey) + h * (Y * fy + (V + fy) * ey)
      = (errOf m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ h : ℝ) := by
  intro ey fy Y V Z W ez fz ex fx
  have e : errOf m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ h
      = ex + fx + (mx (Cert.dist (m₀ * m₀) 4294967296 * y₀) (Cert.dist (m₁ * m₁) 4294967296 * y₁) * fy
          + (mx v₀ v₁ + fy) * ez)
        + (mx y₀ y₁ * fz + (mx (Cert.dist (n₀ * n₀) 4294967296 * v₀) (Cert.dist (n₁ * n₁) 4294967296 * v₁) + fz) * ey)
        + h * (mx y₀ y₁ * fy + (mx v₀ v₁ + fy) * ey) := rfl
  rw [e]
  simp only [mx_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_max, dist_oR, Y, V, Z, W]

/-- The pointwise bound on a rectangle that does not end at `|p| = |p + K| = 1`. -/
theorem phi_rect {m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ κ₁ κ₂ : ℕ} (hm : oneSide m₀ m₁ = true) (hy : 0 < y₀ + y₁)
    (hN₀ : NodeP m₀ y₀) (hN₁ : NodeP m₁ y₁) (hn : oneSide n₀ n₁ = true) (hv : 0 < v₀ + v₁) (hM₀ : NodeP n₀ v₀)
    (hM₁ : NodeP n₁ v₁) (hκκ : κ₁ ≤ κ₂) {κ l : ℝ} (hκ : Mix κ κ₁ κ₂ l) {t₀₀ t₀₁ t₁₀ t₁₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ : ℝ} {E : ℕ}
    (hE : E = errOf m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ (gap (κ₁ * κ₁) (κ₂ * κ₂)))
    (c : CornerOK (inside m₁) (inside n₁) (m₀ * m₀ : ℕ) y₀ (n₀ * n₀ : ℕ) v₀ (κ₁ * κ₁ : ℕ) E t₀₀ ∧
      CornerOK (inside m₁) (inside n₁) (m₀ * m₀ : ℕ) y₀ (n₁ * n₁ : ℕ) v₁ (κ₁ * κ₁ : ℕ) E t₀₁ ∧
      CornerOK (inside m₁) (inside n₁) (m₁ * m₁ : ℕ) y₁ (n₀ * n₀ : ℕ) v₀ (κ₁ * κ₁ : ℕ) E t₁₀ ∧
      CornerOK (inside m₁) (inside n₁) (m₁ * m₁ : ℕ) y₁ (n₁ * n₁ : ℕ) v₁ (κ₁ * κ₁ : ℕ) E t₁₁)
    (c' : CornerOK (inside m₁) (inside n₁) (m₀ * m₀ : ℕ) y₀ (n₀ * n₀ : ℕ) v₀ (κ₂ * κ₂ : ℕ) E t'₀₀ ∧
      CornerOK (inside m₁) (inside n₁) (m₀ * m₀ : ℕ) y₀ (n₁ * n₁ : ℕ) v₁ (κ₂ * κ₂ : ℕ) E t'₀₁ ∧
      CornerOK (inside m₁) (inside n₁) (m₁ * m₁ : ℕ) y₁ (n₀ * n₀ : ℕ) v₀ (κ₂ * κ₂ : ℕ) E t'₁₀ ∧
      CornerOK (inside m₁) (inside n₁) (m₁ * m₁ : ℕ) y₁ (n₁ * n₁ : ℕ) v₁ (κ₂ * κ₂ : ℕ) E t'₁₁)
    {z : ℝ × ℝ} (hz : z ∈ cellS m₀ m₁ n₀ n₁) :
    phi z.1 z.2 (κ ^ 2) ≤ bilin (rr m₀) (rr m₁) (rr n₀) (rr n₁) (((1 - l) * t₀₀ + l * t'₀₀) / (4 * oR ^ 3))
      (((1 - l) * t₀₁ + l * t'₀₁) / (4 * oR ^ 3)) (((1 - l) * t₁₀ + l * t'₁₀) / (4 * oR ^ 3))
      (((1 - l) * t₁₁ + l * t'₁₁) / (4 * oR ^ 3)) z.1 z.2 := by
  obtain ⟨p₀, p₁⟩ := nodes_side hm hN₀ hN₁
  obtain ⟨q₀, q₁⟩ := nodes_side hn hM₀ hM₁
  have hmlt := (oneSide_spec hm).1
  have hnlt := (oneSide_spec hn).1
  have J₁ := jet_of_nodes p₀ p₁ (Nat.mul_self_lt_mul_self hmlt) hy
  have J₂ := jet_of_nodes q₀ q₁ (Nat.mul_self_lt_mul_self hnlt) hv
  have ho := oR_pos
  have hA : z.1 * oR ∈ Icc ((m₀ * m₀ : ℕ) : ℝ) ((m₁ * m₁ : ℕ) : ℝ) := by
    have h1 := hz.1.1; have h2 := hz.1.2
    unfold rr at h1 h2
    rw [div_le_iff₀ ho] at h1; rw [lt_div_iff₀ ho] at h2; exact ⟨h1, h2.le⟩
  have hB : z.2 * oR ∈ Icc ((n₀ * n₀ : ℕ) : ℝ) ((n₁ * n₁ : ℕ) : ℝ) := by
    have h1 := hz.2.1; have h2 := hz.2.2
    unfold rr at h1 h2
    rw [div_le_iff₀ ho] at h1; rw [lt_div_iff₀ ho] at h2; exact ⟨h1, h2.le⟩
  have key := phi_cell J₁ J₂ (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _) (le_max_left _ _)
    (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
    (gap_spec (κ₁ * κ₁) (κ₂ * κ₂) (κ₁ * κ₁) le_rfl (Nat.mul_le_mul hκκ hκκ))
    (gap_spec (κ₁ * κ₁) (κ₂ * κ₂) (κ₂ * κ₂) (Nat.mul_le_mul hκκ hκκ) le_rfl)
    (E := (E : ℝ)) (by rw [hE]; exact (errOf_cast m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ (gap (κ₁ * κ₁) (κ₂ * κ₂))).le)
    c.1 c.2.1 c.2.2.1 c.2.2.2 c'.1 c'.2.1 c'.2.2.1 c'.2.2.2 hA hB hκ.l0 hκ.l1
  rw [mul_div_cancel_right₀ _ ho.ne', mul_div_cancel_right₀ _ ho.ne', ← hκ.sq] at key
  have hphi : phi z.1 z.2 (κ ^ 2) = phiSide (inside m₁) (inside n₁) z.1 z.2 (κ ^ 2) := by
    unfold phi; rw [side_of_mem hm hz.1, side_of_mem hn hz.2]
  rw [hphi]
  refine le_trans key (le_of_eq ?_)
  have h1 : ((m₁ * m₁ : ℕ) : ℝ) - ((m₀ * m₀ : ℕ) : ℝ) ≠ 0 := by have := J₁.lt; linarith
  have h2 : ((n₁ * n₁ : ℕ) : ℝ) - ((n₀ * n₀ : ℕ) : ℝ) ≠ 0 := by have := J₂.lt; linarith
  unfold bilin rr
  set a := ((m₀ * m₀ : ℕ) : ℝ)
  set a' := ((m₁ * m₁ : ℕ) : ℝ)
  set b := ((n₀ * n₀ : ℕ) : ℝ)
  set b' := ((n₁ * n₁ : ℕ) : ℝ)
  have h1' : a' / oR - a / oR ≠ 0 := by rw [div_sub_div_same]; exact div_ne_zero h1 ho.ne'
  have h2' : b' / oR - b / oR ≠ 0 := by rw [div_sub_div_same]; exact div_ne_zero h2 ho.ne'
  field_simp
  ring

theorem measurableSet_cellS (m₀ m₁ n₀ n₁ : ℕ) : MeasurableSet (cellS m₀ m₁ n₀ n₁) := measurableSet_Ico.prod measurableSet_Ico

/-- The bound of the integral over a rectangle, away from `|p| = |p + K| = 1`. -/
theorem rect_spec_far {m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ κ₁ κ₂ : ℕ} (hm : oneSide m₀ m₁ = true) (hy : 0 < y₀ + y₁)
    (hN₀ : NodeP m₀ y₀) (hN₁ : NodeP m₁ y₁) (hM₀ : NodeP n₀ v₀) (hM₁ : NodeP n₁ v₁) (hκκ : κ₁ ≤ κ₂)
    (ht : (touches m₀ m₁ && touches n₀ n₁) = false) {κ l : ℝ} (hκ : Mix κ κ₁ κ₂ l)
    (h₁ : rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ true n₀ n₁ v₀ v₁ < big) (h₂ : rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ false n₀ n₁ v₀ v₁ < big) :
    ∫⁻ z in cellS m₀ m₁ n₀ n₁, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (((1 - l) * rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ true n₀ n₁ v₀ v₁
          + l * rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ false n₀ n₁ v₀ v₁) / unitW) := by
  obtain ⟨hn, hv⟩ := rectOf_big h₁
  obtain ⟨p₀, p₁⟩ := nodes_side hm hN₀ hN₁
  obtain ⟨q₀, q₁⟩ := nodes_side hn hM₀ hM₁
  have hmlt := Nat.mul_self_lt_mul_self (oneSide_spec hm).1
  have hnlt := Nat.mul_self_lt_mul_self (oneSide_spec hn).1
  rw [rectOf_eq hn hv ht] at h₁ h₂ ⊢
  rw [rectOf_eq hn hv ht]
  simp only [Bool.cond_true, Bool.cond_false] at h₁ h₂ ⊢
  set E := errOf m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ (gap (κ₁ * κ₁) (κ₂ * κ₂)) with hE
  set C₁ := cornersOf Nat.add (inside m₁) (inside n₁) (m₀ * m₀) (m₁ * m₁) y₀ y₁ (n₀ * n₀) (n₁ * n₁) v₀ v₁ (κ₁ * κ₁) E with hC₁
  set C₂ := cornersOf Nat.add (inside m₁) (inside n₁) (m₀ * m₀) (m₁ * m₁) y₀ y₁ (n₀ * n₀) (n₁ * n₁) v₀ v₁ (κ₂ * κ₂) E with hC₂
  have hS : 1 ≤ 2 * ((m₁ * m₁ - m₀ * m₀) * (n₁ * n₁ - n₀ * n₀)) := by
    have h1 : 0 < m₁ * m₁ - m₀ * m₀ := by omega
    have h2 : 0 < n₁ * n₁ - n₀ * n₀ := by omega
    have := Nat.mul_pos h1 h2; omega
  have b₁ : C₁ < big := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hS) h₁
  have b₂ : C₂ < big := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hS) h₂
  obtain ⟨t₀₀, t₀₁, t₁₀, t₁₁, c₁, c₂, c₃, c₄, hs⟩ := corners_add_spec (node_spec p₀).1 (node_spec p₁).1 (node_spec q₀).1
    (node_spec q₁).1 b₁
  obtain ⟨t'₀₀, t'₀₁, t'₁₀, t'₁₁, c'₁, c'₂, c'₃, c'₄, hs'⟩ := corners_add_spec (node_spec p₀).1 (node_spec p₁).1
    (node_spec q₀).1 (node_spec q₁).1 b₂
  have ho := oR_pos
  have l0 := hκ.l0
  have l1 : 0 ≤ 1 - l := by linarith [hκ.l1]
  have nn : ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' → 0 ≤ ((1 - l) * t + l * t') / (4 * oR ^ 3) := by
    intro t t' h h'; positivity
  have lt1 : rr m₀ < rr m₁ := by unfold rr; have : ((m₀ * m₀ : ℕ) : ℝ) < ((m₁ * m₁ : ℕ) : ℝ) := by exact_mod_cast hmlt
                                 gcongr
  have lt2 : rr n₀ < rr n₁ := by unfold rr; have : ((n₀ * n₀ : ℕ) : ℝ) < ((n₁ * n₁ : ℕ) : ℝ) := by exact_mod_cast hnlt
                                 gcongr
  refine le_trans (lintegral_bilin_le lt1 lt2 (nn _ _ c₁.nonneg c'₁.nonneg) (nn _ _ c₂.nonneg c'₂.nonneg)
    (nn _ _ c₃.nonneg c'₃.nonneg) (nn _ _ c₄.nonneg c'₄.nonneg) (fun z => phi z.1 z.2 (κ ^ 2)) fun z hz =>
      phi_rect hm hy hN₀ hN₁ hn hv hM₀ hM₁ hκκ hκ hE ⟨c₁, c₂, c₃, c₄⟩ ⟨c'₁, c'₂, c'₃, c'₄⟩ hz) (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have e1 : ((2 * ((m₁ * m₁ - m₀ * m₀) * (n₁ * n₁ - n₀ * n₀)) : ℕ) : ℝ)
      = 2 * ((((m₁ * m₁ : ℕ) : ℝ) - ((m₀ * m₀ : ℕ) : ℝ)) * (((n₁ * n₁ : ℕ) : ℝ) - ((n₀ * n₀ : ℕ) : ℝ))) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hmlt.le, Nat.cast_sub hnlt.le]; norm_num
  have e2 : (C₁ : ℝ) = 1000 * (t₀₀ + t₀₁ + t₁₀ + t₁₁) := by rw [hs]; ring
  have e3 : (C₂ : ℝ) = 1000 * (t'₀₀ + t'₀₁ + t'₁₀ + t'₁₁) := by rw [hs']; ring
  rw [Nat.cast_mul (2 * _) C₁, Nat.cast_mul (2 * _) C₂, e1, e2, e3]
  unfold rr unitW
  field_simp
  ring

/-- The pointwise bound by the maximum. -/
theorem max_spec {m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ κ₁ κ₂ : ℕ} (hm : oneSide m₀ m₁ = true) (hy : 0 < y₀ + y₁)
    (hN₀ : NodeP m₀ y₀) (hN₁ : NodeP m₁ y₁) (hM₀ : NodeP n₀ v₀) (hM₁ : NodeP n₁ v₁) (hκκ : κ₁ ≤ κ₂)
    {κ l : ℝ} (hκ : Mix κ κ₁ κ₂ l) (h : maxOf m₀ m₁ y₀ y₁ κ₁ κ₂ n₀ n₁ v₀ v₁ < big)
    {z : ℝ × ℝ} (hz : z ∈ cellS m₀ m₁ n₀ n₁) :
    phi z.1 z.2 (κ ^ 2) ≤ maxOf m₀ m₁ y₀ y₁ κ₁ κ₂ n₀ n₁ v₀ v₁ / (4000 * oR ^ 3) := by
  obtain ⟨hn, hv, ht⟩ := maxOf_big h
  obtain ⟨p₀, p₁⟩ := nodes_side hm hN₀ hN₁
  obtain ⟨q₀, q₁⟩ := nodes_side hn hM₀ hM₁
  rw [maxOf_eq hn hv ht, mx_eq] at h ⊢
  set E := errOf m₀ m₁ y₀ y₁ n₀ n₁ v₀ v₁ (gap (κ₁ * κ₁) (κ₂ * κ₂)) with hE
  set C₁ := cornersOf mx (inside m₁) (inside n₁) (m₀ * m₀) (m₁ * m₁) y₀ y₁ (n₀ * n₀) (n₁ * n₁) v₀ v₁ (κ₁ * κ₁) E with hC₁
  set C₂ := cornersOf mx (inside m₁) (inside n₁) (m₀ * m₀) (m₁ * m₁) y₀ y₁ (n₀ * n₀) (n₁ * n₁) v₀ v₁ (κ₂ * κ₂) E with hC₂
  have b₁ : (C₁ : ℝ) / 1000 ≤ ((max C₁ C₂ : ℕ) : ℝ) / 1000 := by
    have : (C₁ : ℝ) ≤ ((max C₁ C₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left C₁ C₂
    gcongr
  have b₂ : (C₂ : ℝ) / 1000 ≤ ((max C₁ C₂ : ℕ) : ℝ) / 1000 := by
    have : (C₂ : ℝ) ≤ ((max C₁ C₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right C₁ C₂
    gcongr
  have c := corners_mx_spec (node_spec p₀).1 (node_spec p₁).1 (node_spec q₀).1 (node_spec q₁).1
    (lt_of_le_of_lt (le_max_left _ _) h) b₁
  have c' := corners_mx_spec (node_spec p₀).1 (node_spec p₁).1 (node_spec q₀).1 (node_spec q₁).1
    (lt_of_le_of_lt (le_max_right _ _) h) b₂
  refine le_trans (phi_rect hm hy hN₀ hN₁ hn hv hM₀ hM₁ hκκ hκ hE c c' hz) (le_of_eq ?_)
  set T := ((max C₁ C₂ : ℕ) : ℝ)
  have hmlt := Nat.mul_self_lt_mul_self (oneSide_spec hm).1
  have hnlt := Nat.mul_self_lt_mul_self (oneSide_spec hn).1
  have ho := oR_pos
  have h1 : rr m₁ - rr m₀ ≠ 0 := by
    unfold rr; rw [div_sub_div_same]; refine div_ne_zero ?_ ho.ne'
    have : ((m₀ * m₀ : ℕ) : ℝ) < ((m₁ * m₁ : ℕ) : ℝ) := by exact_mod_cast hmlt
    linarith
  have h2 : rr n₁ - rr n₀ ≠ 0 := by
    unfold rr; rw [div_sub_div_same]; refine div_ne_zero ?_ ho.ne'
    have : ((n₀ * n₀ : ℕ) : ℝ) < ((n₁ * n₁ : ℕ) : ℝ) := by exact_mod_cast hnlt
    linarith
  have h3 : ((1 - l) * (T / 1000) + l * (T / 1000)) / (4 * oR ^ 3) = T / (4000 * oR ^ 3) := by field_simp; ring
  rw [h3]
  unfold bilin; field_simp; ring

end HubbardFerro.Cert3D
