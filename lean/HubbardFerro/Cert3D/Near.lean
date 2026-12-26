-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Corner

/-! # The integral next to `|p| = |p + K| = 1`

There `𝒰` vanishes, but `𝒰 ≥ q (|e| + |e'|)` and `1 / (|e| + |e'|)` is integrable. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- The interval of length `X` of squared radii that ends at 1, on the given side. -/
def nearS (i : Bool) (X : ℝ) : Set ℝ := bif i then Ico (1 - X) 1 else Ico 1 (1 + X)

/-- A lower bound of `𝒰 / (|e| + |e'|)`. -/
def nearQR (i j : Bool) (k : ℝ) : ℝ :=
  bif i then (bif j then 0.92395 else 0.6054) else bif j then 0.6054 else
    if k ≤ 2 then 0.643 else if k ≤ 4 then 1 - 0.1785 * k else 0.286

/-- An upper bound of `|b|`. -/
def nearVR (i j : Bool) (X Y k : ℝ) : ℝ :=
  bif i then (bif j then 0.348 * k + 0.07605 * (X + Y) else max (0.348 * k + 2 * X) (0.3946 * (X + Y)))
    else bif j then max (0.348 * k + 2 * Y) (0.3946 * (X + Y)) else max (0.348 * k) (0.714 * (X + Y))

theorem nSide_comm (i j : Bool) (A B k : ℝ) : nSide i j A B k = nSide j i B A k := by
  have h : sgn2 i j = sgn2 j i := by cases i <;> cases j <;> first | rfl | simp [sgn2]
  unfold nSide
  rw [h]
  ring

private lemma near_in {X a : ℝ} (h : a ∈ nearS true X) : 1 - X ≤ a ∧ a < 1 := by
  simpa only [nearS, Bool.cond_true, mem_Ico] using h

private lemma near_out {X a : ℝ} (h : a ∈ nearS false X) : 1 ≤ a ∧ a < 1 + X := by
  simpa only [nearS, Bool.cond_false, mem_Ico] using h

private lemma dSet_swap {κ : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ) : (z.2, z.1) ∈ dSet κ := by
  have h0 := (dSet_cos hz).1
  have h1 : 0 < z.1 ∧ (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1 := hz
  have h2 := h1.2
  change 0 < z.2 ∧ (z.1 - z.2 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.2
  refine ⟨h0, ?_⟩
  have h3 : (z.1 - z.2 - κ ^ 2) ^ 2 - 4 * κ ^ 2 * z.2 = (z.2 - z.1 - κ ^ 2) ^ 2 - 4 * κ ^ 2 * z.1 := by ring
  linarith

private lemma near_decide {i : Bool} {X a : ℝ} (h : a ∈ nearS i X) : decide (a < 1) = i := by
  cases i
  · exact decide_eq_false (not_lt.mpr (near_out h).1)
  · exact decide_eq_true (near_in h).2

private lemma near_abs {i : Bool} {X a : ℝ} (h : a ∈ nearS i X) : |a - 1| = eSide i a := by
  cases i
  · have h1 := (near_out h).1
    change |a - 1| = a - 1
    exact abs_of_nonneg (by linarith)
  · have h1 := (near_in h).2
    change |a - 1| = 1 - a
    rw [abs_of_nonpos (by linarith)]
    ring

theorem near_n_le (i j : Bool) {κ X Y : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ) (h1 : z.1 ∈ nearS i X) (h2 : z.2 ∈ nearS j Y)
    (hX : i = false → X ≤ 0.1) (hY : j = false → Y ≤ 0.1) :
    nSide i j z.1 z.2 (κ ^ 2) ≤ (1 - nearQR i j (κ ^ 2)) * (eSide i z.1 + eSide j z.2) := by
  cases i <;> cases j
  · obtain ⟨a1, a2⟩ := near_out h1
    obtain ⟨b1, b2⟩ := near_out h2
    have x1 := hX rfl
    have y1 := hY rfl
    have a3 : z.1 ≤ 1.1 := by linarith
    have b3 : z.2 ≤ 1.1 := by linarith
    change nSide false false z.1 z.2 (κ ^ 2) ≤
      (1 - (if κ ^ 2 ≤ 2 then 0.643 else if κ ^ 2 ≤ 4 then 1 - 0.1785 * κ ^ 2 else 0.286)) *
        ((z.1 - 1) + (z.2 - 1))
    split_ifs with k1 k2
    · have h := corner_out_out (h := 1) hz a1 a3 b1 b3 le_rfl (by linarith)
      linarith
    · have k3 : 2 < κ ^ 2 := not_le.mp k1
      have h := corner_out_out (h := κ ^ 2 / 2) hz a1 a3 b1 b3 (by linarith) (by linarith)
      nlinarith
    · have h := corner_out_out' hz a1 a3 b1 b3
      linarith
  · obtain ⟨a1, a2⟩ := near_out h1
    obtain ⟨b1, b2⟩ := near_in h2
    have x1 := hX rfl
    have h := corner_in_out (z := (z.2, z.1)) (dSet_swap hz) b2.le a1 (by change z.1 ≤ 1.1; linarith)
    change nSide true false z.2 z.1 (κ ^ 2) ≤ 0.3946 * ((1 - z.2) + (z.1 - 1)) at h
    rw [nSide_comm]
    change nSide true false z.2 z.1 (κ ^ 2) ≤ (1 - 0.6054) * ((z.1 - 1) + (1 - z.2))
    linarith
  · obtain ⟨a1, a2⟩ := near_in h1
    obtain ⟨b1, b2⟩ := near_out h2
    have y1 := hY rfl
    have h := corner_in_out hz a2.le b1 (by linarith)
    change nSide true false z.1 z.2 (κ ^ 2) ≤ (1 - 0.6054) * ((1 - z.1) + (z.2 - 1))
    linarith
  · obtain ⟨a1, a2⟩ := near_in h1
    obtain ⟨b1, b2⟩ := near_in h2
    have h := corner_in_in hz a2.le b2.le
    change nSide true true z.1 z.2 (κ ^ 2) ≤ (1 - 0.92395) * ((1 - z.1) + (1 - z.2))
    linarith

theorem near_b_le (i j : Bool) {κ X Y : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ) (h1 : z.1 ∈ nearS i X) (h2 : z.2 ∈ nearS j Y)
    (hX : i = false → X ≤ 0.1) (hY : j = false → Y ≤ 0.1) :
    |bSide i j z.1 z.2 (κ ^ 2)| ≤ nearVR i j X Y (κ ^ 2) := by
  have hN := nSide_nonneg i j hz
  have hk := sq_nonneg κ
  cases i <;> cases j
  · obtain ⟨a1, a2⟩ := near_out h1
    obtain ⟨b1, b2⟩ := near_out h2
    have x1 := hX rfl
    have y1 := hY rfl
    have h := corner_out_out' hz a1 (by linarith) b1 (by linarith)
    change |2 * ((0 : ℝ) + 0) + 0.348 * κ ^ 2 - nSide false false z.1 z.2 (κ ^ 2)| ≤
      max (0.348 * κ ^ 2) (0.714 * (X + Y))
    have m1 := le_max_left (0.348 * κ ^ 2) (0.714 * (X + Y))
    have m2 := le_max_right (0.348 * κ ^ 2) (0.714 * (X + Y))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨a1, a2⟩ := near_out h1
    obtain ⟨b1, b2⟩ := near_in h2
    have h : nSide false true z.1 z.2 (κ ^ 2) ≤ (1 - 0.6054) * ((z.1 - 1) + (1 - z.2)) :=
      near_n_le false true hz h1 h2 hX hY
    change |2 * ((0 : ℝ) + (1 - z.2)) + 0.348 * κ ^ 2 - nSide false true z.1 z.2 (κ ^ 2)| ≤
      max (0.348 * κ ^ 2 + 2 * Y) (0.3946 * (X + Y))
    have m1 := le_max_left (0.348 * κ ^ 2 + 2 * Y) (0.3946 * (X + Y))
    have m2 := le_max_right (0.348 * κ ^ 2 + 2 * Y) (0.3946 * (X + Y))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨a1, a2⟩ := near_in h1
    obtain ⟨b1, b2⟩ := near_out h2
    have h : nSide true false z.1 z.2 (κ ^ 2) ≤ (1 - 0.6054) * ((1 - z.1) + (z.2 - 1)) :=
      near_n_le true false hz h1 h2 hX hY
    change |2 * ((1 - z.1) + (0 : ℝ)) + 0.348 * κ ^ 2 - nSide true false z.1 z.2 (κ ^ 2)| ≤
      max (0.348 * κ ^ 2 + 2 * X) (0.3946 * (X + Y))
    have m1 := le_max_left (0.348 * κ ^ 2 + 2 * X) (0.3946 * (X + Y))
    have m2 := le_max_right (0.348 * κ ^ 2 + 2 * X) (0.3946 * (X + Y))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨a1, a2⟩ := near_in h1
    obtain ⟨b1, b2⟩ := near_in h2
    have h := corner_in_in hz a2.le b2.le
    change |nSide true true z.1 z.2 (κ ^ 2) + 0.348 * κ ^ 2| ≤ 0.348 * κ ^ 2 + 0.07605 * (X + Y)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The bound of `phi`. -/
theorem near_point (i j : Bool) {κ X Y q V : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ) (h1 : z.1 ∈ nearS i X) (h2 : z.2 ∈ nearS j Y)
    (hX : i = false → X ≤ 0.1) (hY : j = false → Y ≤ 0.1) (hq0 : 0 < q) (hq : q ≤ nearQR i j (κ ^ 2))
    (hV : nearVR i j X Y (κ ^ 2) ≤ V) :
    phi z.1 z.2 (κ ^ 2) ≤ V ^ 2 / (4 * q) / (|z.1 - 1| + |z.2 - 1|) := by
  have hN := nSide_nonneg i j hz
  have hn := near_n_le i j hz h1 h2 hX hY
  have hb := abs_le.mp ((near_b_le i j hz h1 h2 hX hY).trans hV)
  have hb2 : bSide i j z.1 z.2 (κ ^ 2) ^ 2 ≤ V ^ 2 := sq_le_sq' hb.1 hb.2
  have hS : 0 ≤ eSide i z.1 + eSide j z.2 := by
    rw [← near_abs h1, ← near_abs h2]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hU : uSide i j z.1 z.2 (κ ^ 2) =
      (eSide i z.1 + eSide j z.2) - nSide i j z.1 z.2 (κ ^ 2) := rfl
  rw [near_abs h1, near_abs h2]
  unfold phi
  rw [near_decide h1, near_decide h2]
  unfold phiSide
  generalize eSide i z.1 + eSide j z.2 = S at *
  have hqS : q * S ≤ nearQR i j (κ ^ 2) * S := mul_le_mul_of_nonneg_right hq hS
  have hUq : q * S ≤ uSide i j z.1 z.2 (κ ^ 2) := by linarith
  rcases hS.eq_or_lt with h0 | h0
  · have hU0 : uSide i j z.1 z.2 (κ ^ 2) = 0 := by
      subst h0
      exact le_antisymm (by linarith) (by linarith)
    rw [hU0, ← h0]
    simp
  · have hpos : 0 < 4 * (q * S) := by positivity
    calc bSide i j z.1 z.2 (κ ^ 2) ^ 2 / (4 * uSide i j z.1 z.2 (κ ^ 2))
        ≤ V ^ 2 / (4 * (q * S)) := div_le_div₀ (sq_nonneg V) hb2 hpos (by linarith)
      _ = V ^ 2 / (4 * q) / S := by rw [div_div, mul_assoc]

/-- The reflection `s ↦ 1 - s` or the translation `s ↦ 1 + s`. -/
private def nearT (i : Bool) (s : ℝ) : ℝ := bif i then 1 - s else 1 + s

private lemma nearT_preserving (i : Bool) : MeasurePreserving (nearT i) volume volume := by
  cases i
  · exact measurePreserving_add_left volume (1 : ℝ)
  · exact Measure.measurePreserving_sub_left volume (1 : ℝ)

private lemma nearT_mem {i : Bool} {X s : ℝ} (h : nearT i s ∈ nearS i X) : s ∈ Icc 0 X := by
  cases i
  · have h1 : 1 ≤ 1 + s ∧ 1 + s < 1 + X := near_out h
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · have h1 : 1 - X ≤ 1 - s ∧ 1 - s < 1 := near_in h
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

private lemma nearT_abs (i : Bool) {s : ℝ} (h : 0 ≤ s) : |nearT i s - 1| = s := by
  cases i
  · change |1 + s - 1| = s
    rw [add_sub_cancel_left, abs_of_nonneg h]
  · change |1 - s - 1| = s
    rw [show 1 - s - 1 = -s by ring, abs_neg, abs_of_nonneg h]

private lemma nearS_meas (i : Bool) (X : ℝ) : MeasurableSet (nearS i X) := by
  cases i
  · exact measurableSet_Ico
  · exact measurableSet_Ico

private lemma dSet_meas (κ : ℝ) : MeasurableSet (dSet κ) := by
  have h1 : MeasurableSet {z : ℝ × ℝ | 0 < z.1} := measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {z : ℝ × ℝ | (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma near_restrict (X Y : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Icc 0 X ×ˢ Icc 0 Y) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioo 0 X ×ˢ Ioo 0 Y) := by
  have h (Z : ℝ) : (volume : Measure ℝ).restrict (Icc 0 Z) = (volume : Measure ℝ).restrict (Ioo 0 Z) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict, h X, h Y]

/-- The integral of `1 / (|e| + |e'|)`. -/
theorem near_integral (i j : Bool) {X Y τ C : ℝ} (hX : 0 < X) (hY : 0 < Y) (hτ : 0 < τ) (hC : 0 ≤ C) :
    ∫⁻ z in nearS i X ×ˢ nearS j Y, ENNReal.ofReal (C / (|z.1 - 1| + |z.2 - 1|)) ≤ ENNReal.ofReal (C * (τ * X + Y / τ)) := by
  set F : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (C / (|z.1 - 1| + |z.2 - 1|)) with hFdef
  have hF : Measurable F := by
    have h1 : Measurable fun z : ℝ × ℝ => |z.1 - 1| :=
      continuous_abs.measurable.comp (measurable_fst.sub_const 1)
    have h2 : Measurable fun z : ℝ × ℝ => |z.2 - 1| :=
      continuous_abs.measurable.comp (measurable_snd.sub_const 1)
    have h : Measurable fun z : ℝ × ℝ => C / (|z.1 - 1| + |z.2 - 1|) :=
      measurable_const.div (h1.add h2)
    exact ENNReal.measurable_ofReal.comp h
  have hP : MeasurePreserving (Prod.map (nearT i) (nearT j)) (volume : Measure (ℝ × ℝ)) volume :=
    (nearT_preserving i).prod (nearT_preserving j)
  have hm : MeasurableSet (nearS i X ×ˢ nearS j Y) := (nearS_meas i X).prod (nearS_meas j Y)
  have hsub : Prod.map (nearT i) (nearT j) ⁻¹' (nearS i X ×ˢ nearS j Y) ⊆ Icc 0 X ×ˢ Icc 0 Y := by
    intro w hw
    have h : nearT i w.1 ∈ nearS i X ∧ nearT j w.2 ∈ nearS j Y := hw
    exact ⟨nearT_mem h.1, nearT_mem h.2⟩
  calc ∫⁻ z in nearS i X ×ˢ nearS j Y, F z
      = ∫⁻ w in Prod.map (nearT i) (nearT j) ⁻¹' (nearS i X ×ˢ nearS j Y),
          F (Prod.map (nearT i) (nearT j) w) := (hP.setLIntegral_comp_preimage hm hF).symm
    _ ≤ ∫⁻ w in Icc 0 X ×ˢ Icc 0 Y, F (Prod.map (nearT i) (nearT j) w) := lintegral_mono_set hsub
    _ = ∫⁻ w in Ioo 0 X ×ˢ Ioo 0 Y, F (Prod.map (nearT i) (nearT j) w) := by rw [near_restrict X Y]
    _ ≤ ∫⁻ w in Ioo 0 X ×ˢ Ioo 0 Y, ENNReal.ofReal C * ENNReal.ofReal (1 / (w.1 + w.2)) := by
        refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun w hw => le_of_eq ?_
        have hw1 : (0 < w.1 ∧ w.1 < X) ∧ 0 < w.2 ∧ w.2 < Y := hw
        change ENNReal.ofReal (C / (|nearT i w.1 - 1| + |nearT j w.2 - 1|)) = _
        rw [nearT_abs i hw1.1.1.le, nearT_abs j hw1.2.1.le, ← ENNReal.ofReal_mul hC, mul_one_div]
    _ = ENNReal.ofReal C * ∫⁻ w in Ioo 0 X ×ˢ Ioo 0 Y, ENNReal.ofReal (1 / (w.1 + w.2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (τ * X + Y / τ) :=
        mul_le_mul' le_rfl (corner_integral X Y τ hX hY hτ)
    _ = ENNReal.ofReal (C * (τ * X + Y / τ)) := (ENNReal.ofReal_mul hC).symm

/-- The integral of `phi`. -/
theorem near_phi (i j : Bool) {κ X Y q V τ : ℝ} (hX0 : 0 < X) (hY0 : 0 < Y)
    (hX : i = false → X ≤ 0.1) (hY : j = false → Y ≤ 0.1) (hq0 : 0 < q) (hq : q ≤ nearQR i j (κ ^ 2))
    (hV : nearVR i j X Y (κ ^ 2) ≤ V) (hτ : 0 < τ) :
    ∫⁻ z in dSet κ ∩ nearS i X ×ˢ nearS j Y, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ENNReal.ofReal (V ^ 2 / (4 * q) * (τ * X + Y / τ)) := by
  have hC : 0 ≤ V ^ 2 / (4 * q) := by positivity
  have hm : MeasurableSet (dSet κ ∩ nearS i X ×ˢ nearS j Y) :=
    (dSet_meas κ).inter ((nearS_meas i X).prod (nearS_meas j Y))
  calc ∫⁻ z in dSet κ ∩ nearS i X ×ˢ nearS j Y, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))
      ≤ ∫⁻ z in dSet κ ∩ nearS i X ×ˢ nearS j Y,
          ENNReal.ofReal (V ^ 2 / (4 * q) / (|z.1 - 1| + |z.2 - 1|)) :=
        setLIntegral_mono' hm fun z hz => by
          have h : z ∈ dSet κ ∧ z.1 ∈ nearS i X ∧ z.2 ∈ nearS j Y := hz
          exact ENNReal.ofReal_le_ofReal (near_point i j h.1 h.2.1 h.2.2 hX hY hq0 hq hV)
    _ ≤ ∫⁻ z in nearS i X ×ˢ nearS j Y, ENNReal.ofReal (V ^ 2 / (4 * q) / (|z.1 - 1| + |z.2 - 1|)) :=
        lintegral_mono_set inter_subset_right
    _ ≤ ENNReal.ofReal (V ^ 2 / (4 * q) * (τ * X + Y / τ)) := near_integral i j hX0 hY0 hτ hC

end HubbardFerro.Cert3D
