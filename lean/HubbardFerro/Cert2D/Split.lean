-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Large

/-! # The integrand as a difference, and the columns of the plane

For `A = |p|²`, `B = |p + K|²` and `k = |K|²` we have `4 β₀ = pp - phi` with `phi = T² / (8 D) ≥ 0`. By the symmetry
`A ↔ B` the plane is counted in columns `a ≤ A < b`: the points with `B` beyond the column count twice, those with `B` below the
column not at all. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set
open scoped ENNReal

/-- `A h(A)²`. -/
def wF (A : ℝ) : ℝ := A * hh A ^ 2

/-- `A h(A)² + B h(B)² - h(A) h(B) (A + B - k)`. -/
def nn (A B k : ℝ) : ℝ := wF A + wF B - hh A * hh B * (A + B - k)

/-- `4 D₀`. -/
def dd (θ A B k : ℝ) : ℝ := 2 * (|A - 1| + |B - 1|) - θ * (nn A B k + wF A + wF B)

/-- The numerator of `phi`. -/
def tt (θ A B k : ℝ) : ℝ := if A < 1 ∧ B < 1 then θ * k else 4 * fF A B + θ * k - θ * nn A B k

/-- The pair term. -/
def phi (θ A B k : ℝ) : ℝ := tt θ A B k ^ 2 / (8 * dd θ A B k)

/-- The elementary part of `4 β₀`. -/
def pp (θ A B k : ℝ) : ℝ := if A < 1 ∧ B < 1 then -(θ * k / 2) else fF A B

theorem four_dF (θ A B k : ℝ) : 4 * dF θ A B k = dd θ A B k := by
  unfold dF dd nn gF iF wF; ring

theorem hh_lt_one {A : ℝ} (h : A < 1) : hh A = 0 := by
  unfold hh; rw [ite_eq_right (not_le.mpr h)]

theorem wF_of_lt {A : ℝ} (h : A < 1) : wF A = 0 := by
  unfold wF; rw [hh_lt_one h]; ring

theorem q4_eq (θ A B k : ℝ) : q4 θ A B k = pp θ A B k - phi θ A B k := by
  have h4 : 4 * nF θ A B k = 4 * fF A B + θ * k - θ * nn A B k := by
    unfold nF nn gF iF wF; ring
  have hd := four_dF θ A B k
  unfold q4
  have e : nF θ A B k ^ 2 / (2 * dF θ A B k) = (4 * nF θ A B k) ^ 2 / (8 * dd θ A B k) := by
    rw [← hd, show (4 * nF θ A B k) ^ 2 = 16 * nF θ A B k ^ 2 by ring,
      show 8 * (4 * dF θ A B k) = 16 * (2 * dF θ A B k) by ring, mul_div_mul_left _ _ (by norm_num)]
  rw [e, h4]
  unfold pp phi tt
  by_cases h : A < 1 ∧ B < 1
  · rw [ite_eq_left h, ite_eq_left h]
    have hn : nn A B k = 0 := by
      unfold nn; rw [wF_of_lt h.1, wF_of_lt h.2, hh_lt_one h.1]; ring
    have hf : fF A B = 2 - A - B := by
      unfold fF; rw [max_eq_right (by linarith [h.1]), max_eq_right (by linarith [h.2])]; ring
    have hdd : dd θ A B k = 2 * (2 - A - B) := by
      unfold dd; rw [hn, wF_of_lt h.1, wF_of_lt h.2, abs_of_neg (by linarith [h.1]), abs_of_neg (by linarith [h.2])]; ring
    rw [hdd, hn, hf]
    have : 2 - A - B ≠ 0 := by linarith [h.1, h.2]
    field_simp
    ring
  · rw [ite_eq_right h, ite_eq_right h]

theorem phi_nonneg (K p : Mom 2) : 0 ≤ phi theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have h := dF_nonneg K p
  have h1 := four_dF theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)
  unfold phi
  exact div_nonneg (sq_nonneg _) (by linarith)

theorem measurable_phi (θ k : ℝ) : Measurable fun z : ℝ × ℝ => phi θ z.1 z.2 k := by
  have h : (fun z : ℝ × ℝ => phi θ z.1 z.2 k) = fun z => pp θ z.1 z.2 k - q4 θ z.1 z.2 k := by
    funext z; rw [q4_eq]; ring
  rw [h]
  refine Measurable.sub ?_ (measurable_q4 θ k)
  unfold pp fF
  exact Measurable.ite ((measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt measurable_snd measurable_const)) measurable_const (by fun_prop)

theorem phi_swap (θ A B k : ℝ) : phi θ A B k = phi θ B A k := by
  have h := q4_swap θ A B k
  rw [q4_eq, q4_eq] at h
  have h2 : pp θ A B k = pp θ B A k := by
    unfold pp fF
    by_cases h1 : A < 1 ∧ B < 1
    · rw [ite_eq_left h1, ite_eq_left h1.symm]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 h2.symm), add_comm]
  linarith

/-- The integrand of a column inside of the disk, with the known function added. -/
def gIn (θ k A B : ℝ) : ℝ := if B < 1 then phi θ A B k + (2 + θ * k / 2) else 2 * phi θ A B k + 2 * A

/-- The integrand of a column `a ≤ A < b` outside of the disk. -/
def gOut (θ k a b A B : ℝ) : ℝ := if B < a then 0 else if B < b then phi θ A B k else 2 * phi θ A B k

/-- The points with `a ≤ |p|² < b`. -/
def colS (a b : ℝ) : Set (Mom 2) := {p | a ≤ ‖p‖ ^ 2 ∧ ‖p‖ ^ 2 < b}

theorem measurable_sq (K : Mom 2) : Measurable fun p : Mom 2 => ‖p + K‖ ^ 2 := by fun_prop

theorem measurable_sq0 : Measurable fun p : Mom 2 => ‖p‖ ^ 2 := by fun_prop

theorem measurableSet_colS (a b : ℝ) : MeasurableSet (colS a b) :=
  (measurableSet_le measurable_const measurable_sq0).inter (measurableSet_lt measurable_sq0 measurable_const)

/-- The points with `|p|² ≥ a` and `|p + K|² ≥ a`. -/
def farS (K : Mom 2) (a : ℝ) : Set (Mom 2) := {p | a ≤ ‖p‖ ^ 2 ∧ a ≤ ‖p + K‖ ^ 2}

theorem measurableSet_farS (K : Mom 2) (a : ℝ) : MeasurableSet (farS K a) :=
  (measurableSet_le measurable_const measurable_sq0).inter (measurableSet_le measurable_const (measurable_sq K))

/-- The integrand of the column `a ≤ A < b`. -/
def gCol (θ k a b A B : ℝ) : ℝ := if b ≤ 1 then gIn θ k A B else gOut θ k a b A B

/-- The integral over a column. -/
def colI (K : Mom 2) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in colS a b, ENNReal.ofReal (gCol theta1 (‖K‖ ^ 2) a b (‖p‖ ^ 2) (‖p + K‖ ^ 2))

/-- The integral over the points with `A ≥ a` and `B ≥ a`. -/
def farI (K : Mom 2) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in farS K a, ENNReal.ofReal (phi theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2))

/-- What is left if the columns up to `a` are removed. -/
def restI (K : Mom 2) (a : ℝ) : ℝ≥0∞ :=
  if a < 1 then (∫⁻ p in colS a 1, ENNReal.ofReal (gIn theta1 (‖K‖ ^ 2) (‖p‖ ^ 2) (‖p + K‖ ^ 2))) + farI K 1 else farI K a

theorem measurable_gIn (θ k : ℝ) : Measurable fun z : ℝ × ℝ => gIn θ k z.1 z.2 := by
  have := measurable_phi θ k
  unfold gIn
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) (by fun_prop) (by fun_prop)

theorem measurable_gOut (θ k a b : ℝ) : Measurable fun z : ℝ × ℝ => gOut θ k a b z.1 z.2 := by
  have := measurable_phi θ k
  unfold gOut
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_snd measurable_const) (by fun_prop) (by fun_prop))

theorem measurable_gCol (θ k a b : ℝ) : Measurable fun z : ℝ × ℝ => gCol θ k a b z.1 z.2 := by
  unfold gCol
  split_ifs
  · exact measurable_gIn θ k
  · exact measurable_gOut θ k a b

theorem measurable_pair (K : Mom 2) : Measurable fun p : Mom 2 => (‖p‖ ^ 2, ‖p + K‖ ^ 2) := by fun_prop

/-- The reflection that exchanges `p` and `p + K`. -/
theorem lintegral_reflect (K : Mom 2) (f : Mom 2 → ℝ≥0∞) : ∫⁻ p, f (-(p + K)) = ∫⁻ p, f p := by
  have h1 : ∫⁻ p : Mom 2, f (-(p + K)) = ∫⁻ p : Mom 2, f (-p) :=
    lintegral_add_right_eq_self (fun p : Mom 2 => f (-p)) K
  rw [h1, lintegral_neg_eq_self]

theorem reflect_norm (K p : Mom 2) : ‖-(p + K)‖ = ‖p + K‖ ∧ ‖-(p + K) + K‖ = ‖p‖ := by
  constructor
  · exact norm_neg _
  · rw [show -(p + K) + K = -p by abel, norm_neg]

theorem lint_add3 {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g h : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x ∂ν) + (∫⁻ x, g x ∂ν) + ∫⁻ x, h x ∂ν = ∫⁻ x, (f x + g x + h x) ∂ν := by
  have h1 : Measurable fun x => f x + g x := hf.add hg
  rw [← lintegral_add_left hf, ← lintegral_add_left h1]

/-- One column outside of the disk is removed. -/
theorem farI_step (K : Mom 2) {a b : ℝ} (hab : a < b) (ha : 1 ≤ a) : farI K a = colI K a b + farI K b := by
  obtain ⟨F, hF⟩ : ∃ F : Mom 2 → ℝ≥0∞, F = fun p => ENNReal.ofReal (phi theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]; exact ((measurable_phi theta1 (‖K‖ ^ 2)).comp (measurable_pair K)).ennreal_ofReal
  have hFs : ∀ p, F (-(p + K)) = F p := by
    intro p; rw [hF]; simp only [(reflect_norm K p).1, (reflect_norm K p).2]; rw [phi_swap]
  obtain ⟨S, hS⟩ : ∃ S : Set (Mom 2), S = {p | (a ≤ ‖p‖ ^ 2 ∧ ‖p‖ ^ 2 < b) ∧ b ≤ ‖p + K‖ ^ 2} := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S : Set (Mom 2), S = {p | (a ≤ ‖p + K‖ ^ 2 ∧ ‖p + K‖ ^ 2 < b) ∧ b ≤ ‖p‖ ^ 2} := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ S : Set (Mom 2), S = {p | (a ≤ ‖p‖ ^ 2 ∧ ‖p‖ ^ 2 < b) ∧ (a ≤ ‖p + K‖ ^ 2 ∧ ‖p + K‖ ^ 2 < b)} := ⟨_, rfl⟩
  have m1 := measurable_sq0
  have m2 := measurable_sq K
  have hSm : MeasurableSet S := by
    rw [hS]; exact ((measurableSet_le measurable_const m1).inter (measurableSet_lt m1 measurable_const)).inter
      (measurableSet_le measurable_const m2)
  have hSm' : MeasurableSet S' := by
    rw [hS']; exact ((measurableSet_le measurable_const m2).inter (measurableSet_lt m2 measurable_const)).inter
      (measurableSet_le measurable_const m1)
  have hQm : MeasurableSet Q := by
    rw [hQ]; exact ((measurableSet_le measurable_const m1).inter (measurableSet_lt m1 measurable_const)).inter
      ((measurableSet_le measurable_const m2).inter (measurableSet_lt m2 measurable_const))
  have hSS : ∫⁻ p in S', F p = ∫⁻ p in S, F p := by
    rw [← lintegral_indicator hSm', ← lintegral_indicator hSm, ← lintegral_reflect K]
    refine lintegral_congr fun p => ?_
    have h1 : -(p + K) ∈ S' ↔ p ∈ S := by
      rw [hS, hS']; simp only [mem_ofPred_eq, (reflect_norm K p).1, (reflect_norm K p).2]
    by_cases h : p ∈ S
    · rw [indicator_of_mem (h1.mpr h), indicator_of_mem h, hFs]
    · rw [indicator_of_notMem (fun h' => h (h1.mp h')), indicator_of_notMem h]
  have hcol : colI K a b = (∫⁻ p in Q, F p) + (∫⁻ p in S, F p) + ∫⁻ p in S, F p := by
    unfold colI
    rw [← lintegral_indicator (measurableSet_colS a b), ← lintegral_indicator hQm, ← lintegral_indicator hSm,
      lint_add3 (hFm.indicator hQm) (hFm.indicator hSm)]
    refine lintegral_congr fun p => ?_
    have hb1 : ¬ b ≤ 1 := by linarith
    have h2 := phi_nonneg K p
    simp only [indicator_apply, hQ, hS, hF, colS, mem_ofPred_eq, gCol, gOut, ite_eq_right hb1]
    by_cases c1 : a ≤ ‖p‖ ^ 2 ∧ ‖p‖ ^ 2 < b
    · rcases lt_or_ge (‖p + K‖ ^ 2) a with c2 | c2
      · simp [c1, c2, not_le.mpr c2, not_le.mpr (c2.trans hab)]
      · rcases lt_or_ge (‖p + K‖ ^ 2) b with c3 | c3
        · simp [c1, c2, c3, not_lt.mpr c2, not_le.mpr c3]
        · simp only [c1, c2, c3, not_lt.mpr c2, not_lt.mpr c3, and_true, and_false, if_true, if_false, zero_add]
          rw [← ENNReal.ofReal_add h2 h2]; congr 1; ring
    · simp [c1]
  have hfar : farI K a = (∫⁻ p in Q, F p) + (∫⁻ p in S, F p) + (∫⁻ p in S', F p) + farI K b := by
    have e : farI K b = ∫⁻ p in farS K b, F p := by rw [hF]; rfl
    have e' : farI K a = ∫⁻ p in farS K a, F p := by rw [hF]; rfl
    have h4 : Measurable fun p => Q.indicator F p + S.indicator F p + S'.indicator F p :=
      ((hFm.indicator hQm).add (hFm.indicator hSm)).add (hFm.indicator hSm')
    rw [e, e', ← lintegral_indicator (measurableSet_farS K a), ← lintegral_indicator (measurableSet_farS K b),
      ← lintegral_indicator hQm, ← lintegral_indicator hSm, ← lintegral_indicator hSm',
      lint_add3 (hFm.indicator hQm) (hFm.indicator hSm), ← lintegral_add_left h4]
    refine lintegral_congr fun p => ?_
    simp only [indicator_apply, hQ, hS, hS', farS, mem_ofPred_eq]
    rcases lt_or_ge (‖p‖ ^ 2) a with c1 | c1
    · simp [not_le.mpr c1, not_le.mpr (c1.trans hab)]
    · rcases lt_or_ge (‖p + K‖ ^ 2) a with c2 | c2
      · simp [not_le.mpr c2, not_le.mpr (c2.trans hab)]
      · rcases lt_or_ge (‖p‖ ^ 2) b with c3 | c3 <;> rcases lt_or_ge (‖p + K‖ ^ 2) b with c4 | c4 <;>
          simp [c1, c2, c3, c4, not_lt.mpr, not_le.mpr]
  rw [hfar, hcol, hSS]

/-- One column inside of the disk is removed. -/
theorem inI_step (K : Mom 2) {a b : ℝ} (hab : a < b) (hb : b ≤ 1) : restI K a = colI K a b + restI K b := by
  have hm : Measurable fun p : Mom 2 => ENNReal.ofReal (gIn theta1 (‖K‖ ^ 2) (‖p‖ ^ 2) (‖p + K‖ ^ 2)) :=
    ((measurable_gIn theta1 (‖K‖ ^ 2)).comp (measurable_pair K)).ennreal_ofReal
  have hc : colI K a b = ∫⁻ p in colS a b, ENNReal.ofReal (gIn theta1 (‖K‖ ^ 2) (‖p‖ ^ 2) (‖p + K‖ ^ 2)) := by
    unfold colI gCol; simp only [ite_eq_left hb]
  have ha : a < 1 := lt_of_lt_of_le hab hb
  rw [hc]
  unfold restI
  rw [ite_eq_left ha]
  rcases lt_or_eq_of_le hb with h1 | h1
  · have hu : colS a 1 = colS a b ∪ colS b 1 := by
      ext p; simp only [colS, mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨h2, h3⟩
        rcases lt_or_ge (‖p‖ ^ 2) b with h4 | h4
        · exact Or.inl ⟨h2, h4⟩
        · exact Or.inr ⟨h4, h3⟩
      · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
        · exact ⟨h2, h3.trans h1⟩
        · exact ⟨hab.le.trans h2, h3⟩
    have hd : Disjoint (colS a b) (colS b 1) := by
      rw [Set.disjoint_left]; intro p h2 h3; exact absurd h2.2 (not_lt.mpr h3.1)
    rw [ite_eq_left h1, hu, lintegral_union (measurableSet_colS b 1) hd, add_assoc]
  · rw [ite_eq_right (by linarith), h1]

theorem restI_step (K : Mom 2) {a b : ℝ} (hab : a < b) (h : b ≤ 1 ∨ 1 ≤ a) : restI K a = colI K a b + restI K b := by
  rcases h with h | h
  · exact inI_step K hab h
  · have h1 : ¬ a < 1 := not_lt.mpr h
    have h2 : ¬ b < 1 := by linarith
    unfold restI; rw [ite_eq_right h1, ite_eq_right h2]; exact farI_step K hab h

/-- **The bound of all columns gives Proposition 5.6.** -/
theorem H_of_restI (K : Mom 2) (hK : 0 < ‖K‖)
    (h : restI K 0 ≤ ENNReal.ofReal (2 * Real.pi - Real.pi / 100 * min (‖K‖ ^ 2) 4)) :
    Integrable (beta0 theta1 K) ∧ 0.020 * min 1 (4 / ‖K‖ ^ 2) ≤ Hfun theta1 K := by
  have hpi := Real.pi_pos
  have hk : 0 < ‖K‖ ^ 2 := by positivity
  obtain ⟨F, hF⟩ : ∃ F : Mom 2 → ℝ, F = fun p => if ‖p‖ ^ 2 < 1 then gIn theta1 (‖K‖ ^ 2) (‖p‖ ^ 2) (‖p + K‖ ^ 2)
    else if ‖p + K‖ ^ 2 < 1 then 0 else phi theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    exact Measurable.ite (measurableSet_lt measurable_sq0 measurable_const)
      ((measurable_gIn theta1 (‖K‖ ^ 2)).comp (measurable_pair K))
      (Measurable.ite (measurableSet_lt (measurable_sq K) measurable_const) measurable_const
        ((measurable_phi theta1 (‖K‖ ^ 2)).comp (measurable_pair K)))
  have hF0 : ∀ p, 0 ≤ F p := by
    intro p
    have h1 := phi_nonneg K p
    have h2 : 0 ≤ theta1 := by norm_num [theta1]
    rw [hF]; simp only [gIn]
    split_ifs <;> positivity
  have hint : ∫⁻ p, ENNReal.ofReal (F p) = restI K 0 := by
    have hm : Measurable fun p : Mom 2 => ENNReal.ofReal (gIn theta1 (‖K‖ ^ 2) (‖p‖ ^ 2) (‖p + K‖ ^ 2)) :=
      ((measurable_gIn theta1 (‖K‖ ^ 2)).comp (measurable_pair K)).ennreal_ofReal
    unfold restI farI
    rw [ite_eq_left (by norm_num), ← lintegral_indicator (measurableSet_colS 0 1), ← lintegral_indicator (measurableSet_farS K 1),
      ← lintegral_add_left (hm.indicator (measurableSet_colS 0 1))]
    refine lintegral_congr fun p => ?_
    have h0 : 0 ≤ ‖p‖ ^ 2 := by positivity
    rw [hF]; simp only [indicator_apply, colS, farS, mem_ofPred_eq]
    rcases lt_or_ge (‖p‖ ^ 2) 1 with c1 | c1 <;> rcases lt_or_ge (‖p + K‖ ^ 2) 1 with c2 | c2
    · simp [c1, not_le.mpr c1]
    · simp [c1, not_le.mpr c1]
    · simp [c2, not_lt.mpr c1, not_le.mpr c2]
    · simp [c1, c2, not_lt.mpr c1, not_lt.mpr c2]
  have hmin : min (‖K‖ ^ 2) 4 ≤ 4 := min_le_right _ _
  have hnn : 0 ≤ 2 * Real.pi - Real.pi / 100 * min (‖K‖ ^ 2) 4 := by nlinarith
  have hFi : Integrable F := by
    refine (lintegral_ofReal_ne_top_iff_integrable hFm.aestronglyMeasurable (Filter.Eventually.of_forall hF0)).1 ?_
    rw [hint]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hFI : ∫ p, F p ≤ 2 * Real.pi - Real.pi / 100 * min (‖K‖ ^ 2) 4 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0) hFm.aestronglyMeasurable, hint]
    exact ENNReal.toReal_le_of_le_ofReal hnn h
  obtain ⟨s, hs⟩ : ∃ s : Mom 2 → ℝ, s = fun p => F p - 2 * uOne ‖p‖ := ⟨_, rfl⟩
  have hsi : Integrable s := by rw [hs]; exact hFi.sub (integrable_uOne.const_mul 2)
  have hsI : ∫ p, s p ≤ -(Real.pi / 100 * min (‖K‖ ^ 2) 4) := by
    rw [hs, integral_sub hFi (integrable_uOne.const_mul 2), integral_const_mul, integral_uOne]; linarith
  have hσ : MeasurePreserving (fun p : Mom 2 => -(p + K)) :=
    (Measure.measurePreserving_neg volume).comp (measurePreserving_add_right volume K)
  have hσe : MeasurableEmbedding (fun p : Mom 2 => -(p + K)) :=
    ((Homeomorph.addRight K).trans (Homeomorph.neg (Mom 2))).measurableEmbedding
  have hs2 : Integrable fun p => s (-(p + K)) := (hσ.integrable_comp_emb hσe).2 hsi
  have hsI2 : ∫ p, s (-(p + K)) = ∫ p, s p := hσ.integral_comp hσe s
  have hq : ∀ p : Mom 2, q4 theta1 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) = -(s p + s (-(p + K))) / 2 := by
    intro p
    have hu : ∀ x : Mom 2, uOne ‖x‖ = if ‖x‖ ^ 2 < 1 then 1 else 0 := by
      intro x
      have : ‖x‖ < 1 ↔ ‖x‖ ^ 2 < 1 := by
        constructor <;> intro h <;> nlinarith [norm_nonneg x]
      unfold uOne; simp only [this]
    rw [hs]; simp only [hu, hF, (reflect_norm K p).1, (reflect_norm K p).2, gIn]
    rw [q4_eq, phi_swap theta1 (‖p + K‖ ^ 2)]
    unfold pp fF
    rcases lt_or_ge (‖p‖ ^ 2) 1 with c1 | c1 <;> rcases lt_or_ge (‖p + K‖ ^ 2) 1 with c2 | c2
    · simp only [c1, c2, and_self, if_true]; ring
    · simp only [c1, not_lt.mpr c2, and_false, if_true, if_false]
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · simp only [c2, not_lt.mpr c1, false_and, if_true, if_false]
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · simp only [not_lt.mpr c1, not_lt.mpr c2, false_and, if_false]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  refine ends_of_int hK (I₀ := Real.pi / 100 * min (‖K‖ ^ 2) 4) ⟨?_, ?_⟩ ?_
  · refine (((hsi.add hs2).neg.div_const 2)).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.neg_apply, Pi.add_apply]; rw [hq p]
  · simp only [hq]
    rw [integral_div, integral_neg, integral_add hsi hs2, hsI2]; linarith
  · have e : min 1 (4 / ‖K‖ ^ 2) * ‖K‖ ^ 2 = min (‖K‖ ^ 2) 4 := by
      rw [min_mul_of_nonneg _ _ hk.le, one_mul, div_mul_cancel₀ _ hk.ne']
    rw [← e]; apply le_of_eq; ring

end HubbardFerro.Cert2D
