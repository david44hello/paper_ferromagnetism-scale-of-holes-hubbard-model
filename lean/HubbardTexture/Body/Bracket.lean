-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Body.DipFree
public import HubbardTexture.Body.Label
public import HubbardTexture.Flip.Hops
public import HubbardTexture.Wall.Marks
public import HubbardTexture.Angle.Main
import all HubbardDoping.Body.Bonds
import all HubbardTexture.Angle.Main

/-! # The average of the bracket in equation (A.8) over the labels -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

open Classical in
/-- The bracket on the right side of `label_bound` for the amplitudes of a state, summed over the other holes. -/
def labelBracket {L : ℕ} [NeZero L] (b l : ℕ) (v : T3 L) (δ κ w β₁ : ℝ) (sg : T3 L → T3 L → ℝ)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (ω : T3 L → Label (T3 L)) : ℝ :=
  ∑ Y : Finset (T3 L), (freeE l v ω (amplAt l v Y (amp sg f Y) ω) -
      (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω) +
    w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then
      ‖amplAt l v Y (amp sg f Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0) +
    β₁ * (∑ x, if Marked b κ l v Y ω x then ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0) +
    alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2)

/-! ### Arithmetic -/

private lemma br_scale {C t κ k h : ℝ} (ht : 0 < t) :
    C / t * ((κ ^ 2 + 1 / t ^ 3) * t ^ 2 * k + h / t ^ 6) =
      C * κ ^ 2 * t * k + C / t ^ 2 * k + C / t ^ 2 * (h / t ^ 5) := by
  field_simp

private lemma br_small {C t κ δ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hδ : 0 < δ) (ht : 1 ≤ t) (h1 : C ≤ t)
    (h2 : C / δ ≤ t) (h3 : 4 * C / κ ≤ t) :
    0 ≤ C / t ^ 2 ∧ C / t ^ 2 ≤ 1 ∧ C / t ^ 2 ≤ δ ∧ C / t ^ 2 ≤ κ * t / 4 := by
  have ht0 : 0 < t := by linarith
  have ht2 : 0 < t ^ 2 := by positivity
  have htt : t ≤ t ^ 2 := by nlinarith
  have h2' : C ≤ t * δ := (div_le_iff₀ hδ).1 h2
  have h3' : 4 * C ≤ t * κ := (div_le_iff₀ hκ).1 h3
  have h12 : 1 ≤ t ^ 2 := by nlinarith
  refine ⟨by positivity, (div_le_one ht2).2 (by linarith), (div_le_iff₀ ht2).2 ?_, (div_le_iff₀ ht2).2 ?_⟩
  · have := mul_le_mul_of_nonneg_left htt hδ.le
    linarith
  · have h0 : 0 ≤ t * κ := by positivity
    have := mul_le_mul_of_nonneg_left h12 h0
    linarith

/-- The hypothesis of Proposition A.2. -/
private lemma br_weak_arith {C t κ q k kw W H : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hk : 0 ≤ k) (hkw : kw ≤ k) (hH : 0 ≤ H)
    (h2 : 4 ≤ κ * t) (hCκ : C * κ ≤ 1 / 4) (hq1 : q ≤ 1) (hq2 : q ≤ κ * t / 4)
    (hW : W ≤ 2 * kw + (C * κ ^ 2 * t * k + q * k + q * H)) : W ≤ κ * t * k + H := by
  have e1 : C * κ ^ 2 * t * k ≤ 1 / 4 * (κ * t * k) := by
    have := mul_le_mul_of_nonneg_right hCκ (show 0 ≤ κ * t * k by positivity)
    calc C * κ ^ 2 * t * k = C * κ * (κ * t * k) := by ring
      _ ≤ _ := this
  have e2 : q * k ≤ κ * t / 4 * k := mul_le_mul_of_nonneg_right hq2 hk
  have e3 : q * H ≤ 1 * H := mul_le_mul_of_nonneg_right hq1 hH
  have e4 : 4 * k ≤ κ * t * k := mul_le_mul_of_nonneg_right h2 hk
  have e5 : κ * t / 4 * k = 1 / 4 * (κ * t * k) := by ring
  linarith

/-- The gradient energy is at most a constant times the kinetic energy. -/
private lemma br_grad_arith {p A k ki F D : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1.8821) (hF : 0 ≤ F) (hk : 0 ≤ k) (hki : ki ≤ k)
    (h1 : F ≤ ki) (hD : D ≤ 48 * F) (h0 : F - p * D + A ≤ ki) : A ≤ 92 * k := by
  have e1 : p * D ≤ p * (48 * F) := mul_le_mul_of_nonneg_left hD hp
  have e2 : p * F ≤ 1.8821 * F := mul_le_mul_of_nonneg_right hp' hF
  linarith

/-- The sum of all terms. `A = α₃ G`, `H = h / l⁵`, `H' = h / l⁶`, `q = C₇ / l²`, `R = C₇ / κ⁴`. -/
private lemma br_final_arith {C₇ C₈ C' δ κ w β t q a E A G k ki kw W₁ W₂ M V H H' R : ℝ}
    (hC₇ : 0 < C₇) (hC₈ : 0 < C₈) (hC' : 0 < C') (hδ : 0 < δ) (hw : 0 ≤ w) (hw' : w ≤ 1 / 4) (hβ : 0 ≤ β)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 < t) (hR : 0 < R) (hk : 0 ≤ k) (hki : ki + kw = k) (hkw : 0 ≤ kw)
    (hH : 0 ≤ H) (hH' : 0 ≤ H') (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqδ : q ≤ δ)
    (hA : A = a * G) (hAk : A ≤ 92 * k) (hE : E + (1 - δ) * A ≤ ki) (hW : W₁ ≤ W₂)
    (hW₂ : W₂ ≤ 2 * kw + (C₇ * κ ^ 2 * t * k + q * k + q * H))
    (hM : M ≤ R * (t ^ 2 * k + H')) (hV : V ≤ (1 + C₈ * δ) * G + C₈ * δ * k + C' * H) :
    E + w * W₁ + β * M + a * V ≤
      (1 + (93 * C₈ + C₇ + 100) * δ) * k + (93 * C₈ + C₇ + 100) * w * κ ^ 2 * t * k +
        (R + C' + 1) * β * t ^ 2 * k + (R + C' + 1) * (H + β * H') := by
  have w1 : w * W₁ ≤ w * (2 * kw + (C₇ * κ ^ 2 * t * k + q * k + q * H)) :=
    mul_le_mul_of_nonneg_left (hW.trans hW₂) hw
  have w2 : w * kw ≤ 1 / 4 * kw := mul_le_mul_of_nonneg_right hw' hkw
  have w3 : w * (q * k) ≤ 1 * (δ * k) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hqδ hk) (by positivity) (by norm_num)
  have w4 : w * (q * H) ≤ 1 * (1 * H) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hq1 hH) (by positivity) (by norm_num)
  have m1 : β * M ≤ β * (R * (t ^ 2 * k + H')) := mul_le_mul_of_nonneg_left hM hβ
  have v1 : a * V ≤ a * ((1 + C₈ * δ) * G + C₈ * δ * k + C' * H) := mul_le_mul_of_nonneg_left hV ha
  have v2 : a * (C₈ * δ * k) ≤ 1 * (C₈ * δ * k) := mul_le_mul_of_nonneg_right ha' (by positivity)
  have v3 : a * (C' * H) ≤ 1 * (C' * H) := mul_le_mul_of_nonneg_right ha' (by positivity)
  have v4 : (δ + C₈ * δ) * A ≤ (δ + C₈ * δ) * (92 * k) := mul_le_mul_of_nonneg_left hAk (by positivity)
  have p1 : 0 ≤ (93 * C₈ + 100) * (w * κ ^ 2 * t * k) := by positivity
  have p2 : 0 ≤ (C' + 1) * (β * t ^ 2 * k) := by positivity
  have p3 : 0 ≤ (C' + 1) * (β * H') := by positivity
  have p4 : 0 ≤ R * H := by positivity
  have p5 : 0 ≤ (C₇ + 7) * (δ * k) := by positivity
  subst hA
  linarith

/-! ### Measurability and integrability -/

section Meas

variable {L : ℕ} [NeZero L]

private lemma br_meas_flipped (l : ℕ) (v y : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => Flipped l v ω y :=
  measurableSet_setOfPred.1 (HubbardDoping.Body.measurable_label_set (V := T3 L) (cellIdx l v y) (fun B => y ∈ B))

private lemma br_meas_isolated (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (y : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => Isolated b l v Y ω y := by
  unfold Isolated
  exact Measurable.forall fun z => Measurable.imp measurable_const
    (Measurable.and measurable_const (Measurable.and measurable_const
      (Measurable.imp measurable_const (br_meas_flipped l v z).not)))

private lemma br_meas_weakB (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (a : Fin 3) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => WeakB κ l v Y ω a x := by
  unfold WeakB
  exact Measurable.and measurable_const (Measurable.and (br_meas_flipped l v x).not
    (Measurable.and (br_meas_flipped l v (x + ee a)).not
      (measurableSet_setOfPred.1 (main_measurable_weakWall κ l v Y (cellIdx l v x) (cellIdx l v (x + ee a))))))

private lemma br_meas_dropB (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (a : Fin 3) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => DropB κ l v Y ω a x := by
  unfold DropB
  exact Measurable.and (measurableSet_setOfPred.1 (HubbardDoping.Body.measurable_freeBond l v a x)).not
    (br_meas_weakB κ l v Y a x).not

private lemma br_meas_marked (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => Marked b κ l v Y ω x := by
  unfold Marked
  exact Measurable.and (br_meas_flipped l v x).not (Measurable.exists fun a => Measurable.or
    (Measurable.and (br_meas_dropB κ l v Y a x)
      (Measurable.and (br_meas_flipped l v (x + ee a)) (br_meas_isolated b l v Y (x + ee a))).not)
    (Measurable.and (br_meas_dropB κ l v Y a (x - ee a))
      (Measurable.and (br_meas_flipped l v (x - ee a)) (br_meas_isolated b l v Y (x - ee a))).not))

private lemma br_meas_phase (l : ℕ) (v : T3 L) (a : Fin 3) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => bondPhase l v ω a x := by
  by_cases h : cellIdx l v x = cellIdx l v (x + Pi.single a 1)
  · have e : (fun ω : T3 L → Label (T3 L) => bondPhase l v ω a x) = fun _ => 1 := by
      funext ω
      unfold bondPhase
      rw [ite_eq_left h]
    rw [e]
    exact measurable_const
  · have e : (fun ω : T3 L → Label (T3 L) => bondPhase l v ω a x) = fun ω =>
        (fun p : Label (T3 L) × Label (T3 L) => wallPhase (dirVec p.1.1) (dirVec p.2.1))
          (ω (cellIdx l v x), ω (cellIdx l v (x + Pi.single a 1))) := by
      funext ω
      unfold bondPhase
      rw [ite_eq_right h]
    rw [e]
    exact HubbardDoping.Body.measurable_pair_apply _ HubbardDoping.Body.measurable_wallPhase _ _

omit [NeZero L] in
private lemma br_phase_le (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) :
    ‖bondPhase l v ω a x‖ ≤ 1 := by
  unfold bondPhase
  split_ifs
  · exact le_of_eq norm_one
  · exact HubbardDoping.Body.norm_wallPhase_le _ _

private lemma br_meas_ampl (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (x : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => amplAt l v Y g ω x := by
  unfold amplAt
  exact HubbardDoping.Body.measurable_ampl _ _ _

private lemma br_int_ampl (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g)
    (x : T3 L) : Integrable (fun ω => ‖amplAt l v Y g ω x‖ ^ 2) (allMeasure (T3 L) (T3 L)) := by
  unfold amplAt
  exact (HubbardDoping.Body.integral_ampl _ _ _ (hg.2 x)).1

private lemma br_sq_le {A c p : ℂ} (hp : ‖p‖ ≤ 1) : ‖A - p * c‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have h1 : ‖A - p * c‖ ≤ ‖A‖ + ‖c‖ := by
    have h2 : ‖p * c‖ ≤ ‖c‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hp
    have h3 := norm_sub_le A (p * c)
    linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖A‖ - ‖c‖)]

open Classical in
private lemma br_int_weak (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (hg : IsHoleFamily Y g) (a : Fin 3) (x : T3 L) :
    Integrable (fun ω => if WeakB κ l v Y ω a x then
      ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure (T3 L) (T3 L)) := by
  refine (HubbardDoping.Body.dominated_integral (allMeasure (T3 L) (T3 L)) _
    (fun ω => ‖amplAt l v Y g ω (x + ee a)‖ ^ 2)
    (fun ω => ‖amplAt l v Y g ω x‖ ^ 2) ?_ ?_ (br_int_ampl l v Y g hg _) (br_int_ampl l v Y g hg _) ?_
    _ _ rfl le_rfl).1
  · exact HubbardDoping.Body.measurable_ite_sq _ (measurableSet_setOfPred.2 (br_meas_weakB κ l v Y a x)) _ _ _
      (br_meas_ampl l v Y g (x + ee a)) (br_meas_phase l v a x) (br_meas_ampl l v Y g x)
  · intro ω
    split_ifs
    · positivity
    · exact le_rfl
  · intro ω
    split_ifs
    · exact br_sq_le (br_phase_le l v ω a x)
    · positivity

open Classical in
private lemma br_int_marked (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (hg : IsHoleFamily Y g) (x : T3 L) :
    Integrable (fun ω => if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure (T3 L) (T3 L)) := by
  unfold amplAt
  exact (HubbardDoping.Body.restricted_ampl_integral _ _ _ (hg.2 x) _
    (measurableSet_setOfPred.2 (br_meas_marked b κ l v Y x))).1

private lemma br_weakB_mono {κ : ℝ} {l : ℕ} {v : T3 L} {Y : Finset (T3 L)} {ω : T3 L → Label (T3 L)} {a : Fin 3}
    {x : T3 L} (h : WeakB κ l v Y ω a x) : WeakB (2 * κ) l v Y ω a x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e1 : κ ^ 2 * (l : ℝ) ^ 2 ≤ (2 * κ) ^ 2 * (l : ℝ) ^ 2 := by nlinarith [sq_nonneg (κ * l)]
  have e2 : κ ^ 2 ≤ (2 * κ) ^ 2 := by nlinarith [sq_nonneg κ]
  exact ⟨h1, h2, h3, h4, h5.trans e1, h6.trans e1, h7.trans e2⟩

end Meas

/-! ### The sums over the positions of the other holes -/

section Sums

variable {L : ℕ} [NeZero L]

private def brF (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, freeE l v ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L)

private def brD (b l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, dipE b l v Y ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L)

private def brG (b l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (g Y) ω ∂allMeasure (T3 L) (T3 L)

open Classical in
private def brW (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, (if WeakB κ l v Y ω a x then
    ‖amplAt l v Y (g Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (g Y) ω x‖ ^ 2 else 0)
    ∂allMeasure (T3 L) (T3 L)

open Classical in
private def brM (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ x, ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y (g Y) ω x‖ ^ 2 else 0)
    ∂allMeasure (T3 L) (T3 L)

private def brV (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y (g Y) ω x‖ ^ 2
    ∂allMeasure (T3 L) (T3 L)

open Classical in
private def brKi (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0

open Classical in
private def brKw (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then 0 else sqn (hopVec (g Y) a x)

private lemma br_kin (l : ℕ) (v : T3 L) (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) :
    brKi l v (amp sg f) + brKw l v (amp sg f) = kinSum sg f := by
  unfold brKi brKw kinSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact add_zero _
  · exact zero_add _

private lemma br_kw_nonneg (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : 0 ≤ brKw l v g := by
  unfold brKw
  refine Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact le_rfl
  · exact sqn_nonneg' _

private lemma br_free_nonneg (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) : 0 ≤ brF l v g := by
  unfold brF
  exact Finset.sum_nonneg fun Y _ => integral_nonneg fun ω => freeE_nonneg l v ω _

open Classical in
/-- Proposition 4.4, summed over `Y`. -/
private lemma br_hops (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L)
    (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) (hg : ∀ Y, IsHoleFamily Y (g Y)) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    brF l v g - (1 - δ) * kap0 * brD b l v g + (1 - δ) * alpha3 * brG b l v g ≤ brKi l v g := by
  have h : ∀ Y : Finset (T3 L),
      ∫ ω, freeE l v ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L) -
          (1 - δ) * kap0 * ∫ ω, dipE b l v Y ω (amplAt l v Y (g Y) ω) ∂allMeasure (T3 L) (T3 L) +
        (1 - δ) * alpha3 * ∫ ω, gradM b l v Y (g Y) ω ∂allMeasure (T3 L) (T3 L) ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0 := by
    intro Y
    obtain ⟨i1, i2, _, i4⟩ := prop_4_4 b l hb hl hL v Y (g Y) (hg Y) δ hδ hδ1
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul] at i4
    exact i4
  have hs := Finset.sum_le_sum fun Y (_ : Y ∈ (Finset.univ : Finset (Finset (T3 L)))) => h Y
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  exact hs

private lemma br_dip (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L)
    (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) (hg : ∀ Y, IsHoleFamily Y (g Y)) :
    brD b l v g ≤ 48 * brF l v g := by
  unfold brD brF
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  obtain ⟨i1, i2, _, _⟩ := prop_4_4 b l hb hl hL v Y (g Y) (hg Y) 0 le_rfl zero_le_one
  rw [← integral_const_mul]
  exact integral_mono i2 (i1.const_mul _) fun ω => dipE_le_freeE b l hb hL v Y ω _

private lemma br_weak_mono (κ : ℝ) (l : ℕ) (v : T3 L) (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ)
    (hg : ∀ Y, IsHoleFamily Y (g Y)) : brW κ l v g ≤ brW (2 * κ) l v g := by
  classical
  unfold brW
  refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
  refine integral_mono (br_int_weak κ l v Y (g Y) (hg Y) a x) (br_int_weak (2 * κ) l v Y (g Y) (hg Y) a x) fun ω => ?_
  by_cases h : WeakB κ l v Y ω a x
  · have h' := br_weakB_mono h
    dsimp only
    rw [ite_eq_left h, ite_eq_left h']
  · dsimp only
    rw [ite_eq_right h]
    split_ifs
    · positivity
    · exact le_rfl

private lemma br_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ ψ : Ω → ℝ} (h : Integrable φ μ)
    (h' : Integrable ψ μ) : Integrable (fun ω => φ ω + ψ ω) μ := h.add h'

private lemma br_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ ψ : Ω → ℝ} (h : Integrable φ μ)
    (h' : Integrable ψ μ) : Integrable (fun ω => φ ω - ψ ω) μ := h.sub h'

open Classical in
/-- The integral of the bracket for one `Y`. -/
private lemma br_one (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L) (δ κ w β₁ : ℝ)
    (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) :
    Integrable (fun ω => freeE l v ω (amplAt l v Y g ω) - (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y g ω) +
      w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then
        ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) +
      β₁ * (∑ x, if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
      alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2) (allMeasure (T3 L) (T3 L)) ∧
    ∫ ω, (freeE l v ω (amplAt l v Y g ω) - (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y g ω) +
      w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then
        ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) +
      β₁ * (∑ x, if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
      alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2) ∂allMeasure (T3 L) (T3 L) =
    ∫ ω, freeE l v ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L) -
      (1 - δ) * kap0 * ∫ ω, dipE b l v Y ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L) +
      w * (∑ a, ∑ x, ∫ ω, (if WeakB κ l v Y ω a x then
        ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0)
          ∂allMeasure (T3 L) (T3 L)) +
      β₁ * (∑ x, ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure (T3 L) (T3 L)) +
      alpha3 * ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 ∂allMeasure (T3 L) (T3 L) := by
  obtain ⟨i1, i2, _, _⟩ := prop_4_4 b l hb hl hL v Y g hg 0 le_rfl zero_le_one
  have w0 := br_int_weak κ l v Y g hg
  have m0 := br_int_marked b κ l v Y g hg
  have p0 := integrable_potV κ l v Y g hg
  have w1 := fun a => integrable_finsetSum Finset.univ fun x _ => w0 a x
  have w2 := integrable_finsetSum Finset.univ fun a _ => w1 a
  have m1 := integrable_finsetSum Finset.univ fun x _ => m0 x
  have p1 := fun a => integrable_finsetSum Finset.univ fun x _ => p0 a x
  have p2 := integrable_finsetSum Finset.univ fun a _ => p1 a
  have j1 := br_sub i1 (i2.const_mul ((1 - δ) * kap0))
  have j2 := br_add j1 (w2.const_mul w)
  have j3 := br_add j2 (m1.const_mul β₁)
  have j4 := br_add j3 (p2.const_mul alpha3)
  refine ⟨j4, ?_⟩
  have ew := integral_finsetSum Finset.univ fun a _ => w1 a
  have ew' := fun a => integral_finsetSum Finset.univ fun x _ => w0 a x
  have em := integral_finsetSum Finset.univ fun x _ => m0 x
  have ep := integral_finsetSum Finset.univ fun a _ => p1 a
  have ep' := fun a => integral_finsetSum Finset.univ fun x _ => p0 a x
  rw [integral_add j3 (p2.const_mul alpha3), integral_add j2 (m1.const_mul β₁), integral_add j1 (w2.const_mul w),
    integral_sub i1 (i2.const_mul ((1 - δ) * kap0)), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, ew, em, ep]
  simp only [ew', ep']

private lemma br_total (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L) (δ κ w β₁ : ℝ)
    (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (hf : ∀ X, Dummy X (f X)) :
    Integrable (labelBracket b l v δ κ w β₁ sg f) (allMeasure (T3 L) (T3 L)) ∧
    ∫ ω, labelBracket b l v δ κ w β₁ sg f ω ∂allMeasure (T3 L) (T3 L) =
      brF l v (amp sg f) - (1 - δ) * kap0 * brD b l v (amp sg f) + w * brW κ l v (amp sg f) +
        β₁ * brM b κ l v (amp sg f) + alpha3 * brV κ l v (amp sg f) := by
  have h := fun Y : Finset (T3 L) => br_one b l hb hl hL v δ κ w β₁ Y (amp sg f Y) (amp_hole sg f hf Y)
  constructor
  · exact integrable_finsetSum Finset.univ fun Y _ => (h Y).1
  · refine (integral_finsetSum Finset.univ fun Y _ => (h Y).1).trans ?_
    rw [Finset.sum_congr rfl fun Y _ => (h Y).2, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rfl

end Sums

/-- The average of the bracket for given scales: at most the kinetic energy, up to small terms. -/
theorem bracket_average (hloop : LoopBound 3) (htwo : TwoHoleBound 3) : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∀ b : ℕ, 1 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ (l₀ : ℕ) (C' : ℝ), 0 < C' ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ),
      l₀ ≤ l → C * l ≤ L → 8 * b + 4 ≤ L → IsSignRule sg → (∀ X, Dummy X (f X)) → ∃ v : T3 L,
      ∀ w β₁ : ℝ, 0 ≤ w → w ≤ 1 / 4 → 0 ≤ β₁ →
        Integrable (labelBracket b l v δ κ w β₁ sg f) (allMeasure _ _) ∧
        ∫ ω, labelBracket b l v δ κ w β₁ sg f ω ∂allMeasure _ _ ≤
          (1 + C * δ) * kinSum sg f + C * w * κ ^ 2 * l * kinSum sg f + C' * β₁ * (l : ℝ) ^ 2 * kinSum sg f +
            C' * (1 / (l : ℝ) ^ 5 + β₁ / (l : ℝ) ^ 6) * holeSum sg f := by
  obtain ⟨C₇, hC₇, h7⟩ := prop_A_1 hloop htwo
  obtain ⟨C₈, hC₈, h8⟩ := prop_A_2 hloop htwo
  have hC1 : 1 ≤ 93 * C₈ + C₇ + 100 := by linarith
  have hC0 : 0 < 93 * C₈ + C₇ + 100 := by linarith
  refine ⟨93 * C₈ + C₇ + 100, hC1, fun δ hδ hδC b hb => ?_⟩
  have hδ8 : δ < 1 / C₈ := hδC.trans_le (one_div_le_one_div_of_le hC₈ (by linarith))
  have hδ1 : δ ≤ 1 := hδC.le.trans ((div_le_one hC0).2 hC1)
  obtain ⟨κ₈, hκ₈, h8⟩ := h8 δ hδ hδ8 b hb
  refine ⟨min κ₈ (min (1 / 8) (1 / (4 * (C₇ + 1)))), by positivity, fun κ hκ hκ₀ => ?_⟩
  have hκa : κ ≤ κ₈ := hκ₀.trans (min_le_left _ _)
  have hκb : κ ≤ 1 / 8 := hκ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκc : κ ≤ 1 / (4 * (C₇ + 1)) := hκ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCκ : C₇ * κ ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C₇ + 1))).1 hκc
    linarith
  obtain ⟨l₈, C', hC', h8⟩ := h8 κ hκ hκa
  refine ⟨l₈ + 5 + ⌈4 / κ + 4 * C₇ / κ + C₇ + C₇ / δ⌉₊, C₇ / κ ^ 4 + C' + 1, by positivity, ?_⟩
  intro L _ l sg f hl hL hbL hsg hf
  have hl8 : l₈ ≤ l := by omega
  have hl5 : 5 ≤ l := by omega
  have hl1 : 1 ≤ l := by omega
  have hln : ⌈4 / κ + 4 * C₇ / κ + C₇ + C₇ / δ⌉₊ ≤ l := by omega
  have hlr : 4 / κ + 4 * C₇ / κ + C₇ + C₇ / δ ≤ (l : ℝ) := Nat.ceil_le.1 hln
  have ht1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have ht0 : (0 : ℝ) < (l : ℝ) := by linarith
  have x1 : 0 < 4 / κ := by positivity
  have x2 : 0 < 4 * C₇ / κ := by positivity
  have x3 : 0 < C₇ / δ := by positivity
  have hκl : 4 ≤ κ * (l : ℝ) := by
    have h4 : 4 / κ ≤ (l : ℝ) := by linarith
    have := (div_le_iff₀ hκ).1 h4
    linarith
  have hL7 : C₇ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith) ht0.le).trans hL
  have hL8 : C₈ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith) ht0.le).trans hL
  obtain ⟨v, hM, hW⟩ := h7 L l κ sg f hl5 hL7 hκ hκb hsg hf
  have hM' : brM b κ l v (amp sg f) ≤
      C₇ / κ ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 6) := hM b
  have hW' : brW (2 * κ) l v (amp sg f) ≤ 2 * brKw l v (amp sg f) +
      C₇ / l * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 6) := hW
  rw [br_scale ht0] at hW'
  have hg : ∀ Y, IsHoleFamily Y (amp sg f Y) := amp_hole sg f hf
  have hk : 0 ≤ kinSum sg f := kinSum_nonneg sg f
  have hh : 0 ≤ holeSum sg f := holeSum_nonneg sg f
  have hkin := br_kin l v sg f
  have hkw := br_kw_nonneg l v (amp sg f)
  have hH5 : 0 ≤ holeSum sg f / (l : ℝ) ^ 5 := by positivity
  have hH6 : 0 ≤ holeSum sg f / (l : ℝ) ^ 6 := by positivity
  obtain ⟨q0, q1, q2, q3⟩ := br_small hC₇ hκ hδ ht1 (by linarith) (by linarith) (by linarith)
  -- the energy of the texture
  have hweak : brW (2 * κ) l v (amp sg f) ≤ κ * l * kinSum sg f + holeSum sg f / (l : ℝ) ^ 5 :=
    br_weak_arith hκ ht0 hk (by
      have := br_hops b l hb hl1 hbL v (amp sg f) hg 1 zero_le_one le_rfl
      have hF := br_free_nonneg l v (amp sg f)
      rw [sub_self, zero_mul, zero_mul, zero_mul, zero_mul, sub_zero, add_zero] at this
      linarith) hH5 hκl hCκ q1 q3 hW'
  have hV : brV κ l v (amp sg f) ≤ (1 + C₈ * δ) * brG b l v (amp sg f) + C₈ * δ * kinSum sg f +
      C' / (l : ℝ) ^ 5 * holeSum sg f := h8 L l v sg f hl8 hL8 hsg hf hweak
  have hV' : brV κ l v (amp sg f) ≤ (1 + C₈ * δ) * brG b l v (amp sg f) + C₈ * δ * kinSum sg f +
      C' * (holeSum sg f / (l : ℝ) ^ 5) := by
    refine hV.trans (le_of_eq ?_)
    ring
  -- the gradient energy
  have hF := br_free_nonneg l v (amp sg f)
  have hF1 : brF l v (amp sg f) ≤ brKi l v (amp sg f) := by
    have := br_hops b l hb hl1 hbL v (amp sg f) hg 1 zero_le_one le_rfl
    rw [sub_self, zero_mul, zero_mul, zero_mul, zero_mul, sub_zero, add_zero] at this
    exact this
  have hF0 : brF l v (amp sg f) - kap0 * brD b l v (amp sg f) + alpha3 * brG b l v (amp sg f) ≤
      brKi l v (amp sg f) := by
    have := br_hops b l hb hl1 hbL v (amp sg f) hg 0 le_rfl zero_le_one
    rw [sub_zero, one_mul, one_mul] at this
    exact this
  have hD := br_dip b l hb hl1 hbL v (amp sg f) hg
  have hp0 : 0 ≤ kap0 := by unfold kap0; norm_num
  have hp1 : kap0 ≤ 1.8821 := by unfold kap0; norm_num
  have ha0 : 0 ≤ alpha3 := by unfold alpha3; norm_num
  have ha1 : alpha3 ≤ 1 := by unfold alpha3; norm_num
  have hA : alpha3 * brG b l v (amp sg f) ≤ 92 * kinSum sg f :=
    br_grad_arith hp0 hp1 hF hk (by linarith) hF1 hD hF0
  have hE : brF l v (amp sg f) - (1 - δ) * kap0 * brD b l v (amp sg f) +
      (1 - δ) * (alpha3 * brG b l v (amp sg f)) ≤ brKi l v (amp sg f) := by
    have := br_hops b l hb hl1 hbL v (amp sg f) hg δ hδ.le hδ1
    rw [mul_assoc (1 - δ) alpha3] at this
    exact this
  refine ⟨v, fun w β₁ hw hw' hβ => ?_⟩
  obtain ⟨t1, t2⟩ := br_total b l hb hl1 hbL v δ κ w β₁ sg f hf
  refine ⟨t1, ?_⟩
  have hfin := br_final_arith hC₇ hC₈ hC' hδ hw hw' hβ ha0 ha1 ht0 (by positivity : 0 < C₇ / κ ^ 4) hk hkin hkw hH5 hH6
    q0 q1 q2 rfl hA hE (br_weak_mono κ l v (amp sg f) hg) hW' hM' hV'
  rw [t2]
  refine hfin.trans (le_of_eq ?_)
  ring

end HubbardTexture
