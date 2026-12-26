-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Hops
import Mathlib

/-!
# Defects near the pinned region and the localized energy (Sections 7.1 and 7.2)

`enF` is the Hubbard form with a diagonal pin `P`. It is split into the part `outF` outside the region `p`,
the part `inF` inside and the hops across the boundary.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Compare

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Forms

variable (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop)
  [DecidablePred p] (U : ℝ) (P : Conf V → ℝ)

/-- The pinned Hubbard form. -/
def enF (φ : Conf V → H) : ℝ := qf (hubMat s G U) φ + ∑ S, P S * ‖φ S‖ ^ 2

/-- Bonds without an end in the region. -/
def EOut (b : Bd V) : Prop := G.Adj b.1.1 b.1.2 ∧ ¬Touches p b

/-- Bonds with an end in the region. -/
def ETouch (b : Bd V) : Prop := G.Adj b.1.1 b.1.2 ∧ Touches p b

/-- Bonds with both ends in the region. -/
def EIn (b : Bd V) : Prop := G.Adj b.1.1 b.1.2 ∧ p b.1.1 ∧ p b.1.2

/-- Bonds across the boundary. -/
def ECross (b : Bd V) : Prop := G.Adj b.1.1 b.1.2 ∧ ¬(p b.1.1 ↔ p b.1.2)

instance : DecidablePred (EOut G p) := fun b => by unfold EOut; infer_instance
instance : DecidablePred (ETouch G p) := fun b => by unfold ETouch; infer_instance
instance : DecidablePred (EIn G p) := fun b => by unfold EIn; infer_instance
instance : DecidablePred (ECross G p) := fun b => by unfold ECross; infer_instance

/-- Energy outside the region. -/
def outF (φ : Conf V → H) : ℝ :=
  ∑ S, U / 2 * ((defects S : ℝ) - dp p S) * ‖φ S‖ ^ 2 - hopE s (EOut G p) φ

/-- Energy inside the region. -/
def inF (φ : Conf V → H) : ℝ := ∑ S, U / 2 * dp p S * ‖φ S‖ ^ 2 - hopE s (EIn G p) φ

lemma hopE_adj_split (φ : Conf V → H) : hopE s (fun b => G.Adj b.1.1 b.1.2) φ =
    hopE s (EOut G p) φ + hopE s (ETouch G p) φ := by
  have := hopE_split s (fun b => G.Adj b.1.1 b.1.2) (EOut G p) (ETouch G p) (fun _ => False) (fun b => by
    by_cases h1 : G.Adj b.1.1 b.1.2 <;> by_cases h2 : Touches p b <;> simp [EOut, ETouch, h1, h2]) φ
  rw [this]
  simp [hopE]

lemma hopE_touch_split (φ : Conf V → H) : hopE s (ETouch G p) φ =
    hopE s (EIn G p) φ + hopE s (ECross G p) φ := by
  have := hopE_split s (ETouch G p) (EIn G p) (ECross G p) (fun _ => False) (fun b => by
    by_cases h1 : G.Adj b.1.1 b.1.2 <;> by_cases h2 : p b.1.1 <;> by_cases h3 : p b.1.2 <;>
      simp [EIn, ETouch, ECross, Touches, h1, h2, h3]) φ
  rw [this]
  simp [hopE]

lemma enF_eq_touch (φ : Conf V → H) : enF s G U P φ = outF s G p U φ +
    ∑ S, (U / 2 * dp p S + P S) * ‖φ S‖ ^ 2 - hopE s (ETouch G p) φ := by
  unfold enF outF
  rw [qf_hubMat, hopE_adj_split s G p]
  have : ∑ S, U / 2 * (defects S : ℝ) * ‖φ S‖ ^ 2 + ∑ S, P S * ‖φ S‖ ^ 2 =
      ∑ S, U / 2 * ((defects S : ℝ) - dp p S) * ‖φ S‖ ^ 2 +
        ∑ S, (U / 2 * dp p S + P S) * ‖φ S‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  linarith

lemma enF_eq (φ : Conf V → H) : enF s G U P φ = outF s G p U φ + inF s G p U φ +
    ∑ S, P S * ‖φ S‖ ^ 2 - hopE s (ECross G p) φ := by
  rw [enF_eq_touch s G p, hopE_touch_split]
  unfold inF
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

end Forms

/-! ### Absolute sums over hops -/

/-- The hopping form is at most the absolute sum. -/
lemma hopE_le (s : SignRule (V × Fin 2)) (E : Bd V → Prop) [DecidablePred E] (φ : Conf V → H) :
    hopE s E φ ≤ ∑ b, ∑ S, if E b ∧ Ok b S then ‖φ (mv b S)‖ * ‖φ S‖ else 0 := by
  unfold hopE
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun S _ => ?_
  split_ifs
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |amp s b S| * |⟪φ (mv b S), φ S⟫_ℝ| ≤ 1 * (‖φ (mv b S)‖ * ‖φ S‖) :=
          mul_le_mul (abs_amp s b S) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · exact le_rfl

variable {s : SignRule (V × Fin 2)} {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → Prop}
  [DecidablePred p] {U : ℝ} {P : Conf V → ℝ}

/-- Mean number of defects in the region on configurations with at least two. -/
def qMass (p : V → Prop) [DecidablePred p] (φ : Conf V → H) : ℝ :=
  ∑ S, (if 2 ≤ dp p S then (dp p S : ℝ) else 0) * ‖φ S‖ ^ 2

omit [InnerProductSpace ℝ H] in
lemma qMass_nonneg (φ : Conf V → H) : 0 ≤ qMass p φ :=
  Finset.sum_nonneg fun S _ => mul_nonneg (by split_ifs <;> positivity) (by positivity)

omit [InnerProductSpace ℝ H] in
lemma qMass_mono {φ χ : Conf V → H} (h : ∀ S, ‖φ S‖ ≤ ‖χ S‖) : qMass p φ ≤ qMass p χ :=
  Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h S) 2) (by split_ifs <;> positivity)

omit [InnerProductSpace ℝ H] in
lemma sum_weight_le {κ' K' : ℝ} (w : Conf V → ℝ) (φ : Conf V → H)
    (h : ∀ S, w S ≤ κ' + K' * (if 2 ≤ dp p S then (dp p S : ℝ) else 0)) :
    ∑ S, w S * ‖φ S‖ ^ 2 ≤ κ' * nsq φ + K' * qMass p φ := by
  unfold nsq qMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  refine (mul_le_mul_of_nonneg_right (h S) (by positivity)).trans (le_of_eq (by ring))

/-- Hops with an end in the region between configurations not both of which have at most one defect. -/
lemma sum_pairs_le {Δ : ℕ} (hG : DegLe G Δ) {κ K N : ℝ} (hκ : 0 < κ) (hK : 1 / 2 ≤ K)
    (h4 : 1 ≤ 4 * κ * K) (E : Bd V → Prop) [DecidablePred E] (hEr : ∀ b, E b → E (rev b))
    (hE : ∀ b, E b → ETouch G p b) (hN : ((Finset.univ.filter E).card : ℝ) ≤ N) (φ : Conf V → H) :
    ∑ b, ∑ S, (if E b ∧ Ok b S then
        (if 2 ≤ dp p S ∨ 2 ≤ dp p (mv b S) then ‖φ (mv b S)‖ * ‖φ S‖ else 0) else 0) ≤
      2 * (κ * N * nsq φ + K * (4 * Δ) * qMass p φ) := by
  have hK0 : 0 ≤ K := by linarith
  have hw : ∀ b S, 0 ≤ wt p κ K b S := fun b S => by
    unfold wt; split_ifs <;> positivity
  refine (sum_hops_le E hEr (fun b hb => G.ne_of_adj (hE b hb).1) (fun S => ‖φ S‖) _ (wt p κ K)
    fun b S hb hS => ?_).trans ?_
  · split_ifs with h2
    · exact pair_le_wt hκ hK h4 (G.ne_of_adj (hE b hb).1) hS (hE b hb).2 h2 fun S => ‖φ S‖
    · exact add_nonneg (mul_nonneg (hw _ _) (by positivity)) (mul_nonneg (hw _ _) (by positivity))
  · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact sum_weight_le _ φ fun S => sum_wt_le hG hκ.le hK0 E (fun b hb => (hE b hb).1) hN S

lemma eTouch_rev (b : Bd V) (h : ETouch G p b) : ETouch G p (rev b) := ⟨h.1.symm, h.2.symm⟩

lemma eCross_rev (b : Bd V) (h : ECross G p b) : ECross G p (rev b) :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

lemma eCross_touch (b : Bd V) (h : ECross G p b) : ETouch G p b := by
  refine ⟨h.1, ?_⟩
  by_contra hc
  unfold Touches at hc
  have := h.2
  tauto

/-! ### At most one defect in the region -/

/-- Restriction to at most one defect in the region. -/
def loPart (p : V → Prop) [DecidablePred p] (φ : Conf V → H) (S : Conf V) : H :=
  if 2 ≤ dp p S then 0 else φ S

/-- Restriction to at least two defects in the region. -/
def hiPart (p : V → Prop) [DecidablePred p] (φ : Conf V → H) (S : Conf V) : H :=
  if 2 ≤ dp p S then φ S else 0

omit [InnerProductSpace ℝ H] in
lemma sum_lo_hi (w : Conf V → ℝ) (φ : Conf V → H) : ∑ S, w S * ‖φ S‖ ^ 2 =
    ∑ S, w S * ‖loPart p φ S‖ ^ 2 + ∑ S, w S * ‖hiPart p φ S‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold loPart hiPart
  split_ifs <;> simp

omit [InnerProductSpace ℝ H] in
lemma nsq_lo_hi (φ : Conf V → H) : nsq φ = nsq (loPart p φ) + nsq (hiPart p φ) := by
  simpa [nsq] using sum_lo_hi (p := p) (fun _ => 1) φ

omit [InnerProductSpace ℝ H] in
lemma sum_hi_dp (φ : Conf V → H) : ∑ S, (dp p S : ℝ) * ‖hiPart p φ S‖ ^ 2 = qMass p φ := by
  unfold qMass hiPart
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

omit [InnerProductSpace ℝ H] in
lemma two_mul_nsq_hi_le (φ : Conf V → H) : 2 * nsq (hiPart p φ) ≤ qMass p φ := by
  rw [← sum_hi_dp]
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  unfold hiPart
  split_ifs with h
  · have : (2 : ℝ) ≤ dp p S := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · simp

lemma outF_lo_hi (φ : Conf V → H) :
    outF s G p U φ = outF s G p U (loPart p φ) + outF s G p U (hiPart p φ) := by
  have h : hopE s (EOut G p) φ = hopE s (EOut G p) (loPart p φ) + hopE s (EOut G p) (hiPart p φ) := by
    unfold hopE
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hc : EOut G p b ∧ Ok b S
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
      have hd := dp_outside (G.ne_of_adj hc.1.1) hc.2 hc.1.2
      unfold loPart hiPart
      rw [hd]
      split_ifs <;> simp
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, add_zero]
  unfold outF
  rw [h, sum_lo_hi (p := p) (fun S => U / 2 * ((defects S : ℝ) - dp p S)) φ]
  ring

lemma hopE_touch_lo (φ : Conf V → H) : hopE s (ETouch G p) φ ≤ hopE s (ETouch G p) (loPart p φ) +
    ∑ b, ∑ S, (if ETouch G p b ∧ Ok b S then
        (if 2 ≤ dp p S ∨ 2 ≤ dp p (mv b S) then ‖φ (mv b S)‖ * ‖φ S‖ else 0) else 0) := by
  unfold hopE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hc : ETouch G p b ∧ Ok b S
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
    unfold loPart
    by_cases h1 : 2 ≤ dp p S ∨ 2 ≤ dp p (mv b S)
    · have h2 : ⟪(if 2 ≤ dp p (mv b S) then 0 else φ (mv b S) : H),
          (if 2 ≤ dp p S then 0 else φ S : H)⟫_ℝ = 0 := by
        rcases h1 with h1 | h1 <;> simp [h1]
      rw [h2, mul_zero, zero_add, ite_eq_left h1]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc |amp s b S| * |⟪φ (mv b S), φ S⟫_ℝ| ≤ 1 * (‖φ (mv b S)‖ * ‖φ S‖) :=
            mul_le_mul (abs_amp s b S) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [ite_eq_right h1, add_zero]
      push Not at h1
      rw [ite_eq_right (not_le.mpr h1.1), ite_eq_right (not_le.mpr h1.2)]
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, add_zero]

/-- The defect bound: two or more defects in the region have probability `O(n / U^2)`. -/
theorem defect_bound {Δ : ℕ} (hG : DegLe G Δ) (hU : 64 * ((Δ : ℝ) + 1) ≤ U) {Eo e : ℝ}
    (hP : ∀ S, |P S| ≤ dp p S) (hout : ∀ χ : Conf V → H, Eo * nsq χ ≤ outF s G p U χ)
    {φ : Conf V → H} (hn : nsq φ = 1) (hlo : e * nsq (loPart p φ) ≤ enF s G U P (loPart p φ))
    (hφ : enF s G U P φ = e) (he : e ≤ Eo + U / 2 + 1) :
    qMass p φ ≤ 2048 * ((Δ : ℝ) + 1) ^ 2 * (Finset.univ.filter p).card / U ^ 2 := by
  set D : ℝ := (Δ : ℝ) + 1 with hD
  set n : ℝ := ((Finset.univ.filter p).card : ℝ) with hndef
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hU0 : 0 < U := by linarith
  set q := qMass p φ with hq
  have hq0 : 0 ≤ q := qMass_nonneg φ
  set K : ℝ := U / (128 * D) with hK
  set κ : ℝ := 32 * D / U with hκ
  have hκ0 : 0 < κ := by positivity
  have hKhalf : 1 / 2 ≤ K := by
    rw [hK, le_div_iff₀ (by positivity)]; linarith
  have h4 : 4 * κ * K = 1 := by rw [hκ, hK]; field_simp; norm_num
  have h1 := sum_pairs_le (p := p) hG hκ0 hKhalf h4.ge (ETouch G p) eTouch_rev (fun _ h => h)
    (card_touches_le hG) φ
  have h2 := hopE_touch_lo (s := s) (G := G) (p := p) φ
  have e1 := enF_eq_touch s G p U P φ
  have e2 := enF_eq_touch s G p U P (loPart p φ)
  have e3 := outF_lo_hi (s := s) (G := G) (p := p) (U := U) φ
  have e4 := sum_lo_hi (p := p) (fun S => U / 2 * dp p S + P S) φ
  have e5 := nsq_lo_hi (p := p) φ
  have h3 := hout (hiPart p φ)
  have h5 : (U / 2 - 1) * q ≤ ∑ S, (U / 2 * dp p S + P S) * ‖hiPart p φ S‖ ^ 2 := by
    rw [hq, ← sum_hi_dp, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := neg_le_of_abs_le (hP S)
    linarith
  have h6 := two_mul_nsq_hi_le (p := p) φ
  have h7 := nsq_nonneg (hiPart p φ)
  rw [hn] at h1 e5
  have h8 : 2 * (κ * (4 * Δ * n) * 1 + K * (4 * Δ) * q) ≤ 256 * D ^ 2 * n / U + U / 16 * q := by
    have a1 : κ * (4 * Δ * n) ≤ 128 * D ^ 2 * n / U := by
      rw [hκ]
      calc 32 * D / U * (4 * Δ * n) ≤ 32 * D / U * (4 * D * n) := by gcongr; linarith
        _ = 128 * D ^ 2 * n / U := by ring
    have a2 : K * (4 * Δ) * q ≤ U / 32 * q := by
      refine mul_le_mul_of_nonneg_right ?_ hq0
      calc K * (4 * Δ) ≤ K * (4 * D) := by gcongr; linarith
        _ = U / 32 := by rw [hK]; field_simp; norm_num
    have a3 : 256 * D ^ 2 * n / U = 2 * (128 * D ^ 2 * n / U) := by ring
    rw [a3]; linarith
  -- collect
  have h9 : e * nsq (hiPart p φ) ≤ (Eo + U / 2 + 1) * nsq (hiPart p φ) :=
    mul_le_mul_of_nonneg_right he h7
  have h10 : (U / 2 - 1) * q ≤ (U / 2 + 1) * nsq (hiPart p φ) + (256 * D ^ 2 * n / U + U / 16 * q) := by
    have e6 : e = e * nsq (loPart p φ) + e * nsq (hiPart p φ) := by rw [← mul_add, ← e5, mul_one]
    have := h1.trans h8
    linarith
  have h11 : (U / 2 + 1) * nsq (hiPart p φ) ≤ (U / 2 + 1) * (q / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h12 : U / 8 * q ≤ 256 * D ^ 2 * n / U := by
    have : 0 ≤ (U / 16 - 3 / 2) * q := mul_nonneg (by linarith) hq0
    linarith
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hU0] at h12
  linarith

/-! ### Localization -/

omit [Fintype V] [DecidableEq V] in
lemma nsq_smul_add {κ : Type*} [Fintype κ] (f₁ f₂ : κ → ℝ) (hf : ∀ S, f₁ S ^ 2 + f₂ S ^ 2 = 1)
    (φ : κ → H) : nsq (fun S => f₁ S • φ S) + nsq (fun S => f₂ S • φ S) = nsq φ := by
  unfold nsq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [norm_smul, norm_smul, mul_pow, mul_pow, ← add_mul, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, hf, one_mul]

/-- Localization error of a two-term partition, as a sum over hops. -/
lemma enF_partition (f₁ f₂ : Conf V → ℝ) (hf : ∀ S, f₁ S ^ 2 + f₂ S ^ 2 = 1) (φ : Conf V → H) :
    enF s G U P (fun S => f₁ S • φ S) + enF s G U P (fun S => f₂ S • φ S) = enF s G U P φ +
      (1 / 2) * ∑ b : Bd V, ∑ S, if G.Adj b.1.1 b.1.2 ∧ Ok b S then amp s b S *
        (((f₁ (mv b S) - f₁ S) ^ 2 + (f₂ (mv b S) - f₂ S) ^ 2) * ⟪φ (mv b S), φ S⟫_ℝ) else 0 := by
  have h1 := ims_identity (hubMat s G U) (fun i : Fin 2 => if i = 0 then f₁ else f₂)
    (fun S => by simp [Fin.sum_univ_two, hf]) φ
  simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, mul_assoc] at h1
  rw [sum_hubMat s G U fun S' S =>
    ((f₁ S' - f₁ S) ^ 2 + (f₂ S' - f₂ S) ^ 2) * ⟪φ S', φ S⟫_ℝ] at h1
  have h2 : ∑ S, P S * ‖f₁ S • φ S‖ ^ 2 + ∑ S, P S * ‖f₂ S • φ S‖ ^ 2 = ∑ S, P S * ‖φ S‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linear_combination (P S * ‖φ S‖ ^ 2) * hf S
  unfold enF
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul,
    mul_zero, Finset.sum_const_zero, zero_sub] at h1
  linarith

/-- The localized vector has almost the bottom energy. `Z` contains every configuration with at most one
defect in the region whose multiplier changes under some hop. -/
theorem localized_energy {Δ : ℕ} (hG : DegLe G Δ) (hU : 2 ≤ U) {e c : ℝ} (hc : 0 ≤ c)
    (f₁ f₂ : Conf V → ℝ) (hf : ∀ S, f₁ S ^ 2 + f₂ S ^ 2 = 1) (Z : Conf V → Prop) [DecidablePred Z]
    (hchange : ∀ b S, G.Adj b.1.1 b.1.2 → Ok b S →
      (f₁ (mv b S) - f₁ S) ^ 2 + (f₂ (mv b S) - f₂ S) ^ 2 ≤ if Touches p b then c else 0)
    (hZ : ∀ b S, G.Adj b.1.1 b.1.2 → Ok b S → dp p S ≤ 1 → dp p (mv b S) ≤ 1 →
      (f₁ (mv b S) - f₁ S) ^ 2 + (f₂ (mv b S) - f₂ S) ^ 2 ≠ 0 →
      Z S ∧ Z (mv b S) ∧ Heavy p b S ∧ Heavy p (rev b) (mv b S))
    {φ : Conf V → H} (hφ : enF s G U P φ = e * nsq φ)
    (h₂ : e * nsq (fun S => f₂ S • φ S) ≤ enF s G U P (fun S => f₂ S • φ S)) :
    enF s G U P (fun S => f₁ S • φ S) ≤ e * nsq (fun S => f₁ S • φ S) +
      4 * Δ * c * ((Finset.univ.filter p).card / U * nsq φ + U / 4 * qMass p φ +
        ∑ S, (if dp p S ≤ 1 ∧ Z S then 1 else 0) * ‖φ S‖ ^ 2) := by
  have hU0 : 0 < U := by linarith
  set d : Bd V → Conf V → ℝ := fun b S =>
    (f₁ (mv b S) - f₁ S) ^ 2 + (f₂ (mv b S) - f₂ S) ^ 2 with hd
  have hd0 : ∀ b S, 0 ≤ d b S := fun b S => by positivity
  let zw : Bd V → Conf V → ℝ := fun b S => if Heavy p b S ∧ dp p S ≤ 1 ∧ Z S then 1 else 0
  have hzw : ∀ b S, 0 ≤ zw b S := fun b S => by simp only [zw]; split_ifs <;> norm_num
  let w : Bd V → Conf V → ℝ := fun b S => c * (wt p (1 / U) (U / 4) b S + zw b S)
  have hwt : ∀ b S, 0 ≤ wt p (1 / U) (U / 4) b S := fun b S => by unfold wt; split_ifs <;> positivity
  have hw : ∀ b S, 0 ≤ w b S := fun b S => mul_nonneg hc (add_nonneg (hwt b S) (hzw b S))
  have hpart := enF_partition (s := s) (G := G) (U := U) (P := P) f₁ f₂ hf φ
  have hn := nsq_smul_add f₁ f₂ hf φ
  have key : ∑ b : Bd V, ∑ S, (if G.Adj b.1.1 b.1.2 ∧ Ok b S then amp s b S *
        (d b S * ⟪φ (mv b S), φ S⟫_ℝ) else 0) ≤
      2 * ∑ S, (∑ b, if ETouch G p b ∧ Ok b S then w b S else 0) * ‖φ S‖ ^ 2 := by
    have h1 := sum_hops_le (ETouch G p) eTouch_rev (fun b hb => G.ne_of_adj hb.1) (fun S => ‖φ S‖)
      (fun b S => d b S * (‖φ (mv b S)‖ * ‖φ S‖)) w fun b S hb hS => by
        have hne := G.ne_of_adj hb.1
        have hdc : d b S ≤ c := by
          have := hchange b S hb.1 hS
          rwa [ite_eq_left hb.2] at this
        have hr : 0 ≤ w b S * ‖φ S‖ ^ 2 + w (rev b) (mv b S) * ‖φ (mv b S)‖ ^ 2 :=
          add_nonneg (mul_nonneg (hw _ _) (by positivity)) (mul_nonneg (hw _ _) (by positivity))
        have h0 : 0 ≤ ‖φ (mv b S)‖ * ‖φ S‖ := by positivity
        by_cases h2 : 2 ≤ dp p S ∨ 2 ≤ dp p (mv b S)
        · have h3 := pair_le_wt (p := p) (κ := 1 / U) (K := U / 4) (by positivity) (by linarith)
            (by field_simp; exact le_rfl) hne hS hb.2 h2 fun S => ‖φ S‖
          refine (mul_le_mul hdc h3 h0 hc).trans ?_
          have m1 : 0 ≤ c * zw b S * ‖φ S‖ ^ 2 := mul_nonneg (mul_nonneg hc (hzw _ _)) (by positivity)
          have m2 : 0 ≤ c * zw (rev b) (mv b S) * ‖φ (mv b S)‖ ^ 2 :=
            mul_nonneg (mul_nonneg hc (hzw _ _)) (by positivity)
          simp only [w]
          nlinarith
        · push Not at h2
          by_cases h3 : d b S = 0
          · simp only [h3, zero_mul]; exact hr
          · obtain ⟨z1, z2, z3, z4⟩ := hZ b S hb.1 hS (by omega) (by omega) h3
            have e1 : zw b S = 1 := ite_eq_left ⟨z3, by omega, z1⟩
            have e2 : zw (rev b) (mv b S) = 1 := ite_eq_left ⟨z4, by omega, z2⟩
            have h4 : ‖φ (mv b S)‖ * ‖φ S‖ ≤ ‖φ S‖ ^ 2 + ‖φ (mv b S)‖ ^ 2 := by
              nlinarith [sq_nonneg (‖φ S‖ - ‖φ (mv b S)‖), sq_nonneg (‖φ S‖), sq_nonneg (‖φ (mv b S)‖)]
            refine (mul_le_mul hdc h4 h0 hc).trans ?_
            have m1 : 0 ≤ c * wt p (1 / U) (U / 4) b S * ‖φ S‖ ^ 2 :=
              mul_nonneg (mul_nonneg hc (hwt _ _)) (by positivity)
            have m2 : 0 ≤ c * wt p (1 / U) (U / 4) (rev b) (mv b S) * ‖φ (mv b S)‖ ^ 2 :=
              mul_nonneg (mul_nonneg hc (hwt _ _)) (by positivity)
            simp only [w, e1, e2]
            nlinarith
    refine le_trans (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun S _ => ?_) h1
    by_cases h2 : G.Adj b.1.1 b.1.2 ∧ Ok b S
    · rw [ite_eq_left h2]
      by_cases h3 : Touches p b
      · rw [ite_eq_left ⟨⟨h2.1, h3⟩, h2.2⟩]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hd0 b S)]
        calc |amp s b S| * (d b S * |⟪φ (mv b S), φ S⟫_ℝ|) ≤ 1 * (d b S * (‖φ (mv b S)‖ * ‖φ S‖)) :=
              mul_le_mul (abs_amp s b S) (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hd0 b S))
                (mul_nonneg (hd0 b S) (abs_nonneg _)) zero_le_one
          _ = _ := one_mul _
      · have h4 : d b S = 0 := by
          have := hchange b S h2.1 h2.2
          rw [ite_eq_right h3] at this
          exact le_antisymm this (hd0 b S)
        rw [h4, ite_eq_right fun h => h3 h.1.2]
        simp
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 ⟨h.1.1, h.2⟩]
  have hsum : ∑ S, (∑ b, if ETouch G p b ∧ Ok b S then w b S else 0) * ‖φ S‖ ^ 2 ≤
      4 * Δ * c * ((Finset.univ.filter p).card / U * nsq φ + U / 4 * qMass p φ +
        ∑ S, (if dp p S ≤ 1 ∧ Z S then 1 else 0) * ‖φ S‖ ^ 2) := by
    unfold nsq qMass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have h1 := sum_wt_le (p := p) hG (κ := 1 / U) (K := U / 4) (by positivity) (by positivity)
      (ETouch G p) (fun b hb => hb.1) (card_touches_le hG) S
    have h2 : (∑ b, if ETouch G p b ∧ Ok b S then zw b S else 0) ≤
        4 * Δ * if dp p S ≤ 1 ∧ Z S then 1 else 0 := by
      by_cases hz : dp p S ≤ 1 ∧ Z S
      · have h3 : (∑ b, if ETouch G p b ∧ Ok b S then zw b S else 0) ≤
            ∑ b : Bd V, if G.Adj b.1.1 b.1.2 ∧ Heavy p b S then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases c1 : ETouch G p b ∧ Ok b S
          · rw [ite_eq_left c1]
            simp only [zw]
            by_cases c2 : Heavy p b S
            · rw [ite_eq_left ⟨c2, hz⟩, ite_eq_left ⟨c1.1.1, c2⟩]
            · rw [ite_eq_right fun h => c2 h.1, ite_eq_right fun h => c2 h.2]
          · rw [ite_eq_right c1]; split_ifs <;> norm_num
        refine h3.trans ?_
        rw [Finset.sum_boole, ite_eq_left hz]
        refine (card_heavy_le (p := p) hG S).trans ?_
        have : (dp p S : ℝ) ≤ 1 := by exact_mod_cast hz.1
        gcongr
      · rw [ite_eq_right hz, mul_zero]
        refine le_of_eq (Finset.sum_eq_zero fun b _ => ?_)
        have : zw b S = 0 := ite_eq_right fun h => hz h.2
        rw [this, ite_self]
    have h3 : (∑ b, if ETouch G p b ∧ Ok b S then w b S else 0) =
        c * ((∑ b, if ETouch G p b ∧ Ok b S then wt p (1 / U) (U / 4) b S else 0) +
          ∑ b, if ETouch G p b ∧ Ok b S then zw b S else 0) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp [w]
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc
    refine (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ ‖φ S‖ ^ 2)).trans (le_of_eq ?_)
    ring
  have h3 : e * nsq φ = e * nsq (fun S => f₁ S • φ S) + e * nsq (fun S => f₂ S • φ S) := by
    rw [← hn]; ring
  simp only [hd] at key
  linarith

/-- Hops across the boundary cost little when every configuration of the vector has a defect away from
the boundary. -/
lemma cross_le {Δ : ℕ} (hG : DegLe G Δ) {κ K : ℝ} (hκ : 0 < κ) (hK : 1 / 2 ≤ K) (h4 : 1 ≤ 4 * κ * K)
    {χ : Conf V → H} (hχ : ∀ b S, ECross G p b → Ok b S → χ S ≠ 0 → χ (mv b S) ≠ 0 →
      2 ≤ dp p S ∨ 2 ≤ dp p (mv b S)) :
    hopE s (ECross G p) χ ≤ 2 * (κ * (2 * cutSize G p) * nsq χ + K * (4 * Δ) * qMass p χ) := by
  refine (hopE_le s _ χ).trans (le_trans (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun S _ => ?_)
    (sum_pairs_le (p := p) hG hκ hK h4 (ECross G p) eCross_rev eCross_touch card_cross_le χ))
  by_cases hc : ECross G p b ∧ Ok b S
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases h1 : χ S = 0
    · simp [h1]
    by_cases h2 : χ (mv b S) = 0
    · simp [h2]
    rw [ite_eq_left (hχ b S hc.1 hc.2 h1 h2)]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- The energy inside the region from the total energy. -/
lemma inF_le {Eo : ℝ} (hout : ∀ χ : Conf V → H, Eo * nsq χ ≤ outF s G p U χ) {l : ℝ} (hl : 0 ≤ l)
    (hP : ∀ S, -(l * dp p S) ≤ P S) (χ : Conf V → H) :
    inF s G p U χ ≤ enF s G U P χ - Eo * nsq χ + l * (nsq χ + qMass p χ) +
      hopE s (ECross G p) χ := by
  have h1 := enF_eq s G p U P χ
  have h2 := hout χ
  have h3 : -(l * (nsq χ + qMass p χ)) ≤ ∑ S, P S * ‖χ S‖ ^ 2 := by
    unfold nsq qMass
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have h4 : (dp p S : ℝ) ≤ 1 + if 2 ≤ dp p S then (dp p S : ℝ) else 0 := by
      split_ifs with h
      · linarith
      · have : dp p S ≤ 1 := by omega
        rw [add_zero]; exact_mod_cast this
    have h5 := mul_le_mul_of_nonneg_right (hP S) (by positivity : 0 ≤ ‖χ S‖ ^ 2)
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hl)
      (by positivity : 0 ≤ ‖χ S‖ ^ 2)
    linarith
  linarith

end HubbardCoexistence.Phys.Pin
