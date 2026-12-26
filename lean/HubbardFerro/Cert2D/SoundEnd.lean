-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.SoundCol
public import HubbardFerro.Cert2D.Tail

/-! # An accepted interval of `|K|²` gives the claim for every `K` in it -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set Cert
open scoped ENNReal

/-- The interval of `k`. -/
structure Ctx0 (K : Mom 2) (tn k₁ k₂ : ℕ) (l : ℝ) : Prop where
  hK : 0 < ‖K‖
  hθ : theta1 = (tn : ℝ) / 1000
  k0 : 0 < k₁
  k12 : k₁ < k₂
  l0 : 0 ≤ l
  l1 : l ≤ 1
  hk : ‖K‖ ^ 2 = (1 - l) * ((k₁ : ℝ) / oR) + l * ((k₂ : ℝ) / oR)

section

variable {K : Mom 2} {tn k₁ k₂ R : ℕ} {l : ℝ}

/-- The columns from `a₀` on. -/
theorem columns_spec (h : Ctx0 K tn k₁ k₂ l) {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} :
    ∀ (cols : List Col) (a₀ p₀ p₁ p₂ q₀ q₁ q₂ : ℕ), columns tn k₁ k₂ R f cols a₀ p₀ p₁ p₂ q₀ q₁ q₂ = true →
      ∃ x₀ x₁ x₂ y₀ y₁ y₂ : ℕ, restI K ((a₀ : ℝ) / oR) + ENNReal.ofReal (bern l y₀ y₁ y₂ / 2 ^ 128) ≤
        ENNReal.ofReal (bern l x₀ x₁ x₂ / 2 ^ 128) + restI K ((R : ℝ) / oR) ∧
        f (p₀ + x₀) (p₁ + x₁) (p₂ + x₂) (q₀ + y₀) (q₁ + y₁) (q₂ + y₂) = true := by
  intro cols
  induction cols with
  | nil =>
    intro a₀ p₀ p₁ p₂ q₀ q₁ q₂ hc
    unfold columns at hc
    rw [Bool.and_eq_true, Nat.beq_eq] at hc
    refine ⟨0, 0, 0, 0, 0, 0, ?_, hc.2⟩
    rw [bern_zero, add_zero, zero_add, hc.1]
  | cons C rest ih =>
    intro a₀ p₀ p₁ p₂ q₀ q₁ q₂ hc
    unfold columns at hc
    rcases hb : (Nat.blt a₀ C.a₁ && ((Nat.ble C.a₁ 4294967296 || Nat.ble 4294967296 a₀) && edgeOK k₁ k₂ a₀ C.a₁ C.lo C.hi)) with _ | _
    · rw [hb, Bool.cond_false] at hc; exact absurd hc Bool.false_ne_true
    · rw [hb, Bool.cond_true] at hc
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.ble_eq] at hb
      obtain ⟨c1, c2, c3⟩ := hb
      have hC : Ctx K tn k₁ k₂ a₀ C.a₁ l := ⟨h.hK, h.hθ, h.k0, h.k12, h.l0, h.l1, h.hk, c1, c2⟩
      obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, e1, e2⟩ := column_spec hC c3 hc
      obtain ⟨x'₀, x'₁, x'₂, y'₀, y'₁, y'₂, e3, e4⟩ := ih _ _ _ _ _ _ _ e2
      refine ⟨x₀ + x'₀, x₁ + x'₁, x₂ + x'₂, y₀ + y'₀, y₁ + y'₁, y₂ + y'₂, ?_, ?_⟩
      · have hs := restI_step K (nat_div_lt c1) (c2.imp div_le_one_nat one_le_div_nat)
        rw [hs, bern_ofReal_add h.l0 h.l1, bern_ofReal_add h.l0 h.l1]
        calc _ = (colI K ((a₀ : ℝ) / oR) ((C.a₁ : ℝ) / oR) + ENNReal.ofReal (bern l y₀ y₁ y₂ / 2 ^ 128)) +
              (restI K ((C.a₁ : ℝ) / oR) + ENNReal.ofReal (bern l y'₀ y'₁ y'₂ / 2 ^ 128)) := by rw [add_add_add_comm]
          _ ≤ _ := add_le_add e1 e3
          _ = _ := by rw [add_assoc]
      · simpa only [Nat.add_assoc] using e4

/-- The tail in the units of the certificate. -/
theorem tailN_spec (h : Ctx0 K tn k₁ k₂ l) (hR : 4294967296 < R) (ht : tailN tn k₂ R < 2 ^ 600) :
    farI K ((R : ℝ) / oR) ≤ ENNReal.ofReal ((tailN tn k₂ R : ℝ) / 2 ^ 128) := by
  have ho := oR_pos
  obtain ⟨w, hw⟩ : ∃ w, w = 2 ^ 96 / R ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = k₂ + 8 * k₂ * w * (4294967296 + w) / 2 ^ 64 + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (2000 - tn) * (2 * R) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 4000 * 4294967296 + tn * N := ⟨_, rfl⟩
  have e : tailN tn k₂ R = if E < D then
      126 * tn ^ 2 * k₂ ^ 2 * (4294967296 + w) ^ 2 * 2 ^ 128 / (10000 * (D - E) * R ^ 3) + 1 else 2 ^ 600 := by
    unfold tailN; rw [bif_blt]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq, ndiv]
    rw [hE, hD, hN, hw]
  rw [e] at ht ⊢
  split_ifs at ht ⊢ with hc
  swap
  · exact absurd ht (lt_irrefl _)
  clear ht e
  have hRr : oR < R := by rw [← oR_cast]; exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := ho.trans hRr
  obtain ⟨r, hr⟩ : ∃ r, r = (R : ℝ) / oR := ⟨_, rfl⟩
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ ho]; linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨W, hW⟩ : ∃ W, W = (w : ℝ) / oR := ⟨_, rfl⟩
  have hWr : 1 / r ^ 2 ≤ W := by
    have h1 := div_le_succ (2 ^ 96) (R ^ 2)
    rw [← hw] at h1
    rw [hW, le_div_iff₀ ho]
    refine le_trans (le_of_eq ?_) h1
    rw [hr]; push_cast
    rw [show (79228162514264337593543950336 : ℝ) = oR ^ 3 by norm_num [oR]]; field_simp
  have hW0 : 0 ≤ W := le_trans (by positivity) hWr
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (k₂ : ℝ) / oR := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hkκ : ‖K‖ ^ 2 ≤ κ := by
    have h1 := nat_div_le h.k12.le
    have l0 := h.l0
    have l1 := h.l1
    rw [h.hk, hκ]; nlinarith
  have hk0 : 0 ≤ ‖K‖ ^ 2 := by positivity
  have hθ0 : 0 ≤ theta1 := by norm_num [theta1]
  have hθ2 : theta1 ≤ 2 := by norm_num [theta1]
  have htn : tn ≤ 2000 := by
    have h1 := h.hθ
    have : (tn : ℝ) ≤ 2000 := by
      have h2 : (tn : ℝ) = theta1 * 1000 := by rw [h1]; field_simp
      rw [h2]; linarith
    exact_mod_cast this
  -- the number `N`
  have hNr : κ + 8 * κ * W * (1 + W) ≤ (N : ℝ) / oR := by
    have h1 := div_le_succ (8 * k₂ * w * (4294967296 + w)) (2 ^ 64)
    rw [le_div_iff₀ ho, hN]
    push_cast at h1 ⊢
    have e1 : (κ + 8 * κ * W * (1 + W)) * oR = (k₂ : ℝ) + 8 * k₂ * w * (4294967296 + w) / 18446744073709551616 := by
      rw [hκ, hW, show (18446744073709551616 : ℝ) = oR ^ 2 by norm_num [oR], show (4294967296 : ℝ) = oR by norm_num [oR]]
      field_simp
    rw [e1]; linarith
  -- the denominator
  have hDE : ((D - E : ℕ) : ℝ) / (1000 * oR) ≤ tailD (‖K‖ ^ 2) r := by
    rw [Nat.cast_sub hc.le, hD, hE]
    push_cast [Nat.cast_sub htn]
    have e1 : ((2000 - (tn : ℝ)) * (2 * R) - (17179869184000 + tn * N)) / (1000 * oR) =
        (2 - theta1) * (2 * r) - 4 - theta1 * ((N : ℝ) / oR) := by
      rw [h.hθ, hr, show (17179869184000 : ℝ) = 4000 * oR by norm_num [oR]]; field_simp; ring
    rw [e1]; unfold tailD
    have h2 : ‖K‖ ^ 2 + 8 * ‖K‖ ^ 2 * (1 / r ^ 2) * (1 + 1 / r ^ 2) ≤ κ + 8 * κ * W * (1 + W) := by gcongr
    have h3 := mul_le_mul_of_nonneg_left (h2.trans hNr) hθ0
    linarith
  have hDE0 : (0 : ℝ) < ((D - E : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hc
  have hT0 : 0 < tailD (‖K‖ ^ 2) r := lt_of_lt_of_le (by positivity) hDE
  rw [← hr]
  refine (tail_bound K hr1 hT0).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (div_le_succ _ _)
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  calc 4 * Real.pi * theta1 ^ 2 * (‖K‖ ^ 2) ^ 2 * (1 + 1 / r ^ 2) ^ 2 / (tailD (‖K‖ ^ 2) r * r ^ 3) * 2 ^ 128
      ≤ 4 * 3.15 * theta1 ^ 2 * κ ^ 2 * (1 + W) ^ 2 / (((D - E : ℕ) : ℝ) / (1000 * oR) * r ^ 3) * 2 ^ 128 := by gcongr
    _ = _ := by
      rw [h.hθ, hκ, hW, hr]; push_cast
      rw [show (2 : ℝ) ^ 128 = oR ^ 4 by norm_num [oR], show (4294967296 : ℝ) = oR by norm_num [oR],
        show (340282366920938463463374607431768211456 : ℝ) = oR ^ 4 by norm_num [oR]]
      have := hDE0.ne'
      field_simp
      ring

theorem goalN_spec (k : ℕ) :
    (goalN k : ℝ) / 2 ^ 128 ≤ 2 * Real.pi - Real.pi / 100 * min ((k : ℝ) / oR) 4 := by
  have ho := oR_pos
  obtain ⟨m, hm⟩ : ∃ m, m = min k 17179869184 := ⟨_, rfl⟩
  have hm1 : m ≤ 858993459200 := by omega
  have e : goalN k = 314159265358979323846 * (858993459200 - m) * 2 ^ 96 / 10000000000000000000000 := by
    unfold goalN; rw [bif_ble]; simp only [Nat.mul_eq, Nat.sub_eq, Nat.pow_eq, ndiv]
    have : (if k ≤ 17179869184 then k else 17179869184) = m := by
      rw [hm]; split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (by omega)).symm
    rw [this]
  have hmr : min ((k : ℝ) / oR) 4 = (m : ℝ) / oR := by
    rw [hm]; push_cast
    rw [show (4 : ℝ) = 17179869184 / oR by norm_num [oR]]
    rcases le_total (k : ℝ) 17179869184 with h | h
    · rw [min_eq_left h, min_eq_left (by gcongr)]
    · rw [min_eq_right h, min_eq_right (by gcongr)]
  have hf := floor_le (314159265358979323846 * (858993459200 - m) * 2 ^ 96) 10000000000000000000000
  rw [e, hmr, div_le_iff₀ (by positivity)]
  refine hf.trans ?_
  push_cast [Nat.cast_sub hm1]
  have hpi := Real.pi_gt_d20
  have hmr2 : (m : ℝ) ≤ 858993459200 := by exact_mod_cast hm1
  have e2 : (2 * Real.pi - Real.pi / 100 * ((m : ℝ) / oR)) * 2 ^ 128 =
      Real.pi * ((858993459200 - (m : ℝ)) * 79228162514264337593543950336 / 100) := by
    unfold oR; ring
  rw [e2]
  calc _ = 3.14159265358979323846 * ((858993459200 - (m : ℝ)) * 79228162514264337593543950336 / 100) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpi.le (by
        have : 0 ≤ 858993459200 - (m : ℝ) := by linarith
        positivity)

/-- **An accepted interval.** -/
theorem interval_spec {cols : List Col} (h : intervalOK tn k₁ k₂ R cols = true) (hθ : theta1 = (tn : ℝ) / 1000) {K : Mom 2}
    (hK : 0 < ‖K‖) (h₁ : (k₁ : ℝ) / oR ≤ ‖K‖ ^ 2) (h₂ : ‖K‖ ^ 2 ≤ (k₂ : ℝ) / oR) :
    Integrable (beta0 theta1 K) ∧ 0.020 * min 1 (4 / ‖K‖ ^ 2) ≤ Hfun theta1 K := by
  have ho := oR_pos
  unfold intervalOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨c1, c2, c3, c4, -, hc⟩ := h
  -- the ratio
  have hk12 := nat_div_lt c2
  obtain ⟨l, hl⟩ : ∃ l, l = (‖K‖ ^ 2 - (k₁ : ℝ) / oR) / ((k₂ : ℝ) / oR - (k₁ : ℝ) / oR) := ⟨_, rfl⟩
  have hd : 0 < (k₂ : ℝ) / oR - (k₁ : ℝ) / oR := by linarith
  have hC : Ctx0 K tn k₁ k₂ l := by
    refine ⟨hK, hθ, c1, c2, ?_, ?_, ?_⟩
    · rw [hl]; exact div_nonneg (by linarith) hd.le
    · rw [hl, div_le_one hd]; linarith
    · have : l * ((k₂ : ℝ) / oR - (k₁ : ℝ) / oR) = ‖K‖ ^ 2 - (k₁ : ℝ) / oR := by rw [hl, div_mul_cancel₀ _ hd.ne']
      linarith
  have l0 := hC.l0
  have l1 := hC.l1
  obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, e1, e2⟩ := columns_spec hC cols 0 0 0 0 0 0 0 hc
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.zero_add] at e2
  obtain ⟨dt, d0, d1, d2⟩ := e2
  have dt' : tailN tn k₂ R < 2 ^ 600 := Nat.blt_eq.mp dt
  simp only [Nat.add_eq, Nat.mul_eq] at d0 d1 d2
  refine H_of_restI K hK ?_
  have hz : ((0 : ℕ) : ℝ) / oR = 0 := by simp
  rw [hz] at e1
  have hrest : restI K ((R : ℝ) / oR) = farI K ((R : ℝ) / oR) := by
    unfold restI; rw [ite_eq_right (not_lt.mpr (one_le_div_nat c4.le))]
  have g1 := goalN_spec k₁
  have g2 := goalN_spec k₂
  have gt := tailN_spec hC c4 dt'
  rw [hrest] at e1
  have e3 := e1.trans (add_le_add le_rfl gt)
  generalize tailN tn k₂ R = t at *
  generalize goalN k₁ = G₁ at *
  generalize goalN k₂ = G₂ at *
  have b1 : 0 ≤ bern l x₀ x₁ x₂ := bern_nonneg l0 l1 (by positivity) (by positivity) (by positivity)
  have b2 : 0 ≤ bern l y₀ y₁ y₂ := bern_nonneg l0 l1 (by positivity) (by positivity) (by positivity)
  have b3 : 0 ≤ mix l (G₁ : ℝ) (G₂ : ℝ) := mix_nonneg l0 l1 (by positivity) (by positivity)
  have b4 : bern l x₀ x₁ x₂ + t ≤ bern l y₀ y₁ y₂ + mix l (G₁ : ℝ) (G₂ : ℝ) := by
    have d0' : (x₀ : ℝ) + t ≤ y₀ + G₁ := by exact_mod_cast d0
    have d1' : (x₁ : ℝ) + 2 * t ≤ y₁ + (G₁ + G₂) := by exact_mod_cast d1
    have d2' : (x₂ : ℝ) + t ≤ y₂ + G₂ := by exact_mod_cast d2
    have := bern_mono l0 l1 d0' d1' d2'
    have f1 : bern l ((x₀ : ℝ) + t) (x₁ + 2 * t) (x₂ + t) = bern l x₀ x₁ x₂ + t := by unfold bern; ring
    have f2 : bern l ((y₀ : ℝ) + G₁) (y₁ + (G₁ + G₂)) (y₂ + G₂) = bern l y₀ y₁ y₂ + mix l (G₁ : ℝ) (G₂ : ℝ) := by
      unfold bern mix; ring
    rwa [f1, f2] at this
  have e4 : restI K 0 + ENNReal.ofReal (bern l y₀ y₁ y₂ / 2 ^ 128) ≤
      ENNReal.ofReal (mix l (G₁ : ℝ) (G₂ : ℝ) / 2 ^ 128) + ENNReal.ofReal (bern l y₀ y₁ y₂ / 2 ^ 128) := by
    refine e3.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e5 := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 e4
  refine e5.trans (ENNReal.ofReal_le_ofReal ?_)
  have g3 := mix_mono l0 l1 g1 g2
  have hmin : min (‖K‖ ^ 2) 4 ≤ mix l (min ((k₁ : ℝ) / oR) 4) (min ((k₂ : ℝ) / oR) 4) := by
    have h4 : ((17179869184 : ℕ) : ℝ) / oR = 4 := by norm_num [oR]
    rcases c3 with c3 | c3
    · have f2 := nat_div_le c3
      rw [h4] at f2
      rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith), hC.hk]; exact le_rfl
    · have f2 := nat_div_le c3
      rw [h4] at f2
      rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]
      unfold mix; linarith
  have hpi := Real.pi_pos
  have f3 : mix l ((G₁ : ℝ) / 2 ^ 128) ((G₂ : ℝ) / 2 ^ 128) = mix l (G₁ : ℝ) (G₂ : ℝ) / 2 ^ 128 := by unfold mix; ring
  rw [f3] at g3
  refine g3.trans ?_
  have f4 : mix l (2 * Real.pi - Real.pi / 100 * min ((k₁ : ℝ) / oR) 4) (2 * Real.pi - Real.pi / 100 * min ((k₂ : ℝ) / oR) 4) =
      2 * Real.pi - Real.pi / 100 * mix l (min ((k₁ : ℝ) / oR) 4) (min ((k₂ : ℝ) / oR) 4) := by unfold mix; ring
  rw [f4]
  have := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ Real.pi / 100)
  linarith

/-- **An accepted chain.** -/
theorem chain_spec {a b : ℕ} (hθ : theta1 = (tn : ℝ) / 1000) (h : Chain tn a b) : ∀ K : Mom 2, 0 < ‖K‖ →
    (a : ℝ) / oR ≤ ‖K‖ ^ 2 → ‖K‖ ^ 2 < (b : ℝ) / oR →
    Integrable (beta0 theta1 K) ∧ 0.020 * min 1 (4 / ‖K‖ ^ 2) ≤ Hfun theta1 K := by
  induction h with
  | refl => intro K _ h1 h2; linarith
  | step _ h' ih =>
    rename_i b c R cols _
    intro K hK h1 h2
    rcases lt_or_ge (‖K‖ ^ 2) ((b : ℝ) / oR) with h3 | h3
    · exact ih K hK h1 h3
    · exact interval_spec h' hθ hK h3 h2.le

end

end HubbardFerro.Cert2D
