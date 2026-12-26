-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SoundColumn

/-! # The lower end of a column, and the sum over the columns -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set Cert
open scoped ENNReal

/-- The zone along `|p| + |p + K| = |K|`. -/
theorem lower_zone_spec {κ l : ℝ} {κ₁ κ₂ m₀ m₁ n s c : ℕ} (hκ : Mix κ κ₁ κ₂ l) (h12 : κ₁ < κ₂) (hm : m₀ < m₁)
    {G : ℕ → ℕ → ℕ → ℕ → ℕ} {sq₁ sq₂ : ℕ} (hn : Nat.beq n 0 = false)
    (hG : ∀ n₀ n₁ v₀ v₁, NodeP n₀ v₀ → NodeP n₁ v₁ → G n₀ n₁ v₀ v₁ < big → ∀ z ∈ cellS m₀ m₁ n₀ n₁,
      phi z.1 z.2 (κ ^ 2) ≤ G n₀ n₁ v₀ v₁ / (4000 * oR ^ 3))
    (h₁ : lower κ₁ κ₂ true m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s c sq₁ G < big)
    (h₂ : lower κ₁ κ₂ false m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s c sq₂ G < big) :
    ∫⁻ z in colS κ m₀ m₁ ∩ {z | z.2 < rr (nr c)}, phiE κ z
      ≤ mixW l (lower κ₁ κ₂ true m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s c sq₁ G)
        (lower κ₁ κ₂ false m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s c sq₂ G) := by
  have hc : (nodeW (hd s) && (Nat.ble (nr (hd s)) (Nat.sub κ₁ m₁) && (Nat.ble (nr c) (Nat.sub κ₂ m₀) &&
      Nat.ble m₀ κ₂))) = true := by
    unfold lower at h₁; rw [hn, Bool.cond_false] at h₁; exact (cond_big h₁).1
  have eu : ∀ (e : Bool) (sq : ℕ), lower κ₁ κ₂ e m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s c sq G
      = zone G (κ₂ - m₀) n (hd s) (tl s) * ((m₁ * m₁ - m₀ * m₀) * (2 * (κ₂ - m₀))
          * (meanH m₀ m₁ + (bif e then 256 * (κ₂ - κ₁) else 0))) / 32 + 1 := by
    intro e sq; unfold lower; rw [hn, Bool.cond_false, hc, Bool.cond_true]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, ndiv]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at hc
  obtain ⟨hd1, hle, hle2, hle3⟩ := hc
  rcases Nat.eq_or_lt_of_le hle3 with h3 | h3
  · -- the zone is empty
    have : colS κ m₀ m₁ ∩ {z | z.2 < rr (nr c)} = ∅ := by
      ext z; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hz, h1⟩
      have h2 := (dSet_sqrt hκ.pos hz.1).2.1
      have h4 : nr c = 0 := by
        have : Nat.sub κ₂ m₀ = 0 := by rw [h3]; exact Nat.sub_self κ₂
        rw [this] at hle2; exact Nat.le_zero.mp hle2
      rw [h4] at h1
      have : rr 0 = 0 := by unfold rr; simp
      linarith
    rw [this, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
  have hZb : zone G (κ₂ - m₀) n (hd s) (tl s) < big := by
    rw [eu] at h₁; exact lt_of_le_of_lt (le_zone (zone_weight hm (by omega) _)) h₁
  clear h₁ h₂
  rw [eu, eu]
  have hdN : NodeP (nr (hd s)) (ny (hd s)) := hd1
  set Z := zone G (κ₂ - m₀) n (hd s) (tl s) with hZ
  set H := meanH m₀ m₁ with hH
  have hmsq := Nat.mul_self_lt_mul_self hm
  set IA := m₁ * m₁ - m₀ * m₀ with hIA
  set S := 2 * (κ₂ - m₀) with hSd
  set sh := 256 * (κ₂ - κ₁) with hsh
  have ho := oR_pos
  have l0 := hκ.l0
  have l1 : 0 ≤ 1 - l := by linarith [hκ.l1]
  set a : ℝ := (m₀ : ℝ) / 65536 with ha
  set b : ℝ := (m₁ : ℝ) / 65536 with hb
  set K₁ : ℝ := (κ₁ : ℝ) / 65536 with hK₁
  set K₂ : ℝ := (κ₂ : ℝ) / 65536 with hK₂
  have ha0 : 0 ≤ a := by positivity
  have hab : a < b := by have : (m₀ : ℝ) < m₁ := by exact_mod_cast hm
                         rw [ha, hb]; gcongr
  have hk1 : K₁ ≤ κ := by rw [hK₁, div_le_iff₀ (by norm_num)]; linarith [hκ.low]
  have hk2 : κ ≤ K₂ := by rw [hK₂, le_div_iff₀ (by norm_num)]; linarith [hκ.upp]
  have haK : a ≤ K₂ := by have : (m₀ : ℝ) ≤ κ₂ := by exact_mod_cast hle3
                          rw [ha, hK₂]; gcongr
  have e0 : rr (κ₂ - m₀) = (K₂ - a) ^ 2 := by rw [rr_sq, Nat.cast_sub hle3, ha, hK₂]; ring
  have hset : colS κ m₀ m₁ ∩ {z | z.2 < rr (nr c)}
      ⊆ dSet κ ∩ {z | a ^ 2 ≤ z.1 ∧ z.1 < b ^ 2 ∧ z.2 < (K₂ - a) ^ 2} := by
    rintro z ⟨⟨hz, hz1, hz2⟩, hz3⟩
    rw [rr_sq] at hz1 hz2
    refine ⟨hz, hz1, hz2, ?_⟩
    rw [← e0]; exact lt_of_lt_of_le hz3 (rr_le hle2)
  refine le_trans (lintegral_mono_set hset) ?_
  have hvol := volume_lower ha0 hab hκ.pos hk2 haK
  have hpt : ∀ z ∈ dSet κ ∩ {z | a ^ 2 ≤ z.1 ∧ z.1 < b ^ 2 ∧ z.2 < (K₂ - a) ^ 2},
      phi z.1 z.2 (κ ^ 2) ≤ (Z : ℝ) / (4000 * oR ^ 3) := by
    rintro z ⟨hz, hz1, hz2, hz3⟩
    obtain ⟨p1, p2, p3, -, p4⟩ := dSet_sqrt hκ.pos hz
    refine zone_spec hG n (hd s) (tl s) hdN hZb z (by rw [rr_sq]; exact hz1) (by rw [rr_sq]; exact hz2) ?_ (by rw [e0]; exact hz3)
    refine le_trans (rr_le hle) ?_
    have q1 : √z.1 < b := (Real.sqrt_lt' (by linarith)).mpr hz2
    rcases Nat.le_total κ₁ m₁ with h | h
    · have : Nat.sub κ₁ m₁ = 0 := Nat.sub_eq_zero_of_le h
      rw [this]; have : rr 0 = 0 := by unfold rr; simp
      rw [this]; exact p2.le
    · have e1 : rr (Nat.sub κ₁ m₁) = (K₁ - b) ^ 2 := by
        rw [Nat.sub_eq, rr_sq, Nat.cast_sub h, hb, hK₁]; ring
      have h0 : 0 ≤ K₁ - b := by have : (m₁ : ℝ) ≤ κ₁ := by exact_mod_cast h
                                 have : b ≤ K₁ := by rw [hb, hK₁]; gcongr
                                 linarith
      rw [e1, ← Real.sq_sqrt p2.le]
      exact pow_le_pow_left₀ h0 (by linarith) 2
  have hmeas : MeasurableSet (dSet κ ∩ {z : ℝ × ℝ | a ^ 2 ≤ z.1 ∧ z.1 < b ^ 2 ∧ z.2 < (K₂ - a) ^ 2}) :=
    (measurableSet_dSet κ).inter ((measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const)))
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  refine le_trans (lintegral_zone_le hmeas (by positivity) hpt hvol) (ENNReal.ofReal_le_ofReal ?_)
  -- the comparison of the numbers
  have g1 := meanH_ge hm
  have g2 := hκ.below
  have g3 : (sh : ℝ) = 256 * ((κ₂ : ℝ) - κ₁) := by rw [hsh, Nat.cast_mul, Nat.cast_sub h12.le]; norm_num
  set D : ℝ := (b - a) * (3 * b + a) / (4 * (a + b)) with hD
  have g4 : (D + (K₂ - κ)) * 2 ^ 24 ≤ H + (1 - l) * sh := by rw [g3]; linarith
  have val : ∀ t : ℕ, (Z : ℝ) * (IA * S * (H + t)) / 32 ≤ ((Z * (IA * S * (H + t)) / 32 + 1 : ℕ) : ℝ) := by
    intro t
    refine le_trans (le_of_eq ?_) (floor_le _ 32)
    push_cast; ring
  have v1 := val sh
  have v2 := val 0
  have eIA : (IA : ℝ) = (b ^ 2 - a ^ 2) * oR := by
    rw [hIA, Nat.cast_sub hmsq.le, ha, hb]; unfold oR; push_cast; ring
  have eS : (S : ℝ) = (2 * (K₂ - a)) * 65536 := by rw [hSd, Nat.cast_mul, Nat.cast_sub hle3, ha, hK₂]; push_cast; ring
  have hIA0 : (0 : ℝ) ≤ IA := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have step : (Z : ℝ) / (4000 * oR ^ 3) * ((b ^ 2 - a ^ 2) * (2 * (K₂ - a)) * (D + (K₂ - κ)))
      = (Z : ℝ) * (IA * S * ((D + (K₂ - κ)) * 2 ^ 24)) / 32 / unitW := by
    rw [eIA, eS]; unfold unitW
    have e : oR = 65536 * 65536 := by unfold oR; norm_num
    have : oR ^ 5 = oR ^ 3 * (oR * (65536 * 65536)) := by rw [← e]; ring
    rw [this]; field_simp; ring
  rw [step]
  apply div_le_div_of_nonneg_right _ unitW_pos.le
  calc (Z : ℝ) * (IA * S * ((D + (K₂ - κ)) * 2 ^ 24)) / 32 ≤ (Z : ℝ) * (IA * S * (H + (1 - l) * sh)) / 32 := by gcongr
    _ = (1 - l) * ((Z : ℝ) * (IA * S * (H + sh)) / 32) + l * ((Z : ℝ) * (IA * S * (H + (0 : ℕ))) / 32) := by
        push_cast; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left v1 l1) (mul_le_mul_of_nonneg_left v2 l0)

/-- One half of the square over a column. -/
theorem lower_square_spec {κ l : ℝ} {κ₁ κ₂ m₀ m₁ n s c : ℕ} (l0 : 0 ≤ l) (l1 : l ≤ 1)
    {G : ℕ → ℕ → ℕ → ℕ → ℕ} {sq₁ sq₂ : ℕ} (hn : Nat.beq n 0 = true)
    (hsq : sq₁ < big → sq₂ < big → ∫⁻ z in dSet κ ∩ cellS m₀ m₁ m₀ m₁, phiE κ z ≤ mixW l sq₁ sq₂)
    (h₁ : lower κ₁ κ₂ true m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s c sq₁ G < big)
    (h₂ : lower κ₁ κ₂ false m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s c sq₂ G < big) :
    ∫⁻ z in colS κ m₀ m₁ ∩ {z | z.1 ≤ z.2 ∧ z.2 < rr (nr c)}, phiE κ z
      ≤ mixW l (lower κ₁ κ₂ true m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s c sq₁ G)
        (lower κ₁ κ₂ false m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s c sq₂ G) := by
  have hc₁ : (Nat.ble (nr c) m₁ && Nat.blt sq₁ big) = true := by
    unfold lower at h₁; rw [hn, Bool.cond_true] at h₁; exact (cond_big h₁).1
  have hc₂ : (Nat.ble (nr c) m₁ && Nat.blt sq₂ big) = true := by
    unfold lower at h₂; rw [hn, Bool.cond_true] at h₂; exact (cond_big h₂).1
  have eu : ∀ (e : Bool) (sq : ℕ), (Nat.ble (nr c) m₁ && Nat.blt sq big) = true →
      lower κ₁ κ₂ e m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s c sq G = sq / 2 + 1 := by
    intro e sq h; unfold lower; rw [hn, Bool.cond_true, h, Bool.cond_true]; simp only [Nat.add_eq, ndiv]
  rw [eu true sq₁ hc₁, eu false sq₂ hc₂]
  rw [Bool.and_eq_true, Nat.blt_eq] at hc₁ hc₂
  have b₁ := hc₁.2
  have b₂ := hc₂.2
  have hc := hc₁.1
  clear h₁ h₂
  have hle := rr_le (Nat.ble_eq.mp hc)
  have hsqr := hsq b₁ b₂
  have hS : MeasurableSet (dSet κ ∩ cellS m₀ m₁ m₀ m₁) := (measurableSet_dSet κ).inter (measurableSet_cellS _ _ _ _)
  have hhalf := lintegral_half (dSet κ ∩ cellS m₀ m₁ m₀ m₁) hS
    (fun z hz => ⟨swap_mem_dSet hz.1, ⟨hz.2.2, hz.2.1⟩⟩) (phiE κ)
    (fun z => by unfold phiE; rw [Prod.fst_swap, Prod.snd_swap, phi_swap])
  have hsub : colS κ m₀ m₁ ∩ {z | z.1 ≤ z.2 ∧ z.2 < rr (nr c)} ⊆ dSet κ ∩ cellS m₀ m₁ m₀ m₁ ∩ {z | z.1 ≤ z.2} := by
    rintro z ⟨⟨hz, hz1, hz2⟩, hz3, hz4⟩
    exact ⟨⟨hz, ⟨hz1, hz2⟩, ⟨le_trans hz1 hz3, lt_of_lt_of_le hz4 hle⟩⟩, hz3⟩
  refine le_trans (lintegral_mono_set hsub) ?_
  set I := ∫⁻ z in dSet κ ∩ cellS m₀ m₁ m₀ m₁ ∩ {z | z.1 ≤ z.2}, phiE κ z
  rw [hhalf] at hsqr
  have h2 : 2 * I ≤ 2 * mixW l (sq₁ / 2 + 1) (sq₂ / 2 + 1) := by
    refine le_trans hsqr ?_
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    unfold mixW
    rw [e2, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have f1 := floor_le sq₁ 2
    have f2 := floor_le sq₂ 2
    have l1' : 0 ≤ 1 - l := by linarith
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ unitW_pos.le
    have g1 := mul_le_mul_of_nonneg_left f1 l1'
    have g2 := mul_le_mul_of_nonneg_left f2 l0
    push_cast at g1 g2 ⊢
    linarith
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2

end HubbardFerro.Cert3D
