-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SoundLower

/-! # The sum over the columns -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set Cert
open scoped ENNReal

theorem column_big {κ₁ κ₂ m₀ m₁ y₀ y₁ s : ℕ} {e : Bool} (h : column κ₁ κ₂ e m₀ m₁ y₀ y₁ s < big) :
    oneSide m₀ m₁ = true ∧ 0 < y₀ + y₁ ∧ nodeW (hd (bif Nat.beq (Nat.mod s 256) 0 then tl s
      else Nat.div (tl s) (Nat.pow 2 (Nat.mul 64 (Nat.add (Nat.mod s 256) 1))))) = true := by
  unfold column at h
  dsimp only at h
  have h1 := (cond_big h).1
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h1
  exact h1

/-- The parts of a column. -/
theorem column_parts {κ₁ κ₂ m₀ m₁ y₀ y₁ s : ℕ} (h : column κ₁ κ₂ true m₀ m₁ y₀ y₁ s < big) :
    ∃ nlow nrect ntop t₁ s₂ s₃ : ℕ, oneSide m₀ m₁ = true ∧ 0 < y₀ + y₁ ∧ nodeW (hd s₂) = true ∧
      ∀ e : Bool, column κ₁ κ₂ e m₀ m₁ y₀ y₁ s
        = lower κ₁ κ₂ e m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) nlow t₁ (hd s₂) (rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ e m₀ m₁ y₀ y₁)
            (maxOf m₀ m₁ y₀ y₁ κ₁ κ₂)
          + (rects (rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ e) (m₀ + κ₁) nrect (hd s₂) (tl s₂)
            + upper κ₁ κ₂ e m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) ntop s₃ (maxOf m₀ m₁ y₀ y₁ κ₁ κ₂)) := by
  obtain ⟨h1, h2, h3⟩ := column_big h
  refine ⟨Nat.mod s 256, Nat.mod (Nat.div s 256) 256, Nat.mod (Nat.div s 65536) 256, tl s, _,
    Nat.div (bif Nat.beq (Nat.mod s 256) 0 then tl s else Nat.div (tl s) (Nat.pow 2 (Nat.mul 64 (Nat.add (Nat.mod s 256) 1))))
      (Nat.pow 2 (Nat.mul 64 (Nat.add (Nat.mod (Nat.div s 256) 256) 1))), h1, h2, h3, ?_⟩
  intro e
  have h2' : Nat.blt 0 (Nat.add y₀ y₁) = true := by rw [Nat.blt_eq]; exact h2
  have hc : (oneSide m₀ m₁ && (Nat.blt 0 (Nat.add y₀ y₁) && nodeW (hd (bif Nat.beq (Nat.mod s 256) 0 then tl s
      else Nat.div (tl s) (Nat.pow 2 (Nat.mul 64 (Nat.add (Nat.mod s 256) 1))))))) = true := by
    rw [h1, h2', h3]; rfl
  unfold column
  dsimp only
  rw [hc, Bool.cond_true]
  unfold rectOf maxOf withData
  generalize (4294967296 : ℕ) = o
  dsimp only
  simp only [Nat.mul_eq, Nat.sub_eq, Nat.add_eq]

/-- The bound of a column. -/
theorem column_spec {κ l : ℝ} {κ₁ κ₂ m₀ m₁ y₀ y₁ s : ℕ} (hκ : Mix κ κ₁ κ₂ l) (h0 : 0 < κ₁) (h12 : κ₁ < κ₂)
    (hN₀ : NodeP m₀ y₀) (hN₁ : NodeP m₁ y₁) (h₁ : column κ₁ κ₂ true m₀ m₁ y₀ y₁ s < big)
    (h₂ : column κ₁ κ₂ false m₀ m₁ y₀ y₁ s < big) :
    ∫⁻ z in colS κ m₀ m₁ ∩ {z | z.1 ≤ z.2}, phiE κ z
      ≤ mixW l (column κ₁ κ₂ true m₀ m₁ y₀ y₁ s) (column κ₁ κ₂ false m₀ m₁ y₀ y₁ s) := by
  obtain ⟨nlow, nrect, ntop, t₁, s₂, s₃, hm, hy, hd2, e⟩ := column_parts h₁
  rw [e] at h₁ h₂ ⊢
  rw [e]
  have l0 := hκ.l0
  have l1 := hκ.l1
  have hmlt := (oneSide_spec hm).1
  have hF : ∀ n₀ n₁ v₀ v₁, NodeP n₀ v₀ → NodeP n₁ v₁ → rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ true n₀ n₁ v₀ v₁ < big →
      rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ false n₀ n₁ v₀ v₁ < big → ∫⁻ z in dSet κ ∩ cellS m₀ m₁ n₀ n₁, phiE κ z
        ≤ mixW l (rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ true n₀ n₁ v₀ v₁) (rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ false n₀ n₁ v₀ v₁) :=
    fun n₀ n₁ v₀ v₁ q₀ q₁ g₁ g₂ => rect_spec hm hy hN₀ hN₁ q₀ q₁ h12.le hκ g₁ g₂
  have hG : ∀ n₀ n₁ v₀ v₁, NodeP n₀ v₀ → NodeP n₁ v₁ → maxOf m₀ m₁ y₀ y₁ κ₁ κ₂ n₀ n₁ v₀ v₁ < big →
      ∀ z ∈ cellS m₀ m₁ n₀ n₁, phi z.1 z.2 (κ ^ 2) ≤ maxOf m₀ m₁ y₀ y₁ κ₁ κ₂ n₀ n₁ v₀ v₁ / (4000 * oR ^ 3) :=
    fun n₀ n₁ v₀ v₁ q₀ q₁ g z hz => max_spec hm hy hN₀ hN₁ q₀ q₁ h12.le hκ g hz
  have a₁ := lt_of_le_of_lt (Nat.le_add_right _ _) h₁
  have a₂ := lt_of_le_of_lt (Nat.le_add_right _ _) h₂
  have b₁ := lt_of_le_of_lt (Nat.le_add_left _ _) h₁
  have b₂ := lt_of_le_of_lt (Nat.le_add_left _ _) h₂
  have c₁ := lt_of_le_of_lt (Nat.le_add_right _ _) b₁
  have c₂ := lt_of_le_of_lt (Nat.le_add_right _ _) b₂
  have d₁ := lt_of_le_of_lt (Nat.le_add_left _ _) b₁
  have low : ∫⁻ z in colS κ m₀ m₁ ∩ {z | z.1 ≤ z.2 ∧ z.2 < rr (nr (hd s₂))}, phiE κ z
      ≤ mixW l (lower κ₁ κ₂ true m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) nlow t₁ (hd s₂)
          (rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ true m₀ m₁ y₀ y₁) (maxOf m₀ m₁ y₀ y₁ κ₁ κ₂))
        (lower κ₁ κ₂ false m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) nlow t₁ (hd s₂)
          (rectOf m₀ m₁ y₀ y₁ κ₁ κ₂ false m₀ m₁ y₀ y₁) (maxOf m₀ m₁ y₀ y₁ κ₁ κ₂)) := by
    rcases hn : Nat.beq nlow 0 with _ | _
    · refine le_trans (lintegral_mono_set ?_) (lower_zone_spec hκ h12 hmlt hn hG a₁ a₂)
      exact fun z hz => ⟨hz.1, hz.2.2⟩
    · exact lower_square_spec l0 l1 hn (fun g₁ g₂ => hF m₀ m₁ y₀ y₁ hN₀ hN₁ g₁ g₂) a₁ a₂
  have mid := rects_spec l0 l1 (hi := m₀ + κ₁) hF nrect (hd s₂) (tl s₂) hd2 c₁ c₂
  have up := upper_spec hκ h0 h12 hmlt hG d₁
  rw [← mixW_add l0 l1, ← mixW_add l0 l1]
  refine le_trans (lintegral_mono_set ?_) (le_trans (lintegral_union_le _ _ _) (add_le_add low
    (le_trans (lintegral_union_le _ _ _) (add_le_add mid up))))
  rintro z ⟨hz, hz1⟩
  rcases lt_or_ge z.2 (rr (nr (hd s₂))) with g | g
  · exact Or.inl ⟨hz, hz1, g⟩
  · rcases lt_or_ge z.2 (rr (m₀ + κ₁)) with g' | g'
    · exact Or.inr (Or.inl ⟨hz, g, g'⟩)
    · exact Or.inr (Or.inr ⟨hz, g'⟩)

/-- The sum over the columns. -/
theorem columns_spec {κ l : ℝ} {κ₁ κ₂ R : ℕ} (hκ : Mix κ κ₁ κ₂ l) (h0 : 0 < κ₁) (h12 : κ₁ < κ₂) :
    ∀ (cols : List (ℕ × ℕ)) (m y : ℕ), NodeP m y → columns κ₁ κ₂ true R cols m y < big →
      columns κ₁ κ₂ false R cols m y < big →
      ∫⁻ z in dSet κ ∩ {z | rr m ≤ z.1 ∧ z.1 < rr R ∧ z.1 ≤ z.2}, phiE κ z
        ≤ mixW l (columns κ₁ κ₂ true R cols m y) (columns κ₁ κ₂ false R cols m y)
  | [], m, y, _, h₁, _ => by
    obtain ⟨h, -⟩ := cond_big (x := 0) h₁
    have h' : m = R := by rw [Nat.beq_eq] at h; exact h
    have : dSet κ ∩ {z | rr m ≤ z.1 ∧ z.1 < rr R ∧ z.1 ≤ z.2} = ∅ := by
      ext z; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2, -⟩; rw [h'] at h1; linarith
    rw [this, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
  | (w, s) :: rest, m, y, hN, h₁, h₂ => by
    have e₁ : ∀ e, columns κ₁ κ₂ e R ((w, s) :: rest) m y
      = (bif nodeW w then column κ₁ κ₂ e m (nr w) y (ny w) s else big) + columns κ₁ κ₂ e R rest (nr w) (ny w) := fun e => rfl
    rw [e₁] at h₁ h₂ ⊢
    rw [e₁]
    obtain ⟨hw, a₁⟩ := cond_big (lt_of_le_of_lt (Nat.le_add_right _ _) h₁)
    obtain ⟨-, a₂⟩ := cond_big (lt_of_le_of_lt (Nat.le_add_right _ _) h₂)
    have b₁ := lt_of_le_of_lt (Nat.le_add_left _ _) h₁
    have b₂ := lt_of_le_of_lt (Nat.le_add_left _ _) h₂
    have hwN : NodeP (nr w) (ny w) := hw
    have ih := columns_spec hκ h0 h12 rest (nr w) (ny w) hwN b₁ b₂
    have hcol := column_spec hκ h0 h12 hN hwN a₁ a₂
    rw [hw, Bool.cond_true, Bool.cond_true, ← mixW_add hκ.l0 hκ.l1]
    refine le_trans (le_trans (lintegral_mono_set ?_) (lintegral_union_le _ _ _)) (add_le_add hcol ih)
    rintro z ⟨hz, hz1, hz2, hz3⟩
    rcases lt_or_ge z.1 (rr (nr w)) with h | h
    · exact Or.inl ⟨⟨hz, hz1, h⟩, hz3⟩
    · exact Or.inr ⟨hz, h, hz2, hz3⟩

theorem node_zero : NodeP 0 837518622 := by unfold NodeP; decide +kernel

/-- The part `|p| < m / 2¹⁶`. -/
theorem origin_spec {κ l : ℝ} {κ₁ κ₂ m y s : ℕ} (hκ : Mix κ κ₁ κ₂ l) (h12 : κ₁ < κ₂) (hN : NodeP m y)
    (h : origin κ₁ κ₂ m y s < big) :
    ∫⁻ z in dSet κ ∩ {z | z.1 < rr m}, phiE κ z ≤ mixW l (origin κ₁ κ₂ m y s) (origin κ₁ κ₂ m y s) := by
  have hc := (cond_big h).1
  have e : origin κ₁ κ₂ m y s = zone (maxOf 0 m 837518622 y κ₁ κ₂) (κ₂ + m) (s % 256) (hd (tl s)) (tl (tl s))
      * (32 * κ₂ * m ^ 3) := by
    unfold origin
    rw [hc, Bool.cond_true]
    unfold maxOf withData
    generalize (4294967296 : ℕ) = o
    dsimp only
    simp only [Nat.mul_eq, Nat.add_eq, Nat.pow_eq, nmod]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.blt_eq,
    Nat.ble_eq] at hc
  obtain ⟨m0, m1, m2, hd1, hle⟩ := hc
  have hdN : NodeP (nr (hd (tl s))) (ny (hd (tl s))) := hd1
  rw [e] at h ⊢
  set Z := zone (maxOf 0 m 837518622 y κ₁ κ₂) (κ₂ + m) (s % 256) (hd (tl s)) (tl (tl s)) with hZ
  have hZb : Z < big := by
    refine lt_of_le_of_lt (Nat.le_mul_of_pos_right _ ?_) h
    have : 0 < κ₂ := by omega
    positivity
  clear h
  have hone : oneSide 0 m = true := by
    unfold oneSide; rw [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨m0, Or.inl (by omega)⟩
  have hG : ∀ n₀ n₁ v₀ v₁, NodeP n₀ v₀ → NodeP n₁ v₁ → maxOf 0 m 837518622 y κ₁ κ₂ n₀ n₁ v₀ v₁ < big →
      ∀ z ∈ cellS 0 m n₀ n₁, phi z.1 z.2 (κ ^ 2) ≤ maxOf 0 m 837518622 y κ₁ κ₂ n₀ n₁ v₀ v₁ / (4000 * oR ^ 3) :=
    fun n₀ n₁ v₀ v₁ q₀ q₁ g z hz => max_spec hone (by omega) node_zero hN q₀ q₁ h12.le hκ g hz
  set x : ℝ := (m : ℝ) / 65536 with hx
  have hx0 : 0 < x := by have : (0 : ℝ) < m := by exact_mod_cast m0
                         positivity
  have hxr : rr m = x ^ 2 := rr_sq m
  have hk2 : κ ≤ (κ₂ : ℝ) / 65536 := by rw [le_div_iff₀ (by norm_num)]; linarith [hκ.upp]
  have hk1 : (κ₁ : ℝ) / 65536 ≤ κ := by rw [div_le_iff₀ (by norm_num)]; linarith [hκ.low]
  have hpt : ∀ z ∈ dSet κ ∩ {z | z.1 < x ^ 2}, phi z.1 z.2 (κ ^ 2) ≤ (Z : ℝ) / (4000 * oR ^ 3) := by
    rintro z ⟨hz, hz1⟩
    obtain ⟨p1, p2, p3, -, p4⟩ := dSet_sqrt hκ.pos hz
    have q1 : √z.1 < x := (Real.sqrt_lt' hx0).mpr hz1
    refine zone_spec hG (s % 256) (hd (tl s)) (tl (tl s)) hdN hZb z ?_ (by rw [hxr]; exact hz1) ?_ ?_
    · have : rr 0 = 0 := by unfold rr; simp
      rw [this]; exact p1.le
    · refine le_trans (rr_le hle) ?_
      have e1 : rr (Nat.sub κ₁ m) = ((κ₁ : ℝ) / 65536 - x) ^ 2 := by
        rw [Nat.sub_eq, rr_sq, Nat.cast_sub m2.le, hx]; ring
      have h0 : 0 ≤ (κ₁ : ℝ) / 65536 - x := by
        have : (m : ℝ) ≤ κ₁ := by exact_mod_cast m2.le
        have : x ≤ (κ₁ : ℝ) / 65536 := by rw [hx]; gcongr
        linarith
      rw [e1, ← Real.sq_sqrt p2.le]
      exact pow_le_pow_left₀ h0 (by linarith) 2
    · have e1 : rr (κ₂ + m) = ((κ₂ : ℝ) / 65536 + x) ^ 2 := by rw [rr_sq]; push_cast; rw [hx]; ring
      have hk0 := hκ.pos
      rw [e1]; exact (Real.sqrt_lt' (by linarith)).mp (by linarith)
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  have ho := oR_pos
  rw [hxr]
  refine le_trans (lintegral_zone_le ((measurableSet_dSet κ).inter (measurableSet_lt measurable_fst measurable_const))
    (by positivity) hpt (volume_origin hx0 hκ.pos)) (ENNReal.ofReal_le_ofReal ?_)
  have e2 : (1 - l) * ((Z * (32 * κ₂ * m ^ 3) : ℕ) : ℝ) + l * ((Z * (32 * κ₂ * m ^ 3) : ℕ) : ℝ)
      = (Z : ℝ) * (32 * κ₂ * (m : ℝ) ^ 3) := by push_cast; ring
  rw [e2]
  calc (Z : ℝ) / (4000 * oR ^ 3) * (4 * κ * x ^ 3) ≤ (Z : ℝ) / (4000 * oR ^ 3) * (4 * ((κ₂ : ℝ) / 65536) * x ^ 3) := by gcongr
    _ = (Z : ℝ) * (32 * κ₂ * (m : ℝ) ^ 3) / unitW := by
        rw [hx]; unfold unitW
        have e : oR = 65536 * 65536 := by unfold oR; norm_num
        have : oR ^ 5 = oR ^ 3 * ((65536 * 65536) * (65536 * 65536)) := by rw [← e]; ring
        rw [this]; field_simp; ring

end HubbardFerro.Cert3D
