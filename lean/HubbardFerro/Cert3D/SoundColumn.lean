-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.SoundNear
public import HubbardFerro.Cert3D.Zones
public import HubbardFerro.Cert3D.Half

/-! # What the computed bound of a column means -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set Cert
open scoped ENNReal

/-- The integrand `phi` with values in `[0, ∞]`. -/
def phiE (κ : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (phi z.1 z.2 (κ ^ 2))

/-- The part of the domain with `|p|` between two nodes. -/
def colS (κ : ℝ) (m₀ m₁ : ℕ) : Set (ℝ × ℝ) := dSet κ ∩ {z | rr m₀ ≤ z.1 ∧ z.1 < rr m₁}

/-- The value between the values for the two ends of the interval of `|K|`, in the true unit. -/
def mixW (l : ℝ) (u v : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((1 - l) * u + l * v) / unitW)

theorem mixW_add {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (u v u' v' : ℕ) : mixW l u v + mixW l u' v' = mixW l (u + u') (v + v') := by
  have h1 : 0 ≤ 1 - l := by linarith
  have h := unitW_pos
  unfold mixW
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; push_cast; ring

theorem mixW_mono {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) {u v u' v' : ℕ} (hu : u ≤ u') (hv : v ≤ v') : mixW l u v ≤ mixW l u' v' := by
  have h1 : 0 ≤ 1 - l := by linarith
  have h := unitW_pos
  have hu' : (u : ℝ) ≤ u' := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ v' := by exact_mod_cast hv
  unfold mixW; gcongr

theorem rr_sq (m : ℕ) : rr m = ((m : ℝ) / 65536) ^ 2 := by
  unfold rr oR; push_cast; ring

theorem cond_big {b : Bool} {x : ℕ} (h : (bif b then x else big) < big) : b = true ∧ x < big := by
  cases b
  · rw [Bool.cond_false] at h; exact absurd h (lt_irrefl _)
  · rw [Bool.cond_true] at h; exact ⟨rfl, h⟩

/-- Division with rounding up. -/
theorem floor_le (m n : ℕ) : (m : ℝ) / n ≤ ((m / n + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_add, Nat.cast_one]; exact div_le_floor m n

theorem le_zone {Z w : ℕ} (h : 32 ≤ w) : Z ≤ Z * w / 32 + 1 := by
  have h1 : Z ≤ Z * w / 32 := by rw [Nat.le_div_iff_mul_le (by norm_num)]; exact Nat.mul_le_mul_left _ h
  omega

/-- The numbers with which a zone is multiplied are not small. -/
theorem zone_weight {m₀ m₁ S : ℕ} (h : m₀ < m₁) (hS : 1 ≤ S) (t : ℕ) :
    32 ≤ (m₁ * m₁ - m₀ * m₀) * S * (meanH m₀ m₁ + t) := by
  have h1 : 1 ≤ m₁ * m₁ - m₀ * m₀ := by have := Nat.mul_self_lt_mul_self h; omega
  have h6 : 64 ≤ meanH m₀ m₁ := by
    have e : meanH m₀ m₁ = 64 * (m₁ - m₀) * (3 * m₁ + m₀) / (m₀ + m₁) + 1 := rfl
    have h5 : 64 * (m₁ - m₀) ≤ 64 * (m₁ - m₀) * (3 * m₁ + m₀) / (m₀ + m₁) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [e]; omega
  calc 32 ≤ 1 * 1 * 64 := by norm_num
    _ ≤ (m₁ * m₁ - m₀ * m₀) * S * (meanH m₀ m₁ + t) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 hS) (le_trans h6 (Nat.le_add_right _ _))

/-- The sum over the rectangles of a column. -/
theorem rects_spec {κ l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) {m₀ m₁ hi : ℕ} {F₁ F₂ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hF : ∀ n₀ n₁ v₀ v₁, NodeP n₀ v₀ → NodeP n₁ v₁ → F₁ n₀ n₁ v₀ v₁ < big → F₂ n₀ n₁ v₀ v₁ < big →
      ∫⁻ z in dSet κ ∩ cellS m₀ m₁ n₀ n₁, phiE κ z ≤ mixW l (F₁ n₀ n₁ v₀ v₁) (F₂ n₀ n₁ v₀ v₁)) :
    ∀ n c s, NodeP (nr c) (ny c) → rects F₁ hi n c s < big → rects F₂ hi n c s < big →
      ∫⁻ z in colS κ m₀ m₁ ∩ {z | rr (nr c) ≤ z.2 ∧ z.2 < rr hi}, phiE κ z ≤ mixW l (rects F₁ hi n c s) (rects F₂ hi n c s)
  | 0, c, s, _, h₁, _ => by
    obtain ⟨h, -⟩ := cond_big (x := 0) h₁
    have h' := rr_le (Nat.ble_eq.mp h)
    have : colS κ m₀ m₁ ∩ {z | rr (nr c) ≤ z.2 ∧ z.2 < rr hi} = ∅ := by
      ext z; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2⟩; linarith
    rw [this, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
  | n + 1, c, s, hc, h₁, h₂ => by
    have e₁ : rects F₁ hi (n + 1) c s = (bif nodeW (hd s) then F₁ (nr c) (nr (hd s)) (ny c) (ny (hd s)) else big)
      + rects F₁ hi n (hd s) (tl s) := rfl
    have e₂ : rects F₂ hi (n + 1) c s = (bif nodeW (hd s) then F₂ (nr c) (nr (hd s)) (ny c) (ny (hd s)) else big)
      + rects F₂ hi n (hd s) (tl s) := rfl
    rw [e₁] at h₁ ⊢
    rw [e₂] at h₂ ⊢
    obtain ⟨hd1, a₁⟩ := cond_big (lt_of_le_of_lt (Nat.le_add_right _ _) h₁)
    obtain ⟨-, a₂⟩ := cond_big (lt_of_le_of_lt (Nat.le_add_right _ _) h₂)
    have b₁ := lt_of_le_of_lt (Nat.le_add_left _ _) h₁
    have b₂ := lt_of_le_of_lt (Nat.le_add_left _ _) h₂
    have hdN : NodeP (nr (hd s)) (ny (hd s)) := hd1
    have ih := rects_spec l0 l1 hF n (hd s) (tl s) hdN b₁ b₂
    have hcell := hF (nr c) (nr (hd s)) (ny c) (ny (hd s)) hc hdN a₁ a₂
    rw [hd1, Bool.cond_true, Bool.cond_true, ← mixW_add l0 l1]
    refine le_trans (le_trans (lintegral_mono_set ?_) (lintegral_union_le _ _ _)) (add_le_add hcell ih)
    rintro z ⟨⟨hz, hz1⟩, hz2, hz3⟩
    rcases lt_or_ge z.2 (rr (nr (hd s))) with h | h
    · exact Or.inl ⟨hz, ⟨hz1.1, hz1.2⟩, ⟨hz2, h⟩⟩
    · exact Or.inr ⟨⟨hz, hz1⟩, h, hz3⟩

/-- The maximum over the rectangles of a zone. -/
theorem zone_spec {κ : ℝ} {m₀ m₁ hi : ℕ} {G : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hG : ∀ n₀ n₁ v₀ v₁, NodeP n₀ v₀ → NodeP n₁ v₁ → G n₀ n₁ v₀ v₁ < big → ∀ z ∈ cellS m₀ m₁ n₀ n₁,
      phi z.1 z.2 (κ ^ 2) ≤ G n₀ n₁ v₀ v₁ / (4000 * oR ^ 3)) :
    ∀ n c s, NodeP (nr c) (ny c) → zone G hi n c s < big → ∀ z : ℝ × ℝ, rr m₀ ≤ z.1 → z.1 < rr m₁ → rr (nr c) ≤ z.2 →
      z.2 < rr hi → phi z.1 z.2 (κ ^ 2) ≤ zone G hi n c s / (4000 * oR ^ 3)
  | 0, c, s, _, h₁, z, _, _, h3, h4 => by
    obtain ⟨h, -⟩ := cond_big (x := 0) h₁
    have h' := rr_le (Nat.ble_eq.mp h)
    linarith
  | n + 1, c, s, hc, h₁, z, h1, h2, h3, h4 => by
    have e₁ : zone G hi (n + 1) c s = mx (bif nodeW (hd s) then G (nr c) (nr (hd s)) (ny c) (ny (hd s)) else big)
      (zone G hi n (hd s) (tl s)) := rfl
    rw [e₁, mx_eq] at h₁ ⊢
    obtain ⟨hd1, a₁⟩ := cond_big (lt_of_le_of_lt (le_max_left _ _) h₁)
    have b₁ := lt_of_le_of_lt (le_max_right _ _) h₁
    have hdN : NodeP (nr (hd s)) (ny (hd s)) := hd1
    have ho := oR_pos
    rw [hd1, Bool.cond_true, Nat.cast_max]
    rcases lt_or_ge z.2 (rr (nr (hd s))) with h | h
    · refine le_trans (hG _ _ _ _ hc hdN a₁ z ⟨⟨h1, h2⟩, ⟨h3, h⟩⟩) ?_
      gcongr; exact le_max_left _ _
    · refine le_trans (zone_spec hG n (hd s) (tl s) hdN b₁ z h1 h2 h h4) ?_
      gcongr; exact le_max_right _ _

/-- A constant bound times the area. -/
theorem lintegral_zone_le {κ : ℝ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {C v : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ S, phi z.1 z.2 (κ ^ 2) ≤ C) (hv : volume S ≤ ENNReal.ofReal v) :
    ∫⁻ z in S, phiE κ z ≤ ENNReal.ofReal (C * v) := by
  calc ∫⁻ z in S, phiE κ z ≤ ∫⁻ _ in S, ENNReal.ofReal C :=
        setLIntegral_mono' hS fun z hz => ENNReal.ofReal_le_ofReal (h z hz)
    _ = ENNReal.ofReal C * volume S := by rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal v := by gcongr
    _ = ENNReal.ofReal (C * v) := (ENNReal.ofReal_mul hC).symm

theorem measurableSet_colS (κ : ℝ) (m₀ m₁ : ℕ) : MeasurableSet (colS κ m₀ m₁) :=
  (measurableSet_dSet κ).inter ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const))

theorem meanH_ge {m₀ m₁ : ℕ} (h : m₀ < m₁) :
    (((m₁ : ℝ) / 65536 - m₀ / 65536) * (3 * (m₁ / 65536) + m₀ / 65536) / (4 * ((m₀ : ℝ) / 65536 + m₁ / 65536))) * 2 ^ 24
      ≤ meanH m₀ m₁ := by
  have e : meanH m₀ m₁ = 64 * (m₁ - m₀) * (3 * m₁ + m₀) / (m₀ + m₁) + 1 := rfl
  have h1 := div_le_floor (64 * (m₁ - m₀) * (3 * m₁ + m₀)) (m₀ + m₁)
  rw [e, Nat.cast_add, Nat.cast_one]
  refine le_trans (le_of_eq ?_) h1
  have h2 : (0 : ℝ) < (m₀ : ℝ) + m₁ := by
    have : (0 : ℝ) < m₁ := by exact_mod_cast (by omega : 0 < m₁)
    positivity
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h.le]; push_cast
  field_simp; ring

/-- `|K|` in terms of the ratio in which `|K|²` divides its interval. -/
theorem Mix.above {κ l : ℝ} {κ₁ κ₂ : ℕ} (h : Mix κ κ₁ κ₂ l) (h0 : 0 < κ₁) :
    (κ - (κ₁ : ℝ) / 65536) * 2 ^ 24 ≤ l * (128 * ((κ₂ : ℝ) - κ₁) * (κ₁ + κ₂) / κ₁) := by
  have h1 : (0 : ℝ) < κ₁ := by exact_mod_cast h0
  have h2 := h.low
  have h3 := h.sq
  have e : (65536 * κ) ^ 2 = (1 - l) * (κ₁ : ℝ) ^ 2 + l * (κ₂ : ℝ) ^ 2 := by
    rw [mul_pow, h3]; unfold oR; push_cast; ring
  have l0 := h.l0
  have e2 : (65536 * κ - κ₁) * (65536 * κ + κ₁) = l * (((κ₂ : ℝ) - κ₁) * (κ₁ + κ₂)) := by linear_combination e
  have h4 : (65536 * κ - κ₁) * (2 * κ₁) ≤ l * (((κ₂ : ℝ) - κ₁) * (κ₁ + κ₂)) := by
    rw [← e2]; nlinarith
  have e3 : l * (128 * ((κ₂ : ℝ) - κ₁) * (κ₁ + κ₂) / κ₁) = 128 * (l * (((κ₂ : ℝ) - κ₁) * (κ₁ + κ₂))) / κ₁ := by ring
  rw [e3, le_div_iff₀ h1]
  nlinarith

theorem Mix.below {κ l : ℝ} {κ₁ κ₂ : ℕ} (h : Mix κ κ₁ κ₂ l) :
    ((κ₂ : ℝ) / 65536 - κ) * 2 ^ 24 ≤ (1 - l) * (256 * ((κ₂ : ℝ) - κ₁)) := by
  have h3 := h.sq
  have e : (65536 * κ) ^ 2 = (1 - l) * (κ₁ : ℝ) ^ 2 + l * (κ₂ : ℝ) ^ 2 := by
    rw [mul_pow, h3]; unfold oR; push_cast; ring
  have l0 := h.l0
  have l1 : 0 ≤ 1 - l := by linarith [h.l1]
  have hp := h.pos
  have h4 : (1 - l) * κ₁ + l * κ₂ ≤ 65536 * κ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [e]; nlinarith [mul_nonneg (mul_nonneg l0 l1) (sq_nonneg ((κ₁ : ℝ) - κ₂))]
  nlinarith

theorem upper_spec {κ l : ℝ} {κ₁ κ₂ m₀ m₁ n s : ℕ} (hκ : Mix κ κ₁ κ₂ l) (h0 : 0 < κ₁) (h12 : κ₁ < κ₂) (hm : m₀ < m₁)
    {G : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hG : ∀ n₀ n₁ v₀ v₁, NodeP n₀ v₀ → NodeP n₁ v₁ → G n₀ n₁ v₀ v₁ < big → ∀ z ∈ cellS m₀ m₁ n₀ n₁,
      phi z.1 z.2 (κ ^ 2) ≤ G n₀ n₁ v₀ v₁ / (4000 * oR ^ 3))
    (h₁ : upper κ₁ κ₂ true m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s G < big) :
    ∫⁻ z in colS κ m₀ m₁ ∩ {z | rr (m₀ + κ₁) ≤ z.2}, phiE κ z
      ≤ mixW l (upper κ₁ κ₂ true m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s G)
        (upper κ₁ κ₂ false m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s G) := by
  obtain ⟨hc, -⟩ := cond_big h₁
  have eu : ∀ e : Bool, upper κ₁ κ₂ e m₀ m₁ (m₁ * m₁ - m₀ * m₀) (meanH m₀ m₁) n s G
      = zone G (m₁ + κ₂) n (hd s) (tl s) * ((m₁ * m₁ - m₀ * m₀) * (m₀ + m₁ + (κ₁ + κ₂))
          * (meanH m₀ m₁ + (bif e then 0 else 128 * (κ₂ - κ₁) * (κ₁ + κ₂) / κ₁ + 1))) / 32 + 1 := by
    intro e; unfold upper; rw [hc, Bool.cond_true]; simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, ndiv]
  have hZb : zone G (m₁ + κ₂) n (hd s) (tl s) < big := by
    rw [eu] at h₁; exact lt_of_le_of_lt (le_zone (zone_weight hm (by omega) _)) h₁
  clear h₁
  rw [eu, eu]
  rw [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨hd1, hle⟩ := hc
  have hdN : NodeP (nr (hd s)) (ny (hd s)) := hd1
  set Z := zone G (m₁ + κ₂) n (hd s) (tl s) with hZ
  set H := meanH m₀ m₁ with hH
  have hmsq := Nat.mul_self_lt_mul_self hm
  set IA := m₁ * m₁ - m₀ * m₀ with hIA
  set S := m₀ + m₁ + (κ₁ + κ₂) with hSd
  set sh := 128 * (κ₂ - κ₁) * (κ₁ + κ₂) / κ₁ + 1 with hsh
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
  have hK0 : 0 < K₁ := by have : (0 : ℝ) < κ₁ := by exact_mod_cast h0
                          positivity
  have hk1 : K₁ ≤ κ := by rw [hK₁, div_le_iff₀ (by norm_num)]; linarith [hκ.low]
  have hk2 : κ ≤ K₂ := by rw [hK₂, le_div_iff₀ (by norm_num)]; linarith [hκ.upp]
  have hset : colS κ m₀ m₁ ∩ {z | rr (m₀ + κ₁) ≤ z.2}
      = dSet κ ∩ {z | a ^ 2 ≤ z.1 ∧ z.1 < b ^ 2 ∧ (a + K₁) ^ 2 ≤ z.2} := by
    have e1 : rr (m₀ + κ₁) = (a + K₁) ^ 2 := by rw [rr_sq]; push_cast; rw [ha, hK₁]; ring
    unfold colS; rw [e1, rr_sq, rr_sq]
    ext z
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩
  have hvol := volume_upper ha0 hab hK0 hk1 hk2
  rw [← hset] at hvol
  have hpt : ∀ z ∈ colS κ m₀ m₁ ∩ {z | rr (m₀ + κ₁) ≤ z.2}, phi z.1 z.2 (κ ^ 2) ≤ (Z : ℝ) / (4000 * oR ^ 3) := by
    rintro z ⟨⟨hz, hz1, hz2⟩, hz3⟩
    refine zone_spec hG n (hd s) (tl s) hdN hZb z hz1 hz2 (le_trans (rr_le hle) hz3) ?_
    obtain ⟨p1, p2, p3, -, -⟩ := dSet_sqrt hκ.pos hz
    have q1 : √z.1 < b := by rw [rr_sq] at hz2; exact (Real.sqrt_lt' (by linarith)).mpr hz2
    have q2 : √z.2 < b + K₂ := by linarith
    have e1 : rr (m₁ + κ₂) = (b + K₂) ^ 2 := by rw [rr_sq]; push_cast; rw [hb, hK₂]; ring
    rw [e1]; exact (Real.sqrt_lt' (by linarith)).mp q2
  have hmeas : MeasurableSet (colS κ m₀ m₁ ∩ {z | rr (m₀ + κ₁) ≤ z.2}) :=
    (measurableSet_colS κ m₀ m₁).inter (measurableSet_le measurable_const measurable_snd)
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  refine le_trans (lintegral_zone_le hmeas (by positivity) hpt hvol) (ENNReal.ofReal_le_ofReal ?_)
  -- the comparison of the numbers
  have g1 := meanH_ge hm
  have g2 := hκ.above h0
  have g3 : (128 * ((κ₂ : ℝ) - κ₁) * (κ₁ + κ₂) / κ₁) ≤ (sh : ℝ) := by
    rw [hsh]; refine le_trans (le_of_eq ?_) (floor_le _ _)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h12.le]; push_cast; ring
  set D : ℝ := (b - a) * (3 * b + a) / (4 * (a + b)) with hD
  have g4 : (D + (κ - K₁)) * 2 ^ 24 ≤ H + l * sh := by
    have : l * (128 * ((κ₂ : ℝ) - κ₁) * (κ₁ + κ₂) / κ₁) ≤ l * sh := mul_le_mul_of_nonneg_left g3 l0
    linarith
  have val : ∀ t : ℕ, (Z : ℝ) * (IA * S * (H + t)) / 32 ≤ ((Z * (IA * S * (H + t)) / 32 + 1 : ℕ) : ℝ) := by
    intro t
    refine le_trans (le_of_eq ?_) (floor_le _ 32)
    push_cast; ring
  have v1 := val 0
  have v2 := val sh
  have eIA : (IA : ℝ) = (b ^ 2 - a ^ 2) * oR := by
    rw [hIA, Nat.cast_sub hmsq.le, ha, hb]; unfold oR; push_cast; ring
  have eS : (S : ℝ) = (a + b + (K₁ + K₂)) * 65536 := by rw [hSd, ha, hb, hK₁, hK₂]; push_cast; ring
  have hIA0 : (0 : ℝ) ≤ IA := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have step : (Z : ℝ) / (4000 * oR ^ 3) * ((b ^ 2 - a ^ 2) * (a + b + (K₁ + K₂)) * (D + (κ - K₁)))
      = (Z : ℝ) * (IA * S * ((D + (κ - K₁)) * 2 ^ 24)) / 32 / unitW := by
    rw [eIA, eS]; unfold unitW
    have e : oR = 65536 * 65536 := by unfold oR; norm_num
    have : oR ^ 5 = oR ^ 3 * (oR * (65536 * 65536)) := by rw [← e]; ring
    rw [this]; field_simp; ring
  rw [step]
  apply div_le_div_of_nonneg_right _ unitW_pos.le
  calc (Z : ℝ) * (IA * S * ((D + (κ - K₁)) * 2 ^ 24)) / 32 ≤ (Z : ℝ) * (IA * S * (H + l * sh)) / 32 := by gcongr
    _ = (1 - l) * ((Z : ℝ) * (IA * S * (H + (0 : ℕ))) / 32) + l * ((Z : ℝ) * (IA * S * (H + sh)) / 32) := by
        push_cast; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left v1 l1) (mul_le_mul_of_nonneg_left v2 l0)

end HubbardFerro.Cert3D
