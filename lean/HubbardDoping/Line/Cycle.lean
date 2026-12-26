-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Line.Weak
public import HubbardDoping.Line.Path

/-! # The line inequality on a cycle -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Line

open scoped BigOperators

/-- The gauge: the product of the phases along the cut cycle, starting at `a`. -/
private def tauu {L : ℕ} (π : ZMod L → ℂ) (a : ZMod L) : ℕ → ℂ
  | 0 => 1
  | n + 1 => π (a + (n : ZMod L)) * tauu π a n

private lemma tauu_norm {L : ℕ} (π : ZMod L → ℂ) (a : ZMod L) (hπ : ∀ n, ‖π n‖ = 1) (n : ℕ) :
    ‖tauu π a n‖ = 1 := by
  induction n with
  | zero => exact norm_one
  | succ n ih =>
    show ‖π (a + (n : ZMod L)) * tauu π a n‖ = 1
    rw [norm_mul, hπ, ih, one_mul]

private lemma tauu_ne {L : ℕ} (π : ZMod L → ℂ) (a : ZMod L) (hπ : ∀ n, ‖π n‖ = 1) (n : ℕ) :
    tauu π a n ≠ 0 := by
  intro h
  have h1 := tauu_norm π a hπ n
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

private lemma val_shift {L : ℕ} (a : ZMod L) (n : ℕ) (hn : n < L) :
    (a + (n : ZMod L) - a).val = n := by
  rw [add_sub_cancel_left]
  exact ZMod.val_cast_of_lt hn

private lemma sum_shift {L : ℕ} [NeZero L] (a : ZMod L) (f : ZMod L → ℝ) :
    ∑ z, f z = ∑ n ∈ Finset.range L, f (a + (n : ZMod L)) := by
  symm
  refine Finset.sum_nbij' (fun n : ℕ => a + (n : ZMod L)) (fun z : ZMod L => (z - a).val) ?_ ?_ ?_ ?_ ?_
  · intro n _
    exact Finset.mem_univ _
  · intro z _
    exact Finset.mem_range.2 (ZMod.val_lt _)
  · intro n hn
    exact val_shift a n (Finset.mem_range.1 hn)
  · intro z _
    show a + (((z - a).val : ℕ) : ZMod L) = z
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · intro n _
    rfl

private lemma sum_shift_mem {L : ℕ} [NeZero L] (a : ZMod L) (S : Finset (ZMod L)) (f : ZMod L → ℝ) :
    ∑ z ∈ S, f z = ∑ n ∈ (Finset.range L).filter (fun n : ℕ => a + (n : ZMod L) ∈ S), f (a + (n : ZMod L)) := by
  have h := sum_shift a (fun z => if z ∈ S then f z else 0)
  rw [Finset.sum_filter, ← h, Finset.sum_ite_mem, Finset.univ_inter]

/-- Part of a sum over the path is at most a sum over the cycle. -/
private lemma sum_path_le {L : ℕ} [NeZero L] (a : ZMod L) (S : Finset (ZMod L)) (f : ZMod L → ℝ)
    (hf : ∀ z, 0 ≤ f z) (T : Finset ℕ) (k : ℕ → ℝ) (hT : ∀ n ∈ T, n < L ∧ a + (n : ZMod L) ∈ S)
    (hk : ∀ n ∈ T, k n = f (a + (n : ZMod L))) : ∑ n ∈ T, k n ≤ ∑ z ∈ S, f z := by
  rw [sum_shift_mem a S f, Finset.sum_congr rfl hk]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hf _)
  intro n hn
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hT n hn).1, (hT n hn).2⟩

private lemma dif_gauge {L : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : ZMod L → ℂ) (a : ZMod L) (hπ : ∀ n, ‖π n‖ = 1) (f : ZMod L → E) (K : ℕ → E) (n : ℕ)
    (h0 : f (a + (n : ZMod L)) = tauu π a n • K n)
    (h1 : f (a + ((n + 1 : ℕ) : ZMod L)) = tauu π a (n + 1) • K (n + 1)) :
    ‖dif π f (a + (n : ZMod L))‖ = ‖K (n + 1) - K n‖ := by
  have e : a + (n : ZMod L) + 1 = a + ((n + 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add, Nat.cast_one, add_assoc]
  have e2 : tauu π a (n + 1) = π (a + (n : ZMod L)) * tauu π a n := rfl
  have e3 : dif π f (a + (n : ZMod L)) =
      (π (a + (n : ZMod L)) * tauu π a n) • (K (n + 1) - K n) := by
    unfold dif
    rw [e, h1, h0, e2, smul_smul, ← smul_sub]
  rw [e3, norm_smul, norm_mul, hπ, tauu_norm π a hπ, one_mul, one_mul]

/-- The case of at least one dropped bond `d`: cut the cycle there and use the path statement. -/
private lemma cut_open {m : ℕ} [NeZero (m + 1)] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : ZMod (m + 1) → ℂ) (g : ZMod (m + 1) → E) (D : Finset (ZMod (m + 1))) (d : ZMod (m + 1))
    (hd : d ∈ D) (hπ : ∀ n, ‖π n‖ = 1) (C : ℝ) (hC : 1 ≤ C) (s : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hp : ∀ (G : ℕ → E) (D' : Finset ℕ), ∃ H : ℕ → E, H 0 = 0 ∧ H m = 0 ∧
      ∑ n ∈ Finset.range m, ‖H (n + 1) - H n‖ ^ 2 ≤
        (1 + δ) * ∑ n ∈ (Finset.range m).filter (· ∉ D'), ‖G (n + 1) - G n‖ ^ 2 +
          C / (δ * s) * ∑ n ∈ (Finset.range (m + 1)).filter
            (fun n => n = 0 ∨ n = m ∨ n ∈ D' ∨ (1 ≤ n ∧ n - 1 ∈ D')), ‖G n‖ ^ 2 ∧
      ∑ n ∈ Finset.range (m + 1), ‖G n - H n‖ ^ 2 ≤ C * s * ∑ n ∈ (Finset.range (m + 1)).filter
            (fun n => n = 0 ∨ n = m ∨ n ∈ D' ∨ (1 ≤ n ∧ n - 1 ∈ D')), ‖G n‖ ^ 2) :
    ∃ h : ZMod (m + 1) → E,
      ∑ n, ‖dif π h n‖ ^ 2 ≤ (1 + δ) * ∑ n ∈ Dᶜ, ‖dif π g n‖ ^ 2 + C / (δ * s) * ∑ n ∈ ends D, ‖g n‖ ^ 2 ∧
      ∑ n, ‖g n - h n‖ ^ 2 ≤ C * s * ∑ n ∈ ends D, ‖g n‖ ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ZMod (m + 1), a = d + 1 := ⟨_, rfl⟩
  have hm0 : (m : ZMod (m + 1)) + 1 = 0 := ZMod.natCast_self' m
  have ham : a + (m : ZMod (m + 1)) = d := by
    rw [ha, add_assoc, add_comm (1 : ZMod (m + 1)), hm0, add_zero]
  obtain ⟨G, hG⟩ : ∃ G : ℕ → E, ∀ n, G n = (tauu π a n)⁻¹ • g (a + (n : ZMod (m + 1))) :=
    ⟨fun n => (tauu π a n)⁻¹ • g (a + (n : ZMod (m + 1))), fun _ => rfl⟩
  have hgG : ∀ n : ℕ, g (a + (n : ZMod (m + 1))) = tauu π a n • G n := by
    intro n
    rw [hG, smul_smul, mul_inv_cancel₀ (tauu_ne π a hπ n), one_smul]
  have hGn : ∀ n : ℕ, ‖G n‖ = ‖g (a + (n : ZMod (m + 1)))‖ := by
    intro n
    rw [hgG n, norm_smul, tauu_norm π a hπ, one_mul]
  obtain ⟨D', hD'⟩ : ∃ D' : Finset ℕ, ∀ n, n ∈ D' ↔ n < m ∧ a + (n : ZMod (m + 1)) ∈ D :=
    ⟨(Finset.range m).filter (fun n : ℕ => a + (n : ZMod (m + 1)) ∈ D), fun n => by
      rw [Finset.mem_filter, Finset.mem_range]⟩
  obtain ⟨H, H0, Hm, h1, h2⟩ := hp G D'
  obtain ⟨h, hh⟩ : ∃ h : ZMod (m + 1) → E, ∀ z, h z = tauu π a (z - a).val • H (z - a).val :=
    ⟨fun z => tauu π a (z - a).val • H (z - a).val, fun _ => rfl⟩
  have hx : ∀ n : ℕ, n < m + 1 → h (a + (n : ZMod (m + 1))) = tauu π a n • H n := by
    intro n hn
    rw [hh, val_shift a n hn]
  have hlast : dif π h (a + (m : ZMod (m + 1))) = 0 := by
    have e : a + (m : ZMod (m + 1)) + 1 = a + ((0 : ℕ) : ZMod (m + 1)) := by
      rw [add_assoc, hm0, Nat.cast_zero]
    unfold dif
    rw [e, hx 0 (Nat.succ_pos m), hx m (Nat.lt_succ_self m), H0, Hm, smul_zero, smul_zero, smul_zero,
      sub_zero]
  have s1 : ∑ z, ‖dif π h z‖ ^ 2 = ∑ n ∈ Finset.range m, ‖H (n + 1) - H n‖ ^ 2 := by
    rw [sum_shift a (fun z => ‖dif π h z‖ ^ 2), Finset.sum_range_succ, hlast, norm_zero,
      zero_pow two_ne_zero, add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    rw [dif_gauge π a hπ h H n (hx n (by omega)) (hx (n + 1) (by omega))]
  have s2 : ∑ n ∈ (Finset.range m).filter (· ∉ D'), ‖G (n + 1) - G n‖ ^ 2 ≤
      ∑ z ∈ Dᶜ, ‖dif π g z‖ ^ 2 := by
    refine sum_path_le a Dᶜ (fun z => ‖dif π g z‖ ^ 2) (fun z => sq_nonneg _) _ _ ?_ ?_
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
      have hn3 := Finset.mem_range.1 hn1
      exact ⟨by omega, Finset.mem_compl.2 fun hc => hn2 ((hD' n).2 ⟨hn3, hc⟩)⟩
    · intro n _
      show ‖G (n + 1) - G n‖ ^ 2 = ‖dif π g (a + (n : ZMod (m + 1)))‖ ^ 2
      rw [dif_gauge π a hπ g G n (hgG n) (hgG (n + 1))]
  have s3 : ∑ n ∈ (Finset.range (m + 1)).filter
      (fun n => n = 0 ∨ n = m ∨ n ∈ D' ∨ (1 ≤ n ∧ n - 1 ∈ D')), ‖G n‖ ^ 2 ≤ ∑ z ∈ ends D, ‖g z‖ ^ 2 := by
    refine sum_path_le a (ends D) (fun z => ‖g z‖ ^ 2) (fun z => sq_nonneg _) _ _ ?_ ?_
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
      refine ⟨Finset.mem_range.1 hn1, ?_⟩
      unfold ends
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hn2 with h | h | h | ⟨h, h'⟩
      · right
        rw [h, Nat.cast_zero, add_zero, ha, add_sub_cancel_right]
        exact hd
      · left
        rw [h, ham]
        exact hd
      · left
        exact ((hD' n).1 h).2
      · right
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel] at h'
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
        exact ((hD' k).1 h').2
    · intro n _
      show ‖G n‖ ^ 2 = ‖g (a + (n : ZMod (m + 1)))‖ ^ 2
      rw [hGn]
  have s4 : ∑ z, ‖g z - h z‖ ^ 2 = ∑ n ∈ Finset.range (m + 1), ‖G n - H n‖ ^ 2 := by
    rw [sum_shift a (fun z => ‖g z - h z‖ ^ 2)]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hx n (Finset.mem_range.1 hn), hgG n, ← smul_sub, norm_smul, tauu_norm π a hπ, one_mul]
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hC0 : 0 ≤ C := by linarith
  refine ⟨h, ?_, ?_⟩
  · rw [s1]
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left s2 (by linarith))
      (mul_le_mul_of_nonneg_left s3 (div_nonneg hC0 (mul_nonneg hδ.le hs0))))
  · rw [s4]
    exact h2.trans (mul_le_mul_of_nonneg_left s3 (mul_nonneg hC0 hs0))

/-- Step 2 of the line inequality: `g` is changed such that it vanishes at the ends of the dropped bonds `D`. -/
theorem dropped_step : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (π : ZMod L → ℂ) (g : ZMod L → E) (D : Finset (ZMod L)) (s : ℕ) (δ : ℝ),
    (∀ n, ‖π n‖ = 1) → 2 ≤ L → 1 ≤ s → 0 < δ → δ ≤ 1 →
    ∃ h : ZMod L → E,
      ∑ n, ‖dif π h n‖ ^ 2 ≤ (1 + δ) * ∑ n ∈ Dᶜ, ‖dif π g n‖ ^ 2 + C / (δ * s) * ∑ n ∈ ends D, ‖g n‖ ^ 2 ∧
      ∑ n, ‖g n - h n‖ ^ 2 ≤ C * s * ∑ n ∈ ends D, ‖g n‖ ^ 2 := by
  obtain ⟨C, hC, hp⟩ := path_step
  refine ⟨C, hC, ?_⟩
  intro L _ E _ _ π g D s δ hπ hL hs hδ hδ1
  rcases D.eq_empty_or_nonempty with hD | ⟨d, hd⟩
  · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hC0 : 0 ≤ C := by linarith
    have hB : 0 ≤ ∑ n ∈ ends D, ‖g n‖ ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
    refine ⟨g, ?_, ?_⟩
    · have hA : 0 ≤ ∑ n, ‖dif π g n‖ ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
      have h2 := mul_nonneg (div_nonneg hC0 (mul_nonneg hδ.le hs0)) hB
      have h3 := mul_nonneg hδ.le hA
      have e : (Dᶜ : Finset (ZMod L)) = Finset.univ := by rw [hD, Finset.compl_empty]
      rw [e]
      linarith
    · have h0 : ∑ n, ‖g n - g n‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [sub_self, norm_zero, zero_pow two_ne_zero]
      rw [h0]
      exact mul_nonneg (mul_nonneg hC0 hs0) hB
  · obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    refine cut_open π g D d hd hπ C hC s δ hδ ?_
    intro G D'
    obtain ⟨H, H0, Hm, _, h1, h2⟩ := hp E G m s δ D' hs hδ hδ1
    exact ⟨H, H0, Hm, h1, h2⟩

/-- The real arithmetic of `line_cycle`; `r` stands for the square root of `Λ`. -/
private lemma line_arith {C₁ C₂ δ w β Λ l s r F A B X Y : ℝ} (h1 : 1 ≤ C₁) (h2 : 1 ≤ C₂) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 8) (hw : 0 < w) (hβ : 0 < β) (hΛ : 0 < Λ) (hl : 0 < l) (hs : 0 < s)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hB : 0 ≤ B) (hsr : 1 / s ≤ r) (hΛs : Λ * s ≤ 2 * r)
    (hrl : r ≤ 1 / l) (hΛl : Λ * l ≤ 1 / l) (hwl : 10 * C₁ * C₂ / δ ^ 2 ≤ w * l)
    (hβr : 10 * C₁ * C₂ / δ ^ 2 * r ≤ β)
    (hX : X ≤ (1 + δ) * ((1 + δ) * F + C₁ / (δ * l) * A) + C₂ / (δ * s) * (2 * B + C₁ * A))
    (hY : Y ≤ 2 * (C₁ * l * A) + 2 * (C₂ * s * (2 * B + C₁ * A))) :
    X + Λ * Y ≤ (1 + 10 * C₁ * C₂ * δ) * (F + w * A + β * B) := by
  have hC1 : 0 < C₁ := by linarith
  have hC2 : 0 < C₂ := by linarith
  have hr : 0 < r := lt_of_lt_of_le (one_div_pos.2 hs) hsr
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ * C₂ := ⟨_, rfl⟩
  have hK1 : C₁ ≤ K := by rw [hK]; nlinarith
  have hK2 : C₂ ≤ K := by rw [hK]; nlinarith
  have hK0 : 0 < K := by linarith
  have eK : 10 * C₁ * C₂ = 10 * K := by rw [hK]; ring
  rw [eK] at hwl hβr ⊢
  rw [div_le_iff₀ hδ2] at hwl
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ2] at hβr
  have hu : 10 * K * (1 / l) ≤ w * δ ^ 2 := by
    rw [mul_one_div, div_le_iff₀ hl]
    linarith
  have hKr : 10 * K * r ≤ w * δ ^ 2 :=
    (mul_le_mul_of_nonneg_left hrl (by linarith)).trans hu
  have hwδ : 0 < w * δ := mul_pos hw hδ
  have hβδ : 0 < β * δ := mul_pos hβ hδ
  have hwδ2 : w * δ ^ 2 ≤ w * δ * (1 / 8) := by
    have := mul_le_mul_of_nonneg_left hδ1.le hwδ.le
    linarith
  have hβδ2 : β * δ ^ 2 ≤ β * δ * (1 / 8) := by
    have := mul_le_mul_of_nonneg_left hδ1.le hβδ.le
    linarith
  -- the coefficients
  obtain ⟨p, hp⟩ : ∃ p, p = C₁ / (δ * l) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = C₂ / (δ * s) := ⟨_, rfl⟩
  rw [← hp, ← hq] at hX
  have hp0 : 0 < p := by rw [hp]; exact div_pos hC1 (mul_pos hδ hl)
  have hq0 : 0 < q := by rw [hq]; exact div_pos hC2 (mul_pos hδ hs)
  have T1 : p ≤ w * δ / 10 := by
    rw [hp, div_le_iff₀ (mul_pos hδ hl)]
    linarith
  have hqδ : q * δ ≤ C₂ * r := by
    have e : q * δ = C₂ * (1 / s) := by
      rw [hq]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hsr hC2.le
  have T2 : C₁ * q ≤ w * δ / 10 := by
    refine le_of_mul_le_mul_right ?_ hδ
    have h := mul_le_mul_of_nonneg_left hqδ hC1.le
    have e : C₁ * (C₂ * r) = K * r := by rw [hK]; ring
    rw [e] at h
    linarith
  have T3 : q ≤ β * δ / 10 := by
    refine le_of_mul_le_mul_right ?_ hδ
    have h := mul_le_mul_of_nonneg_right hK2 hr.le
    linarith
  have T4 : Λ * (2 * (C₁ * l)) ≤ w * δ / 40 := by
    have h := mul_le_mul_of_nonneg_left hΛl hC1.le
    have h' := mul_le_mul_of_nonneg_right hK1 (one_div_pos.2 hl).le
    linarith
  have T5 : Λ * (2 * (C₂ * s * C₁)) ≤ w * δ / 20 := by
    have h := mul_le_mul_of_nonneg_left hΛs hK0.le
    have e : Λ * (2 * (C₂ * s * C₁)) = 2 * (K * (Λ * s)) := by rw [hK]; ring
    rw [e]
    linarith
  have T6 : Λ * (2 * (C₂ * s * 2)) ≤ β * δ / 10 := by
    have h := mul_le_mul_of_nonneg_left hΛs hC2.le
    have h' := mul_le_mul_of_nonneg_right hK2 hr.le
    linarith
  have hcA : (1 + δ) * p + q * C₁ + Λ * (2 * (C₁ * l)) + Λ * (2 * (C₂ * s * C₁)) ≤ w * δ := by
    have h : (1 + δ) * p ≤ 2 * p := mul_le_mul_of_nonneg_right (by linarith) hp0.le
    linarith
  have hcB : q * 2 + Λ * (2 * (C₂ * s * 2)) ≤ β * δ := by linarith
  have hcF : (1 + δ) * (1 + δ) ≤ 1 + 10 * K * δ := by
    have h : 1 * δ ≤ K * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    have h' : δ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    linarith
  have hKδ : 1 * δ ≤ 10 * K * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
  have mA := mul_le_mul_of_nonneg_right hcA hA
  have mB := mul_le_mul_of_nonneg_right hcB hB
  have mF := mul_le_mul_of_nonneg_right hcF hF
  have mA' := mul_le_mul_of_nonneg_right hKδ (mul_nonneg hw.le hA)
  have mB' := mul_le_mul_of_nonneg_right hKδ (mul_nonneg hβ.le hB)
  have mw := mul_nonneg hw.le hA
  have mb := mul_nonneg hβ.le hB
  have mY := mul_le_mul_of_nonneg_left hY hΛ.le
  calc X + Λ * Y ≤ (1 + δ) * ((1 + δ) * F + p * A) + q * (2 * B + C₁ * A) +
        Λ * (2 * (C₁ * l * A) + 2 * (C₂ * s * (2 * B + C₁ * A))) := add_le_add hX mY
    _ = (1 + δ) * (1 + δ) * F +
        ((1 + δ) * p + q * C₁ + Λ * (2 * (C₁ * l)) + Λ * (2 * (C₂ * s * C₁))) * A +
        (q * 2 + Λ * (2 * (C₂ * s * 2))) * B := by ring
    _ ≤ (1 + 10 * K * δ) * F + w * δ * A + β * δ * B := add_le_add (add_le_add mF mA) mB
    _ ≤ (1 + 10 * K * δ) * (F + w * A + β * B) := by linarith

/-- The length `s = ⌈Λ^(-1/2)⌉` and the bounds on `√Λ`. -/
private lemma line_scale {Λ : ℝ} {l : ℕ} (hΛ : 0 < Λ) (hl : 2 ≤ l) (h : Λ * (l : ℝ) ^ 2 ≤ 1) :
    ∃ s : ℕ, 1 ≤ s ∧ 1 / (s : ℝ) ≤ Real.sqrt Λ ∧ Λ * s ≤ 2 * Real.sqrt Λ ∧
      Real.sqrt Λ ≤ 1 / (l : ℝ) ∧ Λ * l ≤ 1 / (l : ℝ) := by
  have hr : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ
  have hrr : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt hΛ.le
  obtain ⟨r, hrd⟩ : ∃ r, r = Real.sqrt Λ := ⟨_, rfl⟩
  rw [← hrd] at hr hrr ⊢
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hrl : r * l ≤ 1 := by
    by_contra hc
    have hc' : 1 < r * l := not_le.1 hc
    have e : (r * l) * (r * l) = Λ * (l : ℝ) ^ 2 := by rw [← hrr]; ring
    have h3 : 1 * 1 < (r * l) * (r * l) := mul_lt_mul'' hc' hc' zero_le_one zero_le_one
    linarith
  have hr1 : r ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hl2 hr.le
    linarith
  have hinv : 0 < 1 / r := one_div_pos.2 hr
  have hc1 : 1 / r ≤ (⌈1 / r⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈1 / r⌉₊ : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one hinv.le
  refine ⟨⌈1 / r⌉₊, Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hinv).ne', ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (lt_of_lt_of_le hinv hc1)]
    rw [div_le_iff₀ hr] at hc1
    linarith
  · have h3 := mul_le_mul_of_nonneg_left hc2.le hΛ.le
    have e : Λ * (1 / r + 1) = r + r * r := by
      rw [← hrr]
      field_simp
    have h4 := mul_le_mul_of_nonneg_left hr1 hr.le
    linarith
  · rw [le_div_iff₀ hl0]
    exact hrl
  · rw [le_div_iff₀ hl0]
    linarith

private lemma dist_sq_le {E : Type} [NormedAddCommGroup E] (x y z : E) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  have e : x - z = (y - z) - (y - x) := by abel
  have h : ‖x - z‖ ≤ ‖y - z‖ + ‖y - x‖ := by
    rw [e]
    exact norm_sub_le _ _
  have h2 := mul_self_le_mul_self (norm_nonneg (x - z)) h
  have h3 := sq_nonneg (‖y - z‖ - ‖y - x‖)
  linarith

/-- The line inequality on a cycle, with the comparison function written out: weak bonds `W` at mutual distance at
least `l` that count only with the weight `w`, and an arbitrary set `D` of dropped bonds whose ends cost `β`. -/
theorem line_cycle : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (L : ℕ) [NeZero L] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (π : ZMod L → ℂ) (g : ZMod L → E) (W D : Finset (ZMod L)) (l : ℕ)
    (δ w β Λ₀ : ℝ), (∀ n, ‖π n‖ = 1) → 2 ≤ l → 4 * l ≤ L → 0 < δ → δ < 1 / 8 → 0 < w → w ≤ 1 → 0 < β →
    0 < Λ₀ → Disjoint W D → Separated l W →
    C₀ / δ ^ 2 ≤ w * l → Λ₀ * (l : ℝ) ^ 2 ≤ 1 → C₀ / δ ^ 2 * Real.sqrt Λ₀ ≤ β →
    ∃ h : ZMod L → E, ∑ n, ‖dif π h n‖ ^ 2 + Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 ≤
      (1 + C₀ * δ) * (∑ n ∈ (W ∪ D)ᶜ, ‖dif π g n‖ ^ 2 + w * ∑ n ∈ W, ‖dif π g n‖ ^ 2 +
        β * ∑ n ∈ ends D, ‖g n‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hweak⟩ := weak_step
  obtain ⟨C₂, hC₂, hdrop⟩ := dropped_step
  refine ⟨10 * C₁ * C₂, ?_, ?_⟩
  · have h := mul_le_mul hC₁ hC₂ zero_le_one (by linarith)
    linarith
  intro L _ E _ _ π g W D l δ w β Λ₀ hπ hl hlL hδ hδ1 hw _ hβ hΛ hWD hsep hwl hΛl hβr
  have hδ' : δ ≤ 1 := by linarith
  obtain ⟨g₁, hz, w1, w2, w3⟩ := hweak L E π g W D l δ hπ hl hlL hδ hδ' hWD hsep
  obtain ⟨s, hs, sc1, sc2, sc3, sc4⟩ := line_scale hΛ hl hΛl
  obtain ⟨h, d1, d2⟩ := hdrop L E π g₁ D s δ hπ (by omega) hs hδ hδ'
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have hC1 : 0 < C₁ := by linarith
  have hC2 : 0 < C₂ := by linarith
  have hsum : ∑ n ∈ (W ∪ D)ᶜ, ‖dif π g₁ n‖ ^ 2 = ∑ n ∈ Dᶜ, ‖dif π g₁ n‖ ^ 2 := by
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      exact Finset.mem_compl.2 fun hc => Finset.mem_compl.1 hn (Finset.mem_union_right W hc)
    · intro n hn hn'
      have hnW : n ∈ W := by
        by_contra hc
        refine hn' (Finset.mem_compl.2 fun hu => ?_)
        rcases Finset.mem_union.1 hu with h3 | h3
        · exact hc h3
        · exact Finset.mem_compl.1 hn h3
      rw [hz n hnW, norm_zero, zero_pow two_ne_zero]
  rw [← hsum] at d1
  have hY : ∑ n, ‖g n - h n‖ ^ 2 ≤
      2 * ∑ n, ‖g₁ n - g n‖ ^ 2 + 2 * ∑ n, ‖g₁ n - h n‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => dist_sq_le (g n) (g₁ n) (h n)
  refine ⟨h, line_arith hC₁ hC₂ hδ hδ1 hw hβ hΛ hl0 hs0 (Finset.sum_nonneg fun n _ => sq_nonneg _)
    (Finset.sum_nonneg fun n _ => sq_nonneg _) (Finset.sum_nonneg fun n _ => sq_nonneg _)
    sc1 sc2 sc3 sc4 hwl hβr ?_ ?_⟩
  · exact d1.trans (add_le_add (mul_le_mul_of_nonneg_left w1 (by linarith))
      (mul_le_mul_of_nonneg_left w3 (div_nonneg hC2.le (mul_pos hδ hs0).le)))
  · refine hY.trans (add_le_add (mul_le_mul_of_nonneg_left w2 (by norm_num))
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact d2.trans (mul_le_mul_of_nonneg_left w3 (mul_pos hC2 hs0).le)

end HubbardDoping.Line
