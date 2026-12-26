-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.LineGood
public import HubbardPlane.Body.LineBad

/-! # The sums over the torus and over the scales (Appendix F) -/

@[expose] public section

noncomputable section

namespace HubbardPlane.Ln

open HubbardDoping.Spin HubbardDoping.Body Finset
open scoped ComplexConjugate

/-! ### The mean over the scales -/

lemma avg_mono (n₀ s₀ : ℕ) {φ ψ : ℕ → ℝ} (h : ∀ s, s₀ ≤ s → s < 2 ^ n₀ * s₀ → φ s ≤ ψ s) :
    scaleAvg n₀ s₀ φ ≤ scaleAvg n₀ s₀ ψ := by
  unfold scaleAvg
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => ?_) (by positivity))
    (by positivity)
  obtain ⟨h1, h2⟩ := mem_Ico.1 hs
  have h3 : 1 * s₀ ≤ 2 ^ i * s₀ := Nat.mul_le_mul_right _ Nat.one_le_two_pow
  have h4 : 2 ^ (i + 1) * s₀ ≤ 2 ^ n₀ * s₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (mem_range.1 hi))
  exact h s (by omega) (by omega)

lemma avg_split (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (A : ℝ) {ι : Type*} (I : Finset ι) (c : ι → ℝ) (φ : ι → ℕ → ℝ) :
    scaleAvg n₀ s₀ (fun s => A + ∑ x ∈ I, c x * φ x s) = A + ∑ x ∈ I, c x * scaleAvg n₀ s₀ (φ x) := by
  have hn' : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : n₀ ≠ 0)
  have hs' : (s₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : s₀ ≠ 0)
  have h1 : ∀ i ∈ range n₀, 1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), (A + ∑ x ∈ I, c x * φ x s) =
      A + ∑ x ∈ I, c x * (1 / ((2 : ℝ) ^ i * s₀) * ∑ s ∈ Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), φ x s) := by
    intro i _
    have h3 : 2 ^ (i + 1) * s₀ - 2 ^ i * s₀ = 2 ^ i * s₀ := by
      have : 2 ^ (i + 1) * s₀ = 2 ^ i * s₀ + 2 ^ i * s₀ := by ring
      omega
    rw [sum_add_distrib, sum_const, Nat.card_Ico, h3, nsmul_eq_mul, sum_comm, mul_add]
    congr 1
    · push_cast; field_simp
    · rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum]; ring
  unfold scaleAvg
  rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm, mul_add]
  congr 1
  · field_simp
  · rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]; ring

/-! ### Maximal functions with the weight `r̂⁻²` -/

/-- The maximal inequality with the weight `max(r, s₀)⁻²`. -/
lemma max_hat {C : ℝ} (hC : ∀ (L : ℕ) [NeZero L] (a : Fin 2) (u : T2 L → ℝ) (r : T2 L → ℕ), (∀ x, 0 ≤ u x) →
      (∀ x, 1 ≤ r x ∧ 2 * r x + 1 ≤ L) →
      ∑ x, (1 / (r x : ℝ) * ∑ i ∈ range (2 * r x + 1), u (stp a (bk a x (r x)) i)) ^ 2 ≤ C * ∑ x, u x ^ 2)
    {L : ℕ} [NeZero L] (a : Fin 2) (u : T2 L → ℝ) (hu : ∀ x, 0 ≤ u x) (r ρ : T2 L → ℕ) (s₀ : ℕ)
    (h1 : ∀ x, 1 ≤ ρ x) (h2 : ∀ x, 2 * ρ x + 1 ≤ L) (h3 : ∀ x, ρ x ≤ 2 * max (r x) s₀) :
    ∑ x, 1 / ((max (r x) s₀ : ℕ) : ℝ) ^ 2 * (∑ i ∈ range (2 * ρ x + 1), u (stp a (bk a x (ρ x)) i)) ^ 2 ≤ 4 * C * ∑ x, u x ^ 2 := by
  have h := hC L a u ρ hu fun x => ⟨h1 x, h2 x⟩
  calc _ ≤ ∑ x, 4 * (1 / (ρ x : ℝ) * ∑ i ∈ range (2 * ρ x + 1), u (stp a (bk a x (ρ x)) i)) ^ 2 := by
        refine sum_le_sum fun x _ => ?_
        have e1 : (0 : ℝ) < ρ x := by exact_mod_cast h1 x
        have e2 : (ρ x : ℝ) ≤ 2 * ((max (r x) s₀ : ℕ) : ℝ) := by exact_mod_cast h3 x
        have e3 : (0 : ℝ) < ((max (r x) s₀ : ℕ) : ℝ) := by linarith
        have e4 : 1 / ((max (r x) s₀ : ℕ) : ℝ) ^ 2 ≤ 4 * (1 / (ρ x : ℝ)) ^ 2 := by
          rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right e4 (sq_nonneg _)
    _ = 4 * ∑ x, (1 / (ρ x : ℝ) * ∑ i ∈ range (2 * ρ x + 1), u (stp a (bk a x (ρ x)) i)) ^ 2 := by rw [mul_sum]
    _ ≤ 4 * (C * ∑ x, u x ^ 2) := by linarith
    _ = _ := by ring

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- A function on the bonds across walls is distributed over `l` sites. -/
lemma smear {l : ℕ} (hl : 1 ≤ l) (a : Fin 2) (u : T2 L → ℝ) (hu : ∀ x, 0 ≤ u x) (x : T2 L) (ρ : ℕ) :
    ∑ i ∈ range (2 * ρ + 1), u (stp a (bk a x ρ) i) ≤
      ∑ i ∈ range (2 * (ρ + l) + 1), 1 / (l : ℝ) * ∑ k ∈ range l, u (stp a (stp a (bk a x (ρ + l)) i) k) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hz : stp a (bk a x (ρ + l)) l = bk a x ρ := by
    simp only [stp, bk, Nat.cast_add, Pi.single_add]; abel
  set z := bk a x (ρ + l) with hzd
  have h : ∀ k ∈ range l, ∑ i ∈ range (2 * ρ + 1), u (stp a (bk a x ρ) i) ≤ ∑ i ∈ range (2 * (ρ + l) + 1), u (stp a (stp a z i) k) := by
    intro k hk
    have hk' := mem_range.1 hk
    calc _ = ∑ i ∈ range (2 * ρ + 1), u (stp a (stp a z (l - k + i)) k) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← hz, stp_add, stp_add]; congr 2; omega
      _ ≤ ∑ i ∈ range (l - k), u (stp a (stp a z i) k) + ∑ i ∈ range (2 * ρ + 1), u (stp a (stp a z (l - k + i)) k) :=
          le_add_of_nonneg_left (sum_nonneg fun _ _ => hu _)
      _ = ∑ i ∈ range (l - k + (2 * ρ + 1)), u (stp a (stp a z i) k) := (sum_range_add _ _ _).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => hu _
  have h2 := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul, sum_comm] at h2
  rw [← mul_sum, one_div, le_inv_mul_iff₀ hl0]
  exact h2

namespace Dat

variable {d : Dat L}

/-- The energies on all lines in the direction of `d`. -/
def EgS (d : Dat L) : ℝ := ∑ x, d.gS x ^ 2
def EgW (d : Dat L) : ℝ := ∑ x, d.gW x ^ 2
def EjW (d : Dat L) : ℝ := ∑ x, d.jW x ^ 2
def EnW (d : Dat L) : ℝ := ∑ x, d.nW x ^ 2
def EnS (d : Dat L) : ℝ := ∑ x, d.nS x ^ 2
def EnK (d : Dat L) : ℝ := ∑ x, d.nK x ^ 2
def Emk (d : Dat L) : ℝ := ∑ x, d.mrk x

lemma EgS_nonneg : 0 ≤ d.EgS := sum_nonneg fun _ _ => sq_nonneg _
lemma EgW_nonneg : 0 ≤ d.EgW := sum_nonneg fun _ _ => sq_nonneg _
lemma EjW_nonneg : 0 ≤ d.EjW := sum_nonneg fun _ _ => sq_nonneg _
lemma EnW_nonneg : 0 ≤ d.EnW := sum_nonneg fun _ _ => sq_nonneg _
lemma EnS_nonneg : 0 ≤ d.EnS := sum_nonneg fun _ _ => sq_nonneg _
lemma EnK_nonneg : 0 ≤ d.EnK := sum_nonneg fun _ _ => sq_nonneg _
lemma Emk_nonneg : 0 ≤ d.Emk := sum_nonneg fun _ _ => d.mrk_nonneg _

omit [NeZero L] in
lemma gW_wall (x : T2 L) (h : cellIdx d.l d.v x = cellIdx d.l d.v (x + ee d.a)) : d.gW x = 0 := by
  unfold gW; rw [ite_eq_right fun hw => hw.1 h]
omit [NeZero L] in
lemma nK_wall (x : T2 L) (h : cellIdx d.l d.v x = cellIdx d.l d.v (x + ee d.a)) : d.nK x = 0 := by
  unfold nK; rw [ite_eq_right fun hw => hw.1 h]

/-- The window around `x` with the radius `s` is bad. -/
def Bad (d : Dat L) (δ : ℝ) (x : T2 L) (s : ℕ) : Prop := ¬d.Good δ (bk d.a x s) (2 * s)

omit [NeZero L] in
/-- If a pair is not good, the windows around both points are bad. -/
lemma bad_of_pair {δ : ℝ} {x : T2 L} {s : ℕ} (h : ¬d.Good δ x s) : d.Bad δ x s ∧ d.Bad δ (stp d.a x s) s := by
  constructor
  · intro hg
    have := hg.mono s s (by omega)
    rw [stp_bk] at this
    exact h this
  · intro hg
    have := hg.mono 0 s (by omega)
    rw [stp_zero] at this
    have e : bk d.a (stp d.a x s) s = x := by simp [stp, bk]
    rw [e] at this
    exact h this

lemma sq2_Fg (x : T2 L) : sq2 (d.Fg x) = ‖d.g x‖ ^ 2 := by
  have h := sq2_unit (d.cb_unit x)
  rw [sq2_two]
  unfold Fg
  rw [norm_mul, norm_mul]
  unfold cb at h
  linear_combination ‖d.g x‖ ^ 2 * h

lemma sq2_sub (u v : Fin 2 → ℂ) : sq2 (u - v) ≤ 2 * sq2 u + 2 * sq2 v := by
  have h : ∀ p q : ℂ, ‖p - q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
    intro p q
    have := norm_sub_le p q
    nlinarith [norm_nonneg (p - q), norm_nonneg p, norm_nonneg q, sq_nonneg (‖p‖ - ‖q‖)]
  rw [sq2_two, sq2_two, sq2_two, Pi.sub_apply, Pi.sub_apply]
  linarith [h (u 0) (v 0), h (u 1) (v 1)]

open Classical in
/-- **The pairs with the distance `s`.** -/
theorem pairs_sum (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκδ : d.κ ≤ δ) (s : ℕ) (hs : d.l ≤ s) :
    torQ δ d.cb d.Fg d.a s ≤
      (1 + 1000 * δ) * (d.EgS + alpha0 * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) +
        ∑ x, 4 * ‖d.g x‖ ^ 2 * (if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) := by
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have ha : (0 : ℝ) ≤ alpha0 := by unfold alpha0; norm_num
  set Rg : T2 L → ℝ := fun x =>
    (1 + 1000 * δ) * ((∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 + alpha0 * (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
      200000 / δ * ((∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + δ ^ 2 / d.l * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 +
        (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 + d.hW x + d.hW (stp d.a x s)) with hRg
  have hRg0 : ∀ x, 0 ≤ Rg x := by
    intro x
    have h1 := d.hW_nonneg x
    have h2 := d.hW_nonneg (stp d.a x s)
    have h3 : 0 ≤ ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [hRg]
    positivity
  set fB : T2 L → ℝ := fun x => if d.Bad δ x s then 2 * ‖d.g x‖ ^ 2 else 0 with hfB
  have hfB0 : ∀ x, 0 ≤ fB x := by intro x; simp only [hfB]; split_ifs <;> positivity
  -- one pair
  have one : ∀ x, formXY δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤
      Rg x + fB x + fB (stp d.a x s) := by
    intro x
    by_cases hg : d.Good δ x s
    · have h1 := good_point_two hl hL hb hκ hδ hδ1 hκδ x s hg
      have h2 : (∑ i ∈ range s, d.tn (stp d.a x i)) ^ 2 ≤ δ ^ 2 / d.l * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := by
        have h3 := tn_window hl hL x (range s)
        have h4 : ∑ i ∈ range s, d.ta (stp d.a x i) ≤ δ ^ 2 := by
          refine le_trans ?_ hg.2.1
          calc _ = ∑ i ∈ range s, d.ta (stp d.a (bk d.a x (4 * d.l)) (4 * d.l + i)) := sum_congr rfl fun i _ => by rw [stp_bk_add]
            _ ≤ ∑ i ∈ range (4 * d.l), d.ta (stp d.a (bk d.a x (4 * d.l)) i) +
                ∑ i ∈ range s, d.ta (stp d.a (bk d.a x (4 * d.l)) (4 * d.l + i)) :=
                le_add_of_nonneg_left (sum_nonneg fun _ _ => d.ta_nonneg _)
            _ = ∑ i ∈ range (4 * d.l + s), d.ta (stp d.a (bk d.a x (4 * d.l)) i) := (sum_range_add _ _ _).symm
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => d.ta_nonneg _
        have h5 : 0 ≤ ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        rw [div_mul_eq_mul_div, le_div_iff₀ hl0, mul_comm]
        exact h3.trans (mul_le_mul_of_nonneg_right h4 h5)
      have h6 : formXY δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤ Rg x := by
        refine h1.trans ?_
        simp only [hRg]
        gcongr
      linarith [hfB0 x, hfB0 (stp d.a x s)]
    · obtain ⟨b1, b2⟩ := bad_of_pair hg
      have h1 := (formXY_le δ (d.cb_unit x) (d.cb_unit (stp d.a x s)) (d.Fg (stp d.a x s) - d.Fg x)).trans (sq2_sub _ _)
      rw [sq2_Fg, sq2_Fg] at h1
      have e1 : fB x = 2 * ‖d.g x‖ ^ 2 := ite_eq_left b1
      have e2 : fB (stp d.a x s) = 2 * ‖d.g (stp d.a x s)‖ ^ 2 := ite_eq_left b2
      linarith [hRg0 x]
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset (T2 L))) => one x
  rw [sum_add_distrib, sum_add_distrib, sum_stp d.a fB s] at hsum
  -- the sums over the torus
  have hRs : ∑ x, Rg x ≤ (s : ℝ) ^ 2 * ((1 + 1000 * δ) * (d.EgS + alpha0 * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW))) := by
    have t1 := window_sq d.a d.gS s
    have t2 := window_sq d.a d.jW s
    have t3 := wall_window_sq (by omega) hL d.v d.a d.gW gW_wall s hs
    have t4 := sum_window d.a (fun x => d.nW x ^ 2) s
    have t5 := window_sq d.a d.nS s
    have t6 := wall_window_sq (by omega) hL d.v d.a d.nK nK_wall s hs
    have t7 := sum_stp d.a d.hW s
    have t8 : ∑ x, d.hW x = (d.l : ℝ) ^ 2 * d.EjW + d.EnW := by
      unfold hW EjW EnW; rw [sum_add_distrib, mul_sum]
    have e : ∑ x, Rg x = (1 + 1000 * δ) * (∑ x, (∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 +
          alpha0 * ∑ x, (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
        200000 / δ * (∑ x, (∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + δ ^ 2 / d.l * ∑ x, ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 +
          ∑ x, (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + ∑ x, (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 +
          ∑ x, d.hW x + ∑ x, d.hW (stp d.a x s)) := by
      simp only [hRg, sum_add_distrib, ← mul_sum]
    rw [e, t4, t7, t8]
    calc _ ≤ (1 + 1000 * δ) * ((s : ℝ) ^ 2 * d.EgS + alpha0 * ((s : ℝ) ^ 2 * d.EjW)) +
          200000 / δ * (3 * (s : ℝ) ^ 2 / d.l * d.EgW + δ ^ 2 / d.l * (s * d.EnW) + (s : ℝ) ^ 2 * d.EnS +
            3 * (s : ℝ) ^ 2 / d.l * d.EnK + ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) + ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) := by
          unfold EgS EjW EgW EnW EnS EnK
          gcongr
      _ = _ := by field_simp; ring
  have hfin : torQ δ d.cb d.Fg d.a s = 1 / (s : ℝ) ^ 2 *
      ∑ x, formXY δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) := rfl
  have hB : ∑ x, 4 * ‖d.g x‖ ^ 2 * (if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) = 1 / (s : ℝ) ^ 2 * (∑ x, fB x + ∑ x, fB x) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [hfB]
    split_ifs <;> ring
  rw [hfin, hB]
  calc _ ≤ 1 / (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 * ((1 + 1000 * δ) * (d.EgS + alpha0 * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW))) + (∑ x, fB x + ∑ x, fB x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by rw [mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]

open Classical in
/-- **Lemma F.2**, with the mean over the scales. -/
theorem bad_sum : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (d : Dat L) (δ : ℝ) (n₀ s₀ : ℕ), 5 ≤ d.l → 1 ≤ d.b → 0 ≤ d.κ → d.κ ≤ 1 →
    0 < δ → δ ≤ 1 → 1 ≤ n₀ → 5 * d.l ≤ s₀ → 2 ^ (n₀ + 3) * s₀ ≤ L →
    (∀ x, d.Dr x → (d.g x = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω x) ∧
      (d.g (x + ee d.a) = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω (x + ee d.a))) →
    ∑ x, 4 * ‖d.g x‖ ^ 2 * scaleAvg n₀ s₀ (fun s => if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) ≤
      C / (n₀ * δ ^ 2) * (d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk +
        1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) := by
  obtain ⟨C, hC, hmax⟩ := maximal_tor
  refine ⟨32 * (400 * (4 * C * 12) + 400 * (4 * C * 6) + 2 * 24 + 4000 * 24) + 1, by linarith [mul_pos (show (0:ℝ) < 1 by norm_num) hC], ?_⟩
  intro L _ d δ n₀ s₀ hl hb hκ hκ1 hδ hδ1 hn hls hLL hmark
  have hs1 : 1 ≤ s₀ := by omega
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs1
  have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn
  have hp2 : 2 ≤ 2 ^ n₀ := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by norm_num) hn
  have hLs : 8 * (2 ^ n₀ * s₀) ≤ L := by
    have : 2 ^ (n₀ + 3) * s₀ = 8 * (2 ^ n₀ * s₀) := by ring
    omega
  have hs2 : 2 * s₀ ≤ 2 ^ n₀ * s₀ := Nat.mul_le_mul_right _ hp2
  have hL : 2 * d.l ≤ L := by omega
  -- the smallest bad radius
  set BB : T2 L → Prop := fun x => ∃ r, r < 2 ^ n₀ * s₀ ∧ d.Bad δ x r with hBB
  set r : T2 L → ℕ := fun x => if h : BB x then Nat.find h else 0 with hr
  have hr1 : ∀ x, r x < 2 ^ n₀ * s₀ := by
    intro x
    simp only [hr]
    split_ifs with h
    · exact (Nat.find_spec h).1
    · omega
  have hr2 : ∀ x, BB x → d.Bad δ x (r x) := by
    intro x h
    simp only [hr]
    rw [dite_eq_left h]
    exact (Nat.find_spec h).2
  have hr3 : ∀ x s, s < 2 ^ n₀ * s₀ → d.Bad δ x s → BB x ∧ r x ≤ s := by
    intro x s h1 h2
    have h : BB x := ⟨s, h1, h2⟩
    refine ⟨h, ?_⟩
    simp only [hr]
    rw [dite_eq_left h]
    exact Nat.find_min' h ⟨h1, h2⟩
  set m : T2 L → ℝ := fun x => ((max (r x) s₀ : ℕ) : ℝ) with hm
  have hm0 : ∀ x, 0 < m x := by intro x; simp only [hm]; exact_mod_cast (by omega : 0 < max (r x) s₀)
  set z : T2 L → T2 L := fun x => bk d.a x (r x + 4 * d.l) with hz
  set W : T2 L → Finset ℕ := fun x => range (2 * (r x + 4 * d.l) + 1) with hW
  -- one site
  have one : ∀ x, 4 * ‖d.g x‖ ^ 2 * scaleAvg n₀ s₀ (fun s => if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) ≤
      32 / (n₀ * δ ^ 2) * (1 / m x ^ 2 * (400 * (∑ i ∈ W x, d.uS (stp d.a (z x) i)) ^ 2 + 400 * (∑ i ∈ W x, d.uK (stp d.a (z x) i)) ^ 2 +
        2 * ∑ i ∈ W x, d.mrk (stp d.a (z x) i) + 4000 / d.l * ∑ i ∈ W x, d.hB (stp d.a (z x) i))) := by
    intro x
    have q1 : 0 ≤ ∑ i ∈ W x, d.mrk (stp d.a (z x) i) := sum_nonneg fun _ _ => d.mrk_nonneg _
    have q2 : 0 ≤ ∑ i ∈ W x, d.hB (stp d.a (z x) i) := sum_nonneg fun _ _ => d.hB_nonneg _
    have q3 := hm0 x
    by_cases hB : BB x
    · have h1 : scaleAvg n₀ s₀ (fun s => if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) ≤ 8 / n₀ * (1 / m x ^ 2) := by
        refine (avg_mono n₀ s₀ fun s _ h2 => ?_).trans (scale_tail n₀ s₀ hs1 (r x))
        by_cases hb' : d.Bad δ x s
        · rw [ite_eq_left hb', ite_eq_left (hr3 x s h2 hb').2]
        · rw [ite_eq_right hb']; split_ifs <;> positivity
      have h2 := bad_point hl hL hb hκ hκ1 hδ hδ1 hmark x (r x) (hr2 x hB)
      calc _ ≤ 4 * ‖d.g x‖ ^ 2 * (8 / n₀ * (1 / m x ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 32 / (n₀ * δ ^ 2) * (1 / m x ^ 2 * (δ ^ 2 * ‖d.g x‖ ^ 2)) := by field_simp; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    · have h1 : scaleAvg n₀ s₀ (fun s => if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) ≤ 0 := by
        have h2 := avg_mono n₀ s₀ (φ := fun s => if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) (ψ := fun _ => 0) fun s _ h2 => by
          have : ¬d.Bad δ x s := fun hb' => hB (hr3 x s h2 hb').1
          rw [ite_eq_right this]
        refine h2.trans (le_of_eq ?_)
        simp [scaleAvg]
      have h3 : 4 * ‖d.g x‖ ^ 2 * scaleAvg n₀ s₀ (fun s => if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
      refine h3.trans (by positivity)
  -- the four sums
  have hρ : ∀ x, r x + 4 * d.l ≤ 2 * max (r x) s₀ := fun x => by omega
  have hρ' : ∀ x, r x + 4 * d.l + d.l ≤ 2 * max (r x) s₀ := fun x => by omega
  have S1 : ∑ x, 1 / m x ^ 2 * (∑ i ∈ W x, d.uS (stp d.a (z x) i)) ^ 2 ≤ 4 * C * ∑ x, d.uS x ^ 2 :=
    max_hat hmax d.a d.uS d.uS_nonneg r (fun x => r x + 4 * d.l) s₀ (fun x => by omega) (fun x => by have := hr1 x; omega) hρ
  have S2 : ∑ x, 1 / m x ^ 2 * (∑ i ∈ W x, d.uK (stp d.a (z x) i)) ^ 2 ≤ 4 * C * (3 / d.l * ∑ x, d.uK x ^ 2) := by
    set ψ : T2 L → ℝ := fun y => 1 / (d.l : ℝ) * ∑ k ∈ range d.l, d.uK (stp d.a y k) with hψ
    have hψ0 : ∀ y, 0 ≤ ψ y := fun y => mul_nonneg (by positivity) (sum_nonneg fun _ _ => d.uK_nonneg _)
    have h1 := max_hat hmax d.a ψ hψ0 r (fun x => r x + 4 * d.l + d.l) s₀ (fun x => by omega) (fun x => by have := hr1 x; omega) hρ'
    have h2 : ∑ y, ψ y ^ 2 ≤ 3 / d.l * ∑ x, d.uK x ^ 2 := by
      have h3 := wall_window_sq (by omega) hL d.v d.a d.uK (fun x h => by unfold uK; rw [gW_wall x h, nK_wall x h, add_zero]) d.l le_rfl
      calc _ = 1 / (d.l : ℝ) ^ 2 * ∑ x, (∑ i ∈ range d.l, d.uK (stp d.a x i)) ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun y _ => by simp only [hψ]; rw [mul_pow, div_pow, one_pow]
        _ ≤ 1 / (d.l : ℝ) ^ 2 * (3 * (d.l : ℝ) ^ 2 / d.l * ∑ x, d.uK x ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by field_simp
    refine (sum_le_sum fun x _ => ?_).trans (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    have h4 := smear (l := d.l) (by omega) d.a d.uK d.uK_nonneg x (r x + 4 * d.l)
    have h5 : 0 ≤ ∑ i ∈ W x, d.uK (stp d.a (z x) i) := sum_nonneg fun _ _ => d.uK_nonneg _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h4 2) (by positivity)
  have S3 : ∑ x, 1 / m x ^ 2 * ∑ i ∈ W x, d.mrk (stp d.a (z x) i) ≤ 24 / s₀ * d.Emk :=
    hat_count d.a d.mrk d.mrk_nonneg s₀ hs1 r (fun x => r x + 4 * d.l) hρ
  have S4 : ∑ x, 1 / m x ^ 2 * ∑ i ∈ W x, d.hB (stp d.a (z x) i) ≤ 24 / s₀ * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) := by
    have h1 := hat_count d.a d.hB d.hB_nonneg s₀ hs1 r (fun x => r x + 4 * d.l) hρ
    have h2 : ∑ x, d.hB x = (d.l : ℝ) ^ 2 * d.EjW + d.EnW := by unfold hB EjW EnW; rw [sum_add_distrib, mul_sum]
    rwa [h2] at h1
  have T1 : ∑ x, d.uS x ^ 2 ≤ 12 * (d.EgS + d.EjW + d.EnS) := by
    unfold EgS EjW EnS
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold uS
    nlinarith [sq_nonneg (d.gS x - 2 * d.jW x), sq_nonneg (d.gS x - d.nS x), sq_nonneg (2 * d.jW x - d.nS x), sq_nonneg (d.gS x), sq_nonneg (d.nS x)]
  have T2' : ∑ x, d.uK x ^ 2 ≤ 2 * (d.EgW + d.EnK) := by
    unfold EgW EnK
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold uK
    nlinarith [sq_nonneg (d.gW x - d.nK x)]
  refine (sum_le_sum fun x _ => one x).trans ?_
  have e : ∑ x, 32 / (n₀ * δ ^ 2) * (1 / m x ^ 2 * (400 * (∑ i ∈ W x, d.uS (stp d.a (z x) i)) ^ 2 + 400 * (∑ i ∈ W x, d.uK (stp d.a (z x) i)) ^ 2 +
        2 * ∑ i ∈ W x, d.mrk (stp d.a (z x) i) + 4000 / d.l * ∑ i ∈ W x, d.hB (stp d.a (z x) i))) =
      32 / (n₀ * δ ^ 2) * (400 * ∑ x, 1 / m x ^ 2 * (∑ i ∈ W x, d.uS (stp d.a (z x) i)) ^ 2 +
        400 * ∑ x, 1 / m x ^ 2 * (∑ i ∈ W x, d.uK (stp d.a (z x) i)) ^ 2 +
        2 * ∑ x, 1 / m x ^ 2 * ∑ i ∈ W x, d.mrk (stp d.a (z x) i) +
        4000 / d.l * ∑ x, 1 / m x ^ 2 * ∑ i ∈ W x, d.hB (stp d.a (z x) i)) := by
    rw [← mul_sum]
    congr 1
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e]
  have p1 := d.EgS_nonneg
  have p2 := d.EjW_nonneg
  have p3 := d.EnS_nonneg
  have p4 : 0 ≤ 1 / (d.l : ℝ) * (d.EgW + d.EnK) := mul_nonneg (by positivity) (add_nonneg EgW_nonneg EnK_nonneg)
  have p5 : 0 ≤ 1 / (s₀ : ℝ) * d.Emk := mul_nonneg (by positivity) Emk_nonneg
  have p6 : 0 ≤ 1 / (s₀ * d.l : ℝ) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) p2) EnW_nonneg)
  set X := d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk +
        1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) with hX
  have U1 : 4 * C * ∑ x, d.uS x ^ 2 ≤ 4 * C * 12 * X := by
    calc _ ≤ 4 * C * (12 * (d.EgS + d.EjW + d.EnS)) := mul_le_mul_of_nonneg_left T1 (by positivity)
      _ ≤ 4 * C * (12 * X) := by gcongr; linarith
      _ = _ := by ring
  have U2 : 4 * C * (3 / d.l * ∑ x, d.uK x ^ 2) ≤ 4 * C * 6 * X := by
    calc _ ≤ 4 * C * (3 / d.l * (2 * (d.EgW + d.EnK))) := by gcongr
      _ = 4 * C * (6 * (1 / d.l * (d.EgW + d.EnK))) := by ring
      _ ≤ 4 * C * (6 * X) := by gcongr; linarith
      _ = _ := by ring
  have U3 : 24 / (s₀ : ℝ) * d.Emk ≤ 24 * X := by
    have : 24 / (s₀ : ℝ) * d.Emk = 24 * (1 / s₀ * d.Emk) := by ring
    rw [this]; linarith
  have U4 : 4000 / (d.l : ℝ) * (24 / s₀ * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) ≤ 4000 * 24 * X := by
    have : 4000 / (d.l : ℝ) * (24 / s₀ * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) =
        4000 * 24 * (1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) := by field_simp
    rw [this]; linarith
  have S4' := mul_le_mul_of_nonneg_left S4 (show (0 : ℝ) ≤ 4000 / d.l by positivity)
  have hX0 : 0 ≤ X := by linarith
  calc _ ≤ 32 / (n₀ * δ ^ 2) * ((400 * (4 * C * 12) + 400 * (4 * C * 6) + 2 * 24 + 4000 * 24) * X) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = (32 * (400 * (4 * C * 12) + 400 * (4 * C * 6) + 2 * 24 + 4000 * 24)) / (n₀ * δ ^ 2) * X := by ring
    _ ≤ _ := by gcongr; linarith

end Dat

end HubbardPlane.Ln
