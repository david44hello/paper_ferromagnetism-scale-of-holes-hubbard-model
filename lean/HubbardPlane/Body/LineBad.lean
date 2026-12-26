-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.LineLoc

/-! # Bad windows: the estimate at one site (Lemma F.2) -/

@[expose] public section

noncomputable section

namespace HubbardPlane.Ln

open HubbardDoping.Spin HubbardDoping.Body Finset
open scoped ComplexConjugate

namespace Dat

variable {L : ℕ} [NeZero L] {d : Dat L}

/-- What is summed over the steps on a path without dropped bonds and with walls of weak type. -/
def uS (d : Dat L) (x : T2 L) : ℝ := d.gS x + 2 * d.jW x + d.nS x
def uK (d : Dat L) (x : T2 L) : ℝ := d.gW x + d.nK x
def hB (d : Dat L) (x : T2 L) : ℝ := (d.l : ℝ) ^ 2 * d.jW x ^ 2 + d.nW x ^ 2

omit [NeZero L] in
lemma uS_nonneg (x : T2 L) : 0 ≤ d.uS x := by
  have := d.gS_nonneg x; have := d.jW_nonneg x; have := d.nS_nonneg x
  unfold uS; positivity
omit [NeZero L] in
lemma uK_nonneg (x : T2 L) : 0 ≤ d.uK x := add_nonneg (d.gW_nonneg x) (d.nK_nonneg x)
omit [NeZero L] in
lemma hB_nonneg (x : T2 L) : 0 ≤ d.hB x := by unfold hB; positivity

lemma jn_nn_sq' (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) {x : T2 L} (hw : d.WW x) : (d.jn x + d.nn x) ^ 2 ≤ 8 * d.hB x := by
  have h := jn_nn_le hl hL hw
  have h0 := add_nonneg (d.jn_nonneg x) (d.nn_nonneg x)
  calc _ ≤ (2 * d.l * d.jW x + d.nW x) ^ 2 := by gcongr
    _ ≤ _ := by unfold hB; nlinarith [sq_nonneg (2 * d.l * d.jW x - d.nW x), sq_nonneg (d.nW x)]

omit [NeZero L] in
lemma g_eq_gh (z : T2 L) (i : ℕ) : ‖d.g (stp d.a z i)‖ = ‖d.gh z i‖ := by
  unfold gh; rw [norm_mul, d.U_unit, one_mul]

/-- `g` along a path without dropped bonds. -/
lemma gh_free (z : T2 L) (M p r : ℕ) (hp : p ≤ M) (hr : r ≤ M) (h : ∀ i, min p r ≤ i → i < max p r → ¬d.Dr (stp d.a z i)) :
    ‖d.gh z r - d.gh z p‖ ≤ ∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i)) := by
  have key : ∀ p r, p ≤ r → r ≤ M → (∀ i, p ≤ i → i < r → ¬d.Dr (stp d.a z i)) →
      ‖d.gh z r - d.gh z p‖ ≤ ∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i)) := by
    intro p r hpr hr h
    refine (gh_path z hpr).trans ?_
    refine (sum_le_sum fun i hi => dg_le (h i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (by have := (mem_Ico.1 hi).2; omega))
      fun _ _ _ => add_nonneg (d.gS_nonneg _) (d.gW_nonneg _)
  rcases le_total p r with hpr | hpr
  · exact key p r hpr hr fun i h1 h2 => h i (by omega) (by omega)
  · rw [norm_sub_rev]
    exact key r p hpr hp fun i h1 h2 => h i (by omega) (by omega)

/-- The vector `Ψ̃` along a path without dropped bonds. -/
lemma Th_free (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hκ : 0 ≤ d.κ) (hκ1 : d.κ ≤ 1) (z : T2 L) (M p r : ℕ) (hp : p ≤ M) (hr : r ≤ M)
    (h : ∀ i, min p r ≤ i → i < max p r → ¬d.Dr (stp d.a z i)) (hw : ∀ i, min p r ≤ i → i < max p r → d.WW (stp d.a z i)) :
    ‖d.Th z r - d.Th z p‖ ≤ ∑ i ∈ range (M + 1), (d.uS (stp d.a z i) + d.uK (stp d.a z i) + 2 * d.tn (stp d.a z i)) := by
  have key : ∀ p r, p ≤ r → r ≤ M → (∀ i, p ≤ i → i < r → ¬d.Dr (stp d.a z i)) → (∀ i, p ≤ i → i < r → d.WW (stp d.a z i)) →
      ‖d.Th z r - d.Th z p‖ ≤ ∑ i ∈ range (M + 1), (d.uS (stp d.a z i) + d.uK (stp d.a z i) + 2 * d.tn (stp d.a z i)) := by
    intro p r hpr hr h hw
    refine (Th_path hl hL z hpr).trans ?_
    have h0 : ∀ i ∈ Ico p r, d.dg (stp d.a z i) + 1 / d.el (stp d.a z i) * d.jn (stp d.a z i) + d.er (stp d.a z i) ≤
        d.uS (stp d.a z i) + d.uK (stp d.a z i) + 2 * d.tn (stp d.a z i) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
      have h1 := dg_le (h i hi1 hi2)
      have h2 := er_le hl hL hκ hκ1 (h i hi1 hi2) (hw i hi1 hi2)
      have h3 : 1 / d.el (stp d.a z i) * d.jn (stp d.a z i) = d.jW (stp d.a z i) := by
        unfold jW; rw [ite_eq_left (hw i hi1 hi2)]; ring
      rw [h3]
      unfold uS uK
      linarith
    refine (sum_le_sum h0).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (by have := (mem_Ico.1 hi).2; omega))
      fun _ _ _ => add_nonneg (add_nonneg (d.uS_nonneg _) (d.uK_nonneg _)) (mul_nonneg zero_le_two (d.tn_nonneg _))
  rcases le_total p r with hpr | hpr
  · exact key p r hpr hr (fun i h1 h2 => h i (by omega) (by omega)) fun i h1 h2 => hw i (by omega) (by omega)
  · rw [norm_sub_rev]
    exact key r p hpr hp (fun i h1 h2 => h i (by omega) (by omega)) fun i h1 h2 => hw i (by omega) (by omega)

/-- The end of the first dropped bond on the way from the site with the number `m`. -/
lemma first_drop (P : ℕ → Prop) (M m : ℕ) (hm : m ≤ M) (h : ∃ i < M, P i) :
    ∃ p ≤ M, (∀ i, min p m ≤ i → i < max p m → ¬P i) ∧ ((p < M ∧ P p) ∨ (0 < p ∧ P (p - 1))) := by
  classical
  by_cases h1 : ∃ i, m ≤ i ∧ i < M ∧ P i
  · have h2 := Nat.find_spec h1
    refine ⟨Nat.find h1, by omega, fun i hi hi' hP => ?_, Or.inl ⟨h2.2.1, h2.2.2⟩⟩
    exact Nat.find_min h1 (m := i) (by omega) ⟨by omega, by omega, hP⟩
  · obtain ⟨i, hi, hPi⟩ := h
    have him : i < m := by
      by_contra hc
      exact h1 ⟨i, by omega, hi, hPi⟩
    have h3 : ∃ k, k < m ∧ P (m - 1 - k) := ⟨m - 1 - i, by omega, by rwa [show m - 1 - (m - 1 - i) = i by omega]⟩
    have h4 := Nat.find_spec h3
    refine ⟨m - Nat.find h3, by omega, fun j hj hj' hP => ?_, Or.inr ⟨by omega, ?_⟩⟩
    · refine Nat.find_min h3 (m := m - 1 - j) (by omega) ⟨by omega, ?_⟩
      rwa [show m - 1 - (m - 1 - j) = j by omega]
    · rw [show m - Nat.find h3 - 1 = m - 1 - Nat.find h3 by omega]; exact h4.2

/-- The direction does not change inside of an interval. -/
lemma V_interval (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (z : T2 L) (i₀ : ℕ) (h0 : idx d.l d.v d.a (stp d.a z i₀) = 0) (e : Bool) :
    ∀ k, k < ellv d.l d.v d.a (stp d.a z i₀) → d.V z (i₀ + k) e = d.V z i₀ e := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    obtain ⟨h1, h2⟩ := interval_sites hl hL d.v d.ω d.a k (stp d.a z i₀) h0 (by omega)
    rw [stp_add] at h1 h2
    rcases geo_step hl hL d.v d.ω d.a (stp d.a z (i₀ + k)) with ⟨-, -, h4, h5⟩ | ⟨h3, -⟩
    · unfold V q wc
      rw [← add_assoc, U, stp_succ, wallCell_congr h4 e, ← h5 e, smul_smul, smul_smul]
      congr 1
      unfold bp; ring
    · rw [ellv_congr h2] at h3; omega

/-- The interval of a site of the window, by the number of its first site. -/
lemma interval_of (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (z : T2 L) (i : ℕ) (hi : 2 * d.l ≤ i) :
    ∃ i₀, i₀ ≤ i ∧ i < i₀ + 2 * d.l ∧ ∀ k < d.l, ∀ e, d.V z (i₀ + k) e = d.V z i e := by
  obtain ⟨y, h1, h2, h3⟩ := interval_first hl hL d.v d.ω d.a _ (stp d.a z i) rfl
  have hlt := idx_lt hl hL d.v d.ω d.a (stp d.a z i)
  have hb := ellv_bounds (l := d.l) (by omega) (by omega) d.v d.a (stp d.a z i)
  set k₀ := idx d.l d.v d.a (stp d.a z i) with hk₀
  have hy : y = stp d.a z (i - k₀) := by
    have h4 : stp d.a (stp d.a z (i - k₀)) k₀ = stp d.a z i := by rw [stp_add]; congr 1; omega
    exact add_right_cancel (h1.trans h4.symm)
  rw [hy] at h2 h3
  have he := ellv_congr h3
  refine ⟨i - k₀, by omega, by omega, fun k hk e => ?_⟩
  have a1 := V_interval hl hL z (i - k₀) h2 e k (by omega)
  have a2 := V_interval hl hL z (i - k₀) h2 e k₀ (by omega)
  rw [show i - k₀ + k₀ = i by omega] at a2
  rw [a1, a2]

/-- The three sums in the estimate. -/
lemma three_sq (z : T2 L) (I : Finset ℕ) :
    (∑ i ∈ I, (d.uS (stp d.a z i) + d.uK (stp d.a z i) + 2 * d.tn (stp d.a z i))) ^ 2 ≤
      3 * (∑ i ∈ I, d.uS (stp d.a z i)) ^ 2 + 3 * (∑ i ∈ I, d.uK (stp d.a z i)) ^ 2 + 12 * (∑ i ∈ I, d.tn (stp d.a z i)) ^ 2 := by
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  generalize ∑ i ∈ I, d.uS (stp d.a z i) = A
  generalize ∑ i ∈ I, d.uK (stp d.a z i) = B
  generalize ∑ i ∈ I, d.tn (stp d.a z i) = C
  nlinarith [sq_nonneg (A - B), sq_nonneg (A - 2 * C), sq_nonneg (B - 2 * C)]

/-- Case (iii): two directions in the window differ. -/
lemma bad_three (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hκ : 0 ≤ d.κ) (hκ1 : d.κ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (z : T2 L) (M m i j : ℕ)
    (hm : m ≤ M) (hdr : ∀ i < M, ¬d.Dr (stp d.a z i)) (hww : ∀ i, 2 * d.l ≤ i → i + 2 * d.l < M → d.WW (stp d.a z i))
    (hi : 4 * d.l ≤ i) (hi' : i + 4 * d.l ≤ M) (hj : 4 * d.l ≤ j) (hj' : j + 4 * d.l ≤ M) (e e' : Bool)
    (hV : δ / 2 < ‖d.V z i e - d.V z j e'‖) :
    δ ^ 2 * ‖d.g (stp d.a z m)‖ ^ 2 ≤
      120 * (∑ i ∈ range (M + 1), (d.uS (stp d.a z i) + d.uK (stp d.a z i) + 2 * d.tn (stp d.a z i))) ^ 2 +
        2000 / d.l * ∑ i ∈ range (M + 1), d.hB (stp d.a z i) := by
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  obtain ⟨i₀, a1, a2, a3⟩ := interval_of hl hL z i (by omega)
  obtain ⟨j₀, b1, b2, b3⟩ := interval_of hl hL z j (by omega)
  set F := ∑ i ∈ range (M + 1), (d.uS (stp d.a z i) + d.uK (stp d.a z i) + 2 * d.tn (stp d.a z i)) with hF
  have hF0 : 0 ≤ F := sum_nonneg fun _ _ => add_nonneg (add_nonneg (d.uS_nonneg _) (d.uK_nonneg _)) (mul_nonneg zero_le_two (d.tn_nonneg _))
  have hGF : ∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i)) ≤ F := by
    refine sum_le_sum fun i _ => ?_
    have := d.jW_nonneg (stp d.a z i); have := d.nS_nonneg (stp d.a z i); have := d.nK_nonneg (stp d.a z i)
    have := d.tn_nonneg (stp d.a z i)
    unfold uS uK; linarith
  -- the estimate for one pair of sites with these directions
  have one : ∀ k < d.l, δ / 2 * ‖d.g (stp d.a z m)‖ ≤ 3 * F + 3 * (d.jn (stp d.a z (i₀ + k)) + d.nn (stp d.a z (i₀ + k))) +
      3 * (d.jn (stp d.a z (j₀ + k)) + d.nn (stp d.a z (j₀ + k))) := by
    intro k hk
    set p := i₀ + k with hp
    set r := j₀ + k with hr
    have hVV : ‖d.V z p e - d.V z r e'‖ = ‖d.V z i e - d.V z j e'‖ := by rw [hp, hr, a3 k hk, b3 k hk]
    have g1 := (gh_free z M m p hm (by omega) fun q h1 h2 => hdr q (by omega)).trans hGF
    have g2 := (gh_free z M m r hm (by omega) fun q h1 h2 => hdr q (by omega)).trans hGF
    have g3 := Th_free hl hL hκ hκ1 z M r p (by omega) (by omega) (fun q h1 h2 => hdr q (by omega))
      fun q h1 h2 => hww q (by omega) (by omega)
    have g4 := Th_sub_Ph hl hL z p e
    have g5 := Th_sub_Ph hl hL z r e'
    have hnl : ∀ q e, ‖(d.U z q ^ 3 * d.nl (stp d.a z q) e (stp d.a z q)) • perp (d.V z q e)‖ ≤ d.nn (stp d.a z q) := by
      intro q e
      rw [norm_smul, norm_mul, norm_pow, d.U_unit, one_pow, one_mul, norm_perp]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_unit_le (d.V_unit z q e))).trans (d.nl_le _ e)
    have hgV : ∀ q e, ‖(d.gh z q - d.gh z m) • d.V z q e‖ ≤ ‖d.gh z q - d.gh z m‖ := fun q e => by
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_unit_le (d.V_unit z q e))
    have id : d.gh z m • (d.V z p e - d.V z r e') =
        (d.Th z p - d.Th z r) - (d.Th z p - d.Ph z p e) + (d.Th z r - d.Ph z r e') -
          (d.gh z p - d.gh z m) • d.V z p e + (d.gh z r - d.gh z m) • d.V z r e' -
          (d.U z p ^ 3 * d.nl (stp d.a z p) e (stp d.a z p)) • perp (d.V z p e) +
          (d.U z r ^ 3 * d.nl (stp d.a z r) e' (stp d.a z r)) • perp (d.V z r e') := by
      unfold Ph psiV; module
    have hn : ‖d.gh z m • (d.V z p e - d.V z r e')‖ ≤
        F + (2 * d.jn (stp d.a z p) + 2 * d.nn (stp d.a z p)) + (2 * d.jn (stp d.a z r) + 2 * d.nn (stp d.a z r)) + F + F +
          d.nn (stp d.a z p) + d.nn (stp d.a z r) := by
      rw [id]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hnl r e'))
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hnl p e))
      refine (norm_add_le _ _).trans (add_le_add ?_ ((hgV r e').trans g2))
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((hgV p e).trans g1))
      refine (norm_add_le _ _).trans (add_le_add ?_ g5)
      exact (norm_sub_le _ _).trans (add_le_add g3 g4)
    rw [norm_smul, hVV, ← g_eq_gh] at hn
    have h1 : δ / 2 * ‖d.g (stp d.a z m)‖ ≤ ‖d.g (stp d.a z m)‖ * ‖d.V z i e - d.V z j e'‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hV.le (norm_nonneg _)
    have := d.jn_nonneg (stp d.a z p); have := d.jn_nonneg (stp d.a z r)
    linarith
  have two : ∀ k ∈ range d.l, δ ^ 2 * ‖d.g (stp d.a z m)‖ ^ 2 ≤
      120 * F ^ 2 + 1000 * (d.hB (stp d.a z (i₀ + k)) + d.hB (stp d.a z (j₀ + k))) := by
    intro k hk
    have hk' := mem_range.1 hk
    have h1 := one k hk'
    have h2 := jn_nn_sq' hl hL (hww (i₀ + k) (by omega) (by omega))
    have h3 := jn_nn_sq' hl hL (hww (j₀ + k) (by omega) (by omega))
    have h4 := add_nonneg (d.jn_nonneg (stp d.a z (i₀ + k))) (d.nn_nonneg (stp d.a z (i₀ + k)))
    have h5 := add_nonneg (d.jn_nonneg (stp d.a z (j₀ + k))) (d.nn_nonneg (stp d.a z (j₀ + k)))
    generalize d.jn (stp d.a z (i₀ + k)) + d.nn (stp d.a z (i₀ + k)) = A at *
    generalize d.jn (stp d.a z (j₀ + k)) + d.nn (stp d.a z (j₀ + k)) = B at *
    have h6 : (δ / 2 * ‖d.g (stp d.a z m)‖) ^ 2 ≤ (3 * F + 3 * A + 3 * B) ^ 2 := by gcongr
    have h7 : (3 * F + 3 * A + 3 * B) ^ 2 ≤ 27 * F ^ 2 + 27 * A ^ 2 + 27 * B ^ 2 := by
      nlinarith [sq_nonneg (F - A), sq_nonneg (F - B), sq_nonneg (A - B)]
    have h8 : (δ / 2 * ‖d.g (stp d.a z m)‖) ^ 2 = δ ^ 2 * ‖d.g (stp d.a z m)‖ ^ 2 / 4 := by ring
    rw [h8] at h6
    have := sq_nonneg F
    have := d.hB_nonneg (stp d.a z (i₀ + k)); have := d.hB_nonneg (stp d.a z (j₀ + k))
    linarith
  have sub : ∀ i₁, i₁ + d.l ≤ M + 1 → ∑ k ∈ range d.l, d.hB (stp d.a z (i₁ + k)) ≤ ∑ i ∈ range (M + 1), d.hB (stp d.a z i) := by
    intro i₁ h1
    calc _ ≤ ∑ i ∈ range i₁, d.hB (stp d.a z i) + ∑ k ∈ range d.l, d.hB (stp d.a z (i₁ + k)) :=
          le_add_of_nonneg_left (sum_nonneg fun _ _ => d.hB_nonneg _)
      _ = ∑ i ∈ range (i₁ + d.l), d.hB (stp d.a z i) := (sum_range_add _ _ _).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h1) fun _ _ _ => d.hB_nonneg _
  have three := sum_le_sum two
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at three
  have s1 := sub i₀ (by omega)
  have s2 := sub j₀ (by omega)
  have fin : (d.l : ℝ) * (δ ^ 2 * ‖d.g (stp d.a z m)‖ ^ 2) ≤ d.l * (120 * F ^ 2 + 2000 / d.l * ∑ i ∈ range (M + 1), d.hB (stp d.a z i)) := by
    have e1 : (d.l : ℝ) * (120 * F ^ 2 + 2000 / d.l * ∑ i ∈ range (M + 1), d.hB (stp d.a z i)) =
        d.l * (120 * F ^ 2) + 2000 * ∑ i ∈ range (M + 1), d.hB (stp d.a z i) := by field_simp
    rw [e1]; linarith
  exact le_of_mul_le_mul_left fin hl0

/-- Case (ii): the sum of the angles is large. -/
lemma bad_two (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) {δ : ℝ} (hδ : 0 < δ) (z : T2 L) (M m : ℕ)
    (hm : m ≤ M) (hdr : ∀ i < M, ¬d.Dr (stp d.a z i)) (hta : δ ^ 2 < ∑ i ∈ range (M + 1), d.ta (stp d.a z i)) :
    δ ^ 2 * ‖d.g (stp d.a z m)‖ ^ 2 ≤
      2 * δ ^ 2 * (∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i))) ^ 2 +
        16 / d.l * ∑ i ∈ range (M + 1), d.hB (stp d.a z i) := by
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  set G := ∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i)) with hG
  set T := ∑ i ∈ range (M + 1), d.ta (stp d.a z i) with hT
  have hT0 : 0 < T := lt_trans (by positivity) hta
  have local_ : ∀ x : T2 L, d.ta x * ‖d.g x‖ ^ 2 ≤ 8 / d.l * d.hB x := by
    intro x
    by_cases hw : d.WW x
    · have e : d.ta x = d.tq x ^ 2 / d.el x := by unfold ta; rw [ite_eq_left hw]
      have h1 := tq_g_le (d := d) x
      have h2 := jn_nn_sq' hl hL hw
      have h3 := (el_le hl hL x).1
      have h4 := d.hB_nonneg x
      have h5 : (d.tq x * ‖d.g x‖) ^ 2 ≤ 8 * d.hB x :=
        (pow_le_pow_left₀ (mul_nonneg (d.tq_nonneg x) (norm_nonneg _)) h1 2).trans h2
      rw [e]
      calc _ = (d.tq x * ‖d.g x‖) ^ 2 / d.el x := by ring
        _ ≤ 8 * d.hB x / d.l := by gcongr
        _ = _ := by ring
    · have e : d.ta x = 0 := by unfold ta; rw [ite_eq_right hw]
      rw [e, zero_mul]
      have := d.hB_nonneg x
      positivity
  have h1 : ∀ i ∈ range (M + 1), d.ta (stp d.a z i) * ‖d.g (stp d.a z m)‖ ^ 2 ≤
      2 * (8 / d.l * d.hB (stp d.a z i)) + d.ta (stp d.a z i) * (2 * G ^ 2) := by
    intro i hi
    have hi' : i ≤ M := by have := mem_range.1 hi; omega
    have h2 := gh_free (d := d) z M i m hi' hm fun q h1 h2 => hdr q (by omega)
    have h3 : ‖d.g (stp d.a z m)‖ ≤ ‖d.g (stp d.a z i)‖ + G := by
      rw [g_eq_gh, g_eq_gh]
      have := norm_add_le (d.gh z m - d.gh z i) (d.gh z i)
      rw [sub_add_cancel] at this
      linarith
    have h4 : ‖d.g (stp d.a z m)‖ ^ 2 ≤ 2 * ‖d.g (stp d.a z i)‖ ^ 2 + 2 * G ^ 2 := by
      calc _ ≤ (‖d.g (stp d.a z i)‖ + G) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖d.g (stp d.a z i)‖ - G)]
    have h5 := local_ (stp d.a z i)
    have h6 := mul_le_mul_of_nonneg_left h4 (d.ta_nonneg (stp d.a z i))
    linarith
  have h2 := sum_le_sum h1
  rw [← sum_mul, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum] at h2
  change T * _ ≤ _ + T * _ at h2
  set S := ∑ i ∈ range (M + 1), d.hB (stp d.a z i) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => d.hB_nonneg _
  by_cases hc : ‖d.g (stp d.a z m)‖ ^ 2 ≤ 2 * G ^ 2
  · have h3 : 0 ≤ 16 / (d.l : ℝ) * S := by positivity
    have := mul_le_mul_of_nonneg_left hc (sq_nonneg δ)
    linarith
  · push Not at hc
    have h3 : δ ^ 2 * (‖d.g (stp d.a z m)‖ ^ 2 - 2 * G ^ 2) ≤ T * (‖d.g (stp d.a z m)‖ ^ 2 - 2 * G ^ 2) :=
      mul_le_mul_of_nonneg_right hta.le (by linarith)
    have e : 2 * (8 / (d.l : ℝ) * S) = 16 / d.l * S := by ring
    linarith

/-- **The estimate at the middle of a bad window.** The window has the radius `r` and the margin `4 l`. -/
theorem bad_point (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) (hκ1 : d.κ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmark : ∀ x, d.Dr x → (d.g x = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω x) ∧
      (d.g (x + ee d.a) = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω (x + ee d.a)))
    (x : T2 L) (r : ℕ) (hbad : ¬d.Good δ (bk d.a x r) (2 * r)) :
    δ ^ 2 * ‖d.g x‖ ^ 2 ≤
      400 * (∑ i ∈ range (2 * (r + 4 * d.l) + 1), d.uS (stp d.a (bk d.a x (r + 4 * d.l)) i)) ^ 2 +
      400 * (∑ i ∈ range (2 * (r + 4 * d.l) + 1), d.uK (stp d.a (bk d.a x (r + 4 * d.l)) i)) ^ 2 +
      2 * ∑ i ∈ range (2 * (r + 4 * d.l) + 1), d.mrk (stp d.a (bk d.a x (r + 4 * d.l)) i) +
      4000 / d.l * ∑ i ∈ range (2 * (r + 4 * d.l) + 1), d.hB (stp d.a (bk d.a x (r + 4 * d.l)) i) := by
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hz : bk d.a (bk d.a x r) (4 * d.l) = bk d.a x (r + 4 * d.l) := by
    simp only [bk, Nat.cast_add, Pi.single_add]; abel
  have hx : stp d.a (bk d.a x (r + 4 * d.l)) (r + 4 * d.l) = x := stp_bk _ _ _
  have hz2 : stp d.a (bk d.a x (r + 4 * d.l)) (4 * d.l) = bk d.a x r := by rw [← hz, stp_bk]
  generalize bk d.a x (r + 4 * d.l) = z at *
  have hM : 2 * r + 8 * d.l = 2 * (r + 4 * d.l) := by ring
  unfold Good at hbad
  rw [hz, hM] at hbad
  set M := 2 * (r + 4 * d.l) with hMd
  set A := ∑ i ∈ range (M + 1), d.uS (stp d.a z i) with hA
  set B := ∑ i ∈ range (M + 1), d.uK (stp d.a z i) with hB'
  set S := ∑ i ∈ range (M + 1), d.hB (stp d.a z i) with hS
  set K := ∑ i ∈ range (M + 1), d.mrk (stp d.a z i) with hK
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => d.hB_nonneg _
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => d.mrk_nonneg _
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => d.uS_nonneg _
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => d.uK_nonneg _
  have hSl : 0 ≤ S / d.l := by positivity
  have hG : ∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i)) ≤ A + B := by
    rw [hA, hB', ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := d.jW_nonneg (stp d.a z i); have := d.nS_nonneg (stp d.a z i); have := d.nK_nonneg (stp d.a z i)
    unfold uS uK; linarith
  have hG0 : 0 ≤ ∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i)) :=
    sum_nonneg fun _ _ => add_nonneg (d.gS_nonneg _) (d.gW_nonneg _)
  have hG2 : (∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i))) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
    calc _ ≤ (A + B) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (A - B)]
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have e4 : 4000 / (d.l : ℝ) * S = 4000 * (S / d.l) := by ring
  rw [e4]
  by_cases c1 : ∃ i < M, d.Dr (stp d.a z i)
  · -- case (i): the first dropped bond
    obtain ⟨p, hp, hfree, hend⟩ := first_drop (fun i => d.Dr (stp d.a z i)) M (r + 4 * d.l) (by omega) c1
    have hval : d.g (stp d.a z p) = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω (stp d.a z p) := by
      rcases hend with ⟨-, h⟩ | ⟨h0, h⟩
      · exact (hmark _ h).1
      · have := (hmark _ h).2
        rwa [← stp_succ, show p - 1 + 1 = p by omega] at this
    have hgp : ‖d.g (stp d.a z p)‖ ^ 2 ≤ K := by
      have h1 : ‖d.g (stp d.a z p)‖ ^ 2 ≤ d.mrk (stp d.a z p) := by
        rcases hval with h | h
        · rw [h]; simpa using d.mrk_nonneg (stp d.a z p)
        · unfold mrk; rw [ite_eq_left h]
      exact h1.trans (single_le_sum (f := fun i => d.mrk (stp d.a z i)) (fun _ _ => d.mrk_nonneg _) (mem_range.2 (by omega)))
    have h2 := gh_free (d := d) z M p (r + 4 * d.l) hp (by omega) hfree
    have h3 : ‖d.g x‖ ≤ ‖d.g (stp d.a z p)‖ + ∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i)) := by
      rw [← hx, g_eq_gh, g_eq_gh]
      have := norm_add_le (d.gh z (r + 4 * d.l) - d.gh z p) (d.gh z p)
      rw [sub_add_cancel] at this
      linarith
    generalize ∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i)) = G at *
    have h4 : ‖d.g x‖ ^ 2 ≤ 2 * ‖d.g (stp d.a z p)‖ ^ 2 + 2 * G ^ 2 := by
      calc _ ≤ (‖d.g (stp d.a z p)‖ + G) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖d.g (stp d.a z p)‖ - G)]
    have h5 : δ ^ 2 * ‖d.g x‖ ^ 2 ≤ 1 * ‖d.g x‖ ^ 2 := by gcongr
    nlinarith [sq_nonneg A, sq_nonneg B]
  · push Not at c1
    by_cases c2 : δ ^ 2 < ∑ i ∈ range (M + 1), d.ta (stp d.a z i)
    · have h := bad_two hl hL hδ z M (r + 4 * d.l) (by omega) c1 c2
      rw [hx] at h
      have h1 : 2 * δ ^ 2 * (∑ i ∈ range (M + 1), (d.gS (stp d.a z i) + d.gW (stp d.a z i))) ^ 2 ≤
          2 * 1 * (2 * A ^ 2 + 2 * B ^ 2) := by gcongr
      have e1 : 16 / (d.l : ℝ) * S = 16 * (S / d.l) := by ring
      rw [e1] at h
      nlinarith [sq_nonneg A, sq_nonneg B]
    · push Not at c2
      have c3 : ∃ i ≤ 2 * r, ∃ j ≤ 2 * r, ∃ e e', δ / 2 < ‖d.V (bk d.a x r) i e - d.V (bk d.a x r) j e'‖ := by
        by_contra hc
        push Not at hc
        exact hbad ⟨c1, c2, hc⟩
      obtain ⟨i, hi, j, hj, e, e', hV⟩ := c3
      rw [← hz2, ← V_shift_norm] at hV
      have h := bad_three hl hL hκ hκ1 hδ z M (r + 4 * d.l) (4 * d.l + i) (4 * d.l + j) (by omega) c1
        (fun q h1 h2 => ww_of_window hl hL hb z M c1 q h1 h2) (by omega) (by omega) (by omega) (by omega) e e' hV
      rw [hx] at h
      have h1 := three_sq (d := d) z (range (M + 1))
      have h2 := tn_window hl hL z (range (M + 1))
      have h3 : ∑ i ∈ range (M + 1), d.nW (stp d.a z i) ^ 2 ≤ S := by
        refine sum_le_sum fun i _ => ?_
        unfold hB
        have : 0 ≤ (d.l : ℝ) ^ 2 * d.jW (stp d.a z i) ^ 2 := by positivity
        linarith
      have h4 : (∑ i ∈ range (M + 1), d.tn (stp d.a z i)) ^ 2 ≤ S / d.l := by
        rw [le_div_iff₀ hl0, mul_comm]
        refine h2.trans ?_
        calc _ ≤ 1 * S := mul_le_mul (c2.trans hδ2) h3 (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
          _ = S := one_mul _
      have e1 : 2000 / (d.l : ℝ) * S = 2000 * (S / d.l) := by ring
      rw [e1] at h
      change _ ≤ 3 * A ^ 2 + 3 * B ^ 2 + _ at h1
      nlinarith [sq_nonneg A, sq_nonneg B]

end Dat

end HubbardPlane.Ln
