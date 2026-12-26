-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Angle.Walk

/-! # Moving the hole over a long distance, in every direction (Lemma D.1 (a)) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

/-- Two long hops, one after the other, are one long hop up to the exchange of two spins. -/
theorem longHop_trans {L : ℕ} [NeZero L] (g : T3 L → Cfg (T3 L) → ℂ) (x y z : T3 L) (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) :
    sqn (longHop g x z) ≤ 3 * (sqn (longHop g x y) + sqn (longHop g y z) + 4 * HubbardDoping.Spin.pairE x y (g z)) := by
  have hperm : (Equiv.swap x z * Equiv.swap x y * Equiv.swap y z : Equiv.Perm (T3 L)) = Equiv.swap x y := by
    ext1 t
    simp only [Equiv.Perm.mul_apply]
    by_cases h1 : t = x
    · subst h1
      rw [Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy.symm hyz]
    by_cases h2 : t = y
    · subst h2
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm, Equiv.swap_apply_right,
        Equiv.swap_apply_right]
    by_cases h3 : t = z
    · subst h3
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h3]
  -- the three terms, with the spins permuted
  have split : ∀ σ : Cfg (T3 L), longHop g x z σ = longHop g x y (σ ∘ ⇑(Equiv.swap x y * Equiv.swap y z)) +
      longHop g y z (σ ∘ ⇑(Equiv.swap x y)) + (g z σ - g z (swapCfg x y σ)) := by
    intro σ
    have e1 : swapCfg x y (σ ∘ ⇑(Equiv.swap x y * Equiv.swap y z)) = swapCfg x z σ := by
      have h : (Equiv.swap x y * Equiv.swap y z * Equiv.swap x y : Equiv.Perm (T3 L)) = Equiv.swap x z := by
        have h2 := hperm
        rw [mul_assoc, ← eq_inv_mul_iff_mul_eq, Equiv.swap_inv] at h2
        rw [h2, mul_assoc, Equiv.swap_mul_self, mul_one]
      change _ = σ ∘ ⇑(Equiv.swap x z)
      rw [← h]
      rfl
    have e2 : swapCfg y z (σ ∘ ⇑(Equiv.swap x y)) = σ ∘ ⇑(Equiv.swap x y * Equiv.swap y z) := rfl
    have e3 : swapCfg x y σ = σ ∘ ⇑(Equiv.swap x y) := rfl
    simp only [longHop, e1, e2, e3]
    ring
  have three : ∀ a b c : ℂ, ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    intro a b c
    have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) norm_add₃_le 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
  rw [← sqn_comp_perm (longHop g x y) (Equiv.swap x y * Equiv.swap y z), ← sqn_comp_perm (longHop g y z) (Equiv.swap x y)]
  simp only [sqn, HubbardDoping.Spin.pairE]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [split]
  refine (three _ _ _).trans (le_of_eq ?_)
  ring

/-! ### The exchange of two spins near the hole -/

section Exchange

variable {L : ℕ} [NeZero L]

/-- The point of the torus for a vector of integers. -/
def tor3 (u : Fin 3 → ℤ) : T3 L := fun j => (u j : ZMod L)

omit [NeZero L] in
lemma tor3_add (u v : Fin 3 → ℤ) : (tor3 (u + v) : T3 L) = tor3 u + tor3 v := by
  funext j; simp [tor3]

omit [NeZero L] in
lemma tor3_neg (u : Fin 3 → ℤ) : (tor3 (-u) : T3 L) = -tor3 u := by
  funext j; simp [tor3]

omit [NeZero L] in
lemma tor3_zero : (tor3 0 : T3 L) = 0 := by
  funext j; simp [tor3]

omit [NeZero L] in
lemma tor3_single (a : Fin 3) (k : ℤ) : (tor3 (Pi.single a k) : T3 L) = Pi.single a (k : ZMod L) := by
  funext j
  by_cases h : j = a
  · subst h; simp [tor3]
  · simp [tor3, h]

lemma walk_kinSum_nonneg (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) : 0 ≤ kinSum sg f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => walk_sqn_nonneg _

/-- The energy of the exchange is at most the weight of the vector. -/
lemma pairE_le_sqn {V : Type*} [Fintype V] [DecidableEq V] (p q : V) (Ψ : Cfg V → ℂ) :
    HubbardDoping.Spin.pairE p q Ψ ≤ sqn Ψ := by
  have h : ∑ σ : Cfg V, ‖Ψ (swapCfg p q σ)‖ ^ 2 = sqn Ψ := sqn_comp_perm Ψ (Equiv.swap p q)
  calc HubbardDoping.Spin.pairE p q Ψ ≤ ∑ σ, (‖Ψ σ‖ ^ 2 / 2 + ‖Ψ (swapCfg p q σ)‖ ^ 2 / 2) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Ψ σ) (Ψ (swapCfg p q σ))) 2
        nlinarith [sq_nonneg (‖Ψ σ‖ - ‖Ψ (swapCfg p q σ)‖)]
    _ = sqn Ψ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, h]
        simp only [sqn]
        ring

lemma walk_pairE_nonneg {V : Type*} [Fintype V] [DecidableEq V] (p q : V) (Ψ : Cfg V → ℂ) :
    0 ≤ HubbardDoping.Spin.pairE p q Ψ :=
  Finset.sum_nonneg fun _ _ => by positivity

open Classical in
/-- The exchange of the spins at two sites near the hole. If one of the sites carries another hole, two holes are near each
other. -/
lemma exchange_sum (hloop : LoopBound 3) (htwo : TwoHoleBound 3) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ)
    (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (u u' : Fin 3 → ℤ), 1 ≤ b → C * b ≤ L → IsSignRule sg →
    (∀ X, Dummy X (f X)) → (∀ j, |u j| ≤ b) → (∀ j, |u' j| ≤ b) → (tor3 u : T3 L) ≠ 0 → (tor3 u' : T3 L) ≠ 0 →
    (tor3 u : T3 L) ≠ tor3 u' →
    ∑ Y : Finset (T3 L), ∑ x, HubbardDoping.Spin.pairE (x + tor3 u) (x + tor3 u') (amp sg f Y x) ≤
      C * (b : ℝ) ^ 2 * kinSum sg f := by
  obtain ⟨C₁, h1, H1⟩ := hloop
  obtain ⟨C₂, h2, H2⟩ := htwo
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro L _ b sg f u u' hb hL hsg hf hu hu' hu0 hu0' hne
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have k1 := H1 L b sg f u u' hb (by nlinarith) hsg hf hu hu' (fun h => hu0 (by rw [h, tor3_zero]))
    (fun h => hu0' (by rw [h, tor3_zero])) (fun h => hne (by rw [h]))
  have k2 := H2 L b sg f hb (by nlinarith) hsg hf
  calc _ ≤ ∑ Y : Finset (T3 L), ∑ x : T3 L, ((if x + tor3 u ∉ insert x Y ∧ x + tor3 u' ∉ insert x Y then
          HubbardDoping.Spin.pairE (x + tor3 u) (x + tor3 u') (amp sg f Y x) else 0) +
        (if ∃ z ∈ Y, Near b x z then sqn (amp sg f Y x) else 0)) := by
        refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => ?_
        have near : ∀ w : Fin 3 → ℤ, (∀ j, |w j| ≤ b) → (tor3 w : T3 L) ≠ 0 → x + tor3 w ∈ insert x Y →
            ∃ z ∈ Y, Near b x z := by
          intro w hw hw0 hmem
          rcases Finset.mem_insert.mp hmem with h | h
          · exact absurd (by simpa using h) hw0
          · exact ⟨_, h, w, hw, rfl⟩
        by_cases hc : x + tor3 u ∉ insert x Y ∧ x + tor3 u' ∉ insert x Y
        · rw [ite_eq_left hc]
          refine le_add_of_nonneg_right ?_
          split_ifs
          · exact walk_sqn_nonneg _
          · exact le_rfl
        · have hz : ∃ z ∈ Y, Near b x z := by
            rw [not_and_or, not_not, not_not] at hc
            exact hc.elim (near u hu hu0) (near u' hu' hu0')
          rw [ite_eq_right hc, ite_eq_left hz, zero_add]
          exact pairE_le_sqn _ _ _
    _ ≤ C₁ * (b : ℝ) ^ 2 * kinSum sg f + C₂ * (b : ℝ) ^ 2 * kinSum sg f := by
        simp only [Finset.sum_add_distrib]
        exact add_le_add k1 k2
    _ = _ := by ring

end Exchange

/-! ### Sums over all positions -/

section Sums

variable {L : ℕ} [NeZero L]

/-- The energy of the long hops by the vector `v`, for all positions of the holes. -/
def hopSum (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (v : T3 L) : ℝ :=
  ∑ Y : Finset (T3 L), ∑ x, sqn (longHop (amp sg f Y) x (x + v))

lemma hopSum_nonneg (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (v : T3 L) : 0 ≤ hopSum sg f v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => walk_sqn_nonneg _

lemma hopSum_zero (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) : hopSum sg f 0 = 0 := by
  refine Finset.sum_eq_zero fun Y _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun σ _ => ?_
  have h : swapCfg x x σ = σ := by funext t; simp [swapCfg]
  simp [longHop, h]

/-- Two long hops, one after the other. -/
lemma hopSum_add (hloop : LoopBound 3) (htwo : TwoHoleBound 3) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ)
    (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (v w : Fin 3 → ℤ), 1 ≤ b → C * b ≤ L → IsSignRule sg →
    (∀ X, Dummy X (f X)) → (∀ j, |w j| ≤ b) → (∀ j, |(v + w) j| ≤ b) →
    hopSum sg f (tor3 (v + w)) ≤ 3 * hopSum sg f (tor3 v) + 3 * hopSum sg f (tor3 w) + C * (b : ℝ) ^ 2 * kinSum sg f := by
  obtain ⟨C, hC, H⟩ := exchange_sum hloop htwo
  refine ⟨12 * C, by positivity, ?_⟩
  intro L _ b sg f v w hb hL hsg hf hw hvw
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hK := walk_kinSum_nonneg sg f
  have p1 := hopSum_nonneg sg f (tor3 v)
  have p2 := hopSum_nonneg sg f (tor3 w)
  have p3 : 0 ≤ 12 * C * (b : ℝ) ^ 2 * kinSum sg f := by positivity
  rw [tor3_add]
  by_cases hv0 : (tor3 v : T3 L) = 0
  · rw [hv0, zero_add]; linarith [hopSum_nonneg sg f (0 : T3 L)]
  by_cases hw0 : (tor3 w : T3 L) = 0
  · rw [hw0, add_zero]; linarith [hopSum_nonneg sg f (0 : T3 L)]
  by_cases hs : (tor3 v + tor3 w : T3 L) = 0
  · rw [hs, hopSum_zero]; linarith
  have key := H L b sg f (-(v + w)) (-w) hb (by nlinarith) hsg hf (fun j => by rw [Pi.neg_apply, abs_neg]; exact hvw j)
    (fun j => by rw [Pi.neg_apply, abs_neg]; exact hw j) (by rw [tor3_neg, tor3_add]; exact neg_ne_zero.mpr hs)
    (by rw [tor3_neg]; exact neg_ne_zero.mpr hw0)
    (by rw [tor3_neg, tor3_neg, tor3_add]; intro h; exact hv0 (by simpa using h))
  have each : ∀ (Y : Finset (T3 L)) (x : T3 L), sqn (longHop (amp sg f Y) x (x + (tor3 v + tor3 w))) ≤
      3 * sqn (longHop (amp sg f Y) x (x + tor3 v)) +
      3 * sqn (longHop (amp sg f Y) (x + tor3 v) (x + tor3 v + tor3 w)) +
      12 * HubbardDoping.Spin.pairE x (x + tor3 v) (amp sg f Y (x + (tor3 v + tor3 w))) := by
    intro Y x
    have h := longHop_trans (amp sg f Y) x (x + tor3 v) (x + (tor3 v + tor3 w)) (fun h => hv0 (by simpa using h))
      (fun h => hw0 (by simpa [add_assoc] using h)) (fun h => hs (by simpa using h))
    rw [add_assoc x]
    linarith
  have s2 : ∀ Y : Finset (T3 L), ∑ x, sqn (longHop (amp sg f Y) (x + tor3 v) (x + tor3 v + tor3 w)) =
      ∑ x, sqn (longHop (amp sg f Y) x (x + tor3 w)) := fun Y =>
    Equiv.sum_comp (Equiv.addRight (tor3 v : T3 L)) fun x => sqn (longHop (amp sg f Y) x (x + tor3 w))
  have s3 : ∀ Y : Finset (T3 L), ∑ x, HubbardDoping.Spin.pairE x (x + tor3 v) (amp sg f Y (x + (tor3 v + tor3 w))) =
      ∑ x, HubbardDoping.Spin.pairE (x + tor3 (-(v + w))) (x + tor3 (-w)) (amp sg f Y x) := by
    intro Y
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (Equiv.sum_comp (Equiv.addRight (tor3 v + tor3 w : T3 L))
      fun x => HubbardDoping.Spin.pairE (x + tor3 (-(v + w))) (x + tor3 (-w)) (amp sg f Y x))
    have e1 : x + (tor3 v + tor3 w) + tor3 (-(v + w)) = x := by rw [tor3_neg, tor3_add]; abel
    have e2 : x + (tor3 v + tor3 w) + tor3 (-w) = x + tor3 v := by rw [tor3_neg]; abel
    simp only [Equiv.coe_addRight, e1, e2]
  calc hopSum sg f (tor3 v + tor3 w) ≤ ∑ Y : Finset (T3 L), ∑ x,
        (3 * sqn (longHop (amp sg f Y) x (x + tor3 v)) +
          3 * sqn (longHop (amp sg f Y) (x + tor3 v) (x + tor3 v + tor3 w)) +
          12 * HubbardDoping.Spin.pairE x (x + tor3 v) (amp sg f Y (x + (tor3 v + tor3 w)))) :=
        Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => each Y x
    _ = 3 * hopSum sg f (tor3 v) + 3 * hopSum sg f (tor3 w) +
        12 * ∑ Y : Finset (T3 L), ∑ x, HubbardDoping.Spin.pairE (x + tor3 (-(v + w))) (x + tor3 (-w)) (amp sg f Y x) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, s2, s3, hopSum]
    _ ≤ _ := by linarith

lemma hopSum_odd (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (a : Fin 3) (b : ℕ) (k : ℤ) (hk : k % 2 = 1)
    (hkb : |k| ≤ b) (hL : 2 * b + 4 ≤ L) : hopSum sg f (tor3 (Pi.single a k)) ≤ 121 * (b : ℝ) ^ 2 * kinSum sg f := by
  have hm : k.natAbs ≤ b := by
    have := abs_le.mp hkb
    omega
  have hmR : ((k.natAbs : ℕ) : ℝ) ≤ b := by exact_mod_cast hm
  have hodd : k.natAbs % 2 = 1 := by omega
  rw [kinSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  obtain ⟨h1, h2⟩ := straight_hop (amp sg f Y) a k.natAbs hodd (by omega)
  have hK : 0 ≤ ∑ a, ∑ x, sqn (hopVec (amp sg f Y) a x) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => walk_sqn_nonneg _
  have h3 : 121 * ((k.natAbs : ℕ) : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec (amp sg f Y) a x) ≤
      121 * (b : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec (amp sg f Y) a x) := by gcongr
  rw [tor3_single]
  rcases Int.natAbs_eq k with h | h
  · refine le_trans (le_of_eq ?_) (h1.trans h3)
    nth_rewrite 1 [h]
    simp
  · refine le_trans (le_of_eq ?_) (h2.trans h3)
    nth_rewrite 1 [h]
    simp [sub_eq_add_neg, Pi.single_neg]

end Sums

/-- Long hops along a coordinate direction. -/
lemma hopSum_axis (hloop : LoopBound 3) (htwo : TwoHoleBound 3) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ)
    (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (a : Fin 3) (k : ℤ), 1 ≤ b → C * b ≤ L → IsSignRule sg →
    (∀ X, Dummy X (f X)) → |k| ≤ b → hopSum sg f (tor3 (Pi.single a k)) ≤ C * (b : ℝ) ^ 2 * kinSum sg f := by
  obtain ⟨C, hC, H⟩ := hopSum_add hloop htwo
  refine ⟨C + 726, by positivity, ?_⟩
  intro L _ b sg f a k hb hL hsg hf hk
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hK := walk_kinSum_nonneg sg f
  have hbK : 0 ≤ (b : ℝ) ^ 2 * kinSum sg f := by positivity
  have hL' : 2 * b + 4 ≤ L := by
    have : (2 * b + 4 : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  rcases Int.emod_two_eq_zero_or_one k with h0 | h0
  · by_cases hk0 : k = 0
    · subst hk0
      rw [Pi.single_zero, tor3_zero, hopSum_zero]
      positivity
    obtain ⟨e, he, he'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ |k - e| ≤ b := by
      rcases lt_or_gt_of_ne hk0 with h | h
      · exact ⟨-1, Or.inr rfl, by rw [abs_le] at hk ⊢; omega⟩
      · exact ⟨1, Or.inl rfl, by rw [abs_le] at hk ⊢; omega⟩
    have heb : |e| ≤ b := by rcases he with rfl | rfl <;> simp <;> omega
    have hsum : (Pi.single a (k - e) + Pi.single a e : Fin 3 → ℤ) = Pi.single a k := by
      rw [← Pi.single_add, sub_add_cancel]
    have hs : ∀ (t : ℤ), |t| ≤ b → ∀ j, |(Pi.single a t : Fin 3 → ℤ) j| ≤ b := by
      intro t ht j
      by_cases h : j = a
      · subst h; simpa using ht
      · simp [h]
    have h1 := H L b sg f (Pi.single a (k - e)) (Pi.single a e) hb (by nlinarith) hsg hf (hs e heb)
      (by rw [hsum]; exact hs k hk)
    rw [hsum] at h1
    have h2 := hopSum_odd sg f a b (k - e) (by omega) he' hL'
    have h3 := hopSum_odd sg f a b e (by omega) heb hL'
    linarith
  · have h1 := hopSum_odd sg f a b k h0 hk hL'
    nlinarith

/-- **Lemma D.1 (a)**, summed over all positions of the holes. -/
theorem long_hop (hloop : LoopBound 3) (htwo : TwoHoleBound 3) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℕ)
    (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (u : Fin 3 → ℤ), 1 ≤ b → C * b ≤ L → IsSignRule sg →
    (∀ X, Dummy X (f X)) → (∀ j, |u j| ≤ b) →
    ∑ Y : Finset (T3 L), ∑ x, sqn (longHop (amp sg f Y) x (x + fun j => (u j : ZMod L))) ≤ C * (b : ℝ) ^ 2 * kinSum sg f := by
  obtain ⟨C₁, h1, H1⟩ := hopSum_add hloop htwo
  obtain ⟨C₂, h2, H2⟩ := hopSum_axis hloop htwo
  refine ⟨4 * C₁ + 21 * C₂, by positivity, ?_⟩
  intro L _ b sg f u hb hL hsg hf hu
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL1 : C₁ * b ≤ L := by nlinarith [mul_nonneg h1.le hb0, mul_nonneg h2.le hb0]
  have hL2 : C₂ * b ≤ L := by nlinarith [mul_nonneg h1.le hb0, mul_nonneg h2.le hb0]
  have axis := fun a => H2 L b sg f a (u a) hb hL2 hsg hf (hu a)
  have hu012 : u = Pi.single 0 (u 0) + Pi.single 1 (u 1) + Pi.single 2 (u 2) := by
    funext j; fin_cases j <;> simp
  have s1 := H1 L b sg f (Pi.single 0 (u 0)) (Pi.single 1 (u 1)) hb hL1 hsg hf
    (fun j => by fin_cases j <;> simp [hu]) (fun j => by fin_cases j <;> simp [hu])
  have s2 := H1 L b sg f (Pi.single 0 (u 0) + Pi.single 1 (u 1)) (Pi.single 2 (u 2)) hb hL1 hsg hf
    (fun j => by fin_cases j <;> simp [hu]) (fun j => by rw [← hu012]; exact hu j)
  rw [← hu012] at s2
  change hopSum sg f (tor3 u) ≤ _
  linarith [axis 0, axis 1, axis 2]

end HubbardTexture
