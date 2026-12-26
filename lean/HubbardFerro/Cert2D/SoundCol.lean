-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.SoundReal

/-! # The columns of the certificate -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set Cert
open scoped ENNReal

theorem nat_div_le {x y : ℕ} (h : x ≤ y) : (x : ℝ) / oR ≤ (y : ℝ) / oR := by
  have ho := oR_pos
  have : (x : ℝ) ≤ y := by exact_mod_cast h
  gcongr

theorem nat_div_lt {x y : ℕ} (h : x < y) : (x : ℝ) / oR < (y : ℝ) / oR := by
  have ho := oR_pos
  have : (x : ℝ) < y := by exact_mod_cast h
  gcongr

section

variable {K : Mom 2} {tn k₁ k₂ a₀ a₁ : ℕ} {l : ℝ}

theorem bern_ofReal_add (l0 : 0 ≤ l) (l1 : l ≤ 1) (x₀ x₁ x₂ y₀ y₁ y₂ : ℕ) :
    ENNReal.ofReal (bern l ((x₀ + y₀ : ℕ) : ℝ) ((x₁ + y₁ : ℕ) : ℝ) ((x₂ + y₂ : ℕ) : ℝ) / 2 ^ 128) =
      ENNReal.ofReal (bern l x₀ x₁ x₂ / 2 ^ 128) + ENNReal.ofReal (bern l y₀ y₁ y₂ / 2 ^ 128) := by
  have h1 : 0 ≤ bern l x₀ x₁ x₂ := bern_nonneg l0 l1 (by positivity) (by positivity) (by positivity)
  have h2 : 0 ≤ bern l y₀ y₁ y₂ := bern_nonneg l0 l1 (by positivity) (by positivity) (by positivity)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  push_cast; rw [bern_add]; ring

/-- Two cells one above the other. -/
theorem lint_cell_union (a b : ℝ) {b₀ b₁ b₂ : ℝ} (h1 : b₀ ≤ b₁) (h2 : b₁ ≤ b₂) (F : Mom 2 → ℝ≥0∞) :
    ∫⁻ p in cellS K a b b₀ b₂, F p = (∫⁻ p in cellS K a b b₀ b₁, F p) + ∫⁻ p in cellS K a b b₁ b₂, F p := by
  have hu : cellS K a b b₀ b₂ = cellS K a b b₀ b₁ ∪ cellS K a b b₁ b₂ := by
    ext p
    simp only [cellS, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨c, d, e⟩
      rcases lt_or_ge (‖p + K‖ ^ 2) b₁ with g | g
      · exact Or.inl ⟨c, d, g⟩
      · exact Or.inr ⟨c, g, e⟩
    · rintro (⟨c, d, e⟩ | ⟨c, d, e⟩)
      · exact ⟨c, d, e.trans_le h2⟩
      · exact ⟨c, h1.trans d, e⟩
  have hd : Disjoint (cellS K a b b₀ b₁) (cellS K a b b₁ b₂) := by
    rw [Set.disjoint_left]; intro p c d; exact absurd c.2.2 (not_lt.mpr d.2.1)
  rw [hu, lintegral_union (measurableSet_cellS K a b b₁ b₂) hd]

theorem CellR.add (l0 : 0 ≤ l) (l1 : l ≤ 1) {C : Col} {b₀ b₁ b₂ p₀ p₁ p₂ q₀ q₁ q₂ x₀ x₁ x₂ y₀ y₁ y₂ : ℕ} (h1 : b₀ ≤ b₁)
    (h2 : b₁ ≤ b₂) (hx : CellR K C a₀ a₁ l b₀ b₁ p₀ p₁ p₂ q₀ q₁ q₂) (hy : CellR K C a₀ a₁ l b₁ b₂ x₀ x₁ x₂ y₀ y₁ y₂) :
    CellR K C a₀ a₁ l b₀ b₂ (p₀ + x₀) (p₁ + x₁) (p₂ + x₂) (q₀ + y₀) (q₁ + y₁) (q₂ + y₂) := by
  have c1 := nat_div_le h1
  have c2 := nat_div_le h2
  refine ⟨fun A hA B hB => ?_, ?_⟩
  · rcases lt_or_ge B ((b₁ : ℝ) / oR) with g | g
    · exact hx.1 A hA B ⟨hB.1, g⟩
    · exact hy.1 A hA B ⟨g, hB.2⟩
  · rw [lint_cell_union _ _ c1 c2, lint_cell_union _ _ c1 c2, bern_ofReal_add l0 l1, bern_ofReal_add l0 l1]
    calc _ = _ := by rw [add_add_add_comm]
      _ ≤ _ := add_le_add hx.2 hy.2
      _ = _ := by rw [add_add_add_comm]

theorem CellR.empty (C : Col) (b : ℕ) : CellR K C a₀ a₁ l b b 0 0 0 0 0 0 := by
  refine ⟨fun A _ B hB => absurd hB.2 (not_lt.mpr hB.1), ?_⟩
  have e : cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((b : ℝ) / oR) ((b : ℝ) / oR) = ∅ := by
    ext p; simp only [cellS, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨-, c, d⟩; exact absurd d (not_lt.mpr c)
  rw [e]; simp

/-- The cells of a column from the node `b₀` on. -/
theorem cells_spec (h : Ctx K tn k₁ k₂ a₀ a₁ l) {C : Col} {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} :
    ∀ (n b₀ s p₀ p₁ p₂ q₀ q₁ q₂ : ℕ), C.lo ≤ b₀ →
      cells tn k₁ k₂ a₀ a₁ (uN a₀) (uN a₁) (eN a₀ a₁) C f n b₀ s p₀ p₁ p₂ q₀ q₁ q₂ = true →
      b₀ ≤ C.hi ∧ ∃ x₀ x₁ x₂ y₀ y₁ y₂, CellR K C a₀ a₁ l b₀ C.hi x₀ x₁ x₂ y₀ y₁ y₂ ∧
        f (p₀ + x₀) (p₁ + x₁) (p₂ + x₂) (q₀ + y₀) (q₁ + y₁) (q₂ + y₂) = true := by
  intro n
  induction n with
  | zero =>
    intro b₀ s p₀ p₁ p₂ q₀ q₁ q₂ _ hc
    unfold cells at hc
    rw [Bool.and_eq_true, Nat.beq_eq] at hc
    refine ⟨hc.1.le, 0, 0, 0, 0, 0, 0, ?_, hc.2⟩
    rw [hc.1]; exact CellR.empty C C.hi
  | succ n ih =>
    intro b₀ s p₀ p₁ p₂ q₀ q₁ q₂ hlo hc
    unfold cells at hc
    obtain ⟨hS, x₀, x₁, x₂, y₀, y₁, y₂, hN, hf⟩ := cell_inv hc
    obtain ⟨hhi, x'₀, x'₁, x'₂, y'₀, y'₁, y'₂, hR, hf'⟩ := ih _ _ _ _ _ _ _ _ (hlo.trans hS.lt.le) hf
    refine ⟨hS.lt.le.trans hhi, _, _, _, _, _, _, CellR.add h.l0 h.l1 hS.lt.le hhi (cell_real h hS hlo hhi hN) hR, ?_⟩
    simp only [Nat.add_eq, Nat.add_assoc] at hf'
    exact hf'

/-! ### The boundary of the domain -/

theorem edge_upper {A B k A₁ k₂' H : ℝ} (hA0 : 0 ≤ A) (hk0 : 0 ≤ k) (hw : 0 ≤ w2 A B k) (hA : A < A₁) (hk : k ≤ k₂')
    (hH0 : A₁ + k₂' ≤ H) (hH : 4 * A₁ * k₂' ≤ (H - (A₁ + k₂')) ^ 2) : B < H := by
  by_contra hB
  rw [not_lt] at hB
  have h1 : (B - A - k) ^ 2 ≤ 4 * A * k := by
    have : w2 A B k = 4 * A * k - (B - A - k) ^ 2 := by unfold w2; ring
    linarith
  have h2 : H - (A₁ + k₂') < B - A - k := by linarith
  have h3 : (H - (A₁ + k₂')) ^ 2 < (B - A - k) ^ 2 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num)
  have h4 : 4 * A * k ≤ 4 * A₁ * k₂' := by
    have : A * k ≤ A₁ * k₂' := mul_le_mul hA.le hk hk0 (hA0.trans hA.le)
    linarith
  linarith

theorem edge_lower {A B k A' k' L : ℝ} (hA0 : 0 ≤ A) (hk0 : 0 ≤ k) (hw : 0 ≤ w2 A B k) (hA' : 0 ≤ A') (hk' : 0 ≤ k')
    (h : (k ≤ k' ∧ k' ≤ A' ∧ A' ≤ A) ∨ (A ≤ A' ∧ A' ≤ k' ∧ k' ≤ k)) (hL0 : L ≤ A' + k') (hL : 4 * A' * k' ≤ (A' + k' - L) ^ 2) :
    L ≤ B := by
  have x2 := Real.sq_sqrt hA0
  have y2 := Real.sq_sqrt hk0
  have x2' := Real.sq_sqrt hA'
  have y2' := Real.sq_sqrt hk'
  have x0 := Real.sqrt_nonneg A
  have y0 := Real.sqrt_nonneg k
  have x0' := Real.sqrt_nonneg A'
  have y0' := Real.sqrt_nonneg k'
  have h1 : A + k - B ≤ 2 * (√A * √k) := by
    have : (A + k - B) ^ 2 ≤ (2 * (√A * √k)) ^ 2 := by
      have e : w2 A B k = 4 * A * k - (A + k - B) ^ 2 := by unfold w2; ring
      have e2 : (2 * (√A * √k)) ^ 2 = 4 * A * k := by rw [mul_pow, mul_pow, x2, y2]; ring
      rw [e2]; linarith
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  have h2 : 2 * (√A' * √k') ≤ A' + k' - L := by
    have : (2 * (√A' * √k')) ^ 2 ≤ (A' + k' - L) ^ 2 := by
      have e2 : (2 * (√A' * √k')) ^ 2 = 4 * A' * k' := by rw [mul_pow, mul_pow, x2', y2']; ring
      rw [e2]; exact hL
    exact (abs_le_of_sq_le_sq' this (by linarith)).2
  have h3 : (√A' - √k') ^ 2 ≤ (√A - √k) ^ 2 := by
    rcases h with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · have d1 := Real.sqrt_le_sqrt c1
      have d2 := Real.sqrt_le_sqrt c2
      have d3 := Real.sqrt_le_sqrt c3
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · have d1 := Real.sqrt_le_sqrt c1
      have d2 := Real.sqrt_le_sqrt c2
      have d3 := Real.sqrt_le_sqrt c3
      have : (√k' - √A') ^ 2 ≤ (√k - √A) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
  nlinarith

theorem edgeOK_inv {a₀ a₁ lo hi : ℕ} (h : edgeOK k₁ k₂ a₀ a₁ lo hi = true) :
    4 * a₁ * k₂ ≤ (hi - (a₁ + k₂)) ^ 2 ∧ (lo = 0 ∨ ((k₂ ≤ a₀ ∧ 4 * a₀ * k₂ ≤ (a₀ + k₂ - lo) ^ 2) ∨
      (a₁ ≤ k₁ ∧ 4 * a₁ * k₁ ≤ (a₁ + k₁ - lo) ^ 2))) := by
  unfold edgeOK at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.pow_eq] using h

/-- The square of a difference of natural numbers that has to be positive. -/
theorem sub_sq_cast {x y z : ℕ} (h0 : 0 < z) (h : z ≤ (x - y) ^ 2) : y ≤ x ∧ (z : ℝ) ≤ ((x : ℝ) - y) ^ 2 := by
  have h1 : y ≤ x := by
    by_contra hc
    rw [Nat.sub_eq_zero_of_le (by omega)] at h
    omega
  refine ⟨h1, ?_⟩
  have : (z : ℝ) ≤ ((x - y : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
  rwa [Nat.cast_sub h1] at this

theorem Ctx.k_mem (h : Ctx K tn k₁ k₂ a₀ a₁ l) : (k₁ : ℝ) / oR ≤ ‖K‖ ^ 2 ∧ ‖K‖ ^ 2 ≤ (k₂ : ℝ) / oR := by
  have h1 := nat_div_le h.k12.le
  have l0 := h.l0
  have l1 := h.l1
  rw [h.hk]; constructor <;> nlinarith

/-- In a column `B` is between the first and the last node. -/
theorem edges_AB (h : Ctx K tn k₁ k₂ a₀ a₁ l) {lo hi : ℕ} (he : edgeOK k₁ k₂ a₀ a₁ lo hi = true) {A B : ℝ}
    (hA : A ∈ Ico ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR)) (hw : 0 ≤ w2 A B (‖K‖ ^ 2)) :
    B ∈ Ico ((lo : ℝ) / oR) ((hi : ℝ) / oR) := by
  have ho := oR_pos
  obtain ⟨e1, e2⟩ := edgeOK_inv he
  have hk := h.k_mem
  have hk1 : 0 < k₁ := h.k0
  have hk2 : 0 < k₂ := hk1.trans h.k12
  have ha1 : 0 < a₁ := lt_of_le_of_lt (Nat.zero_le _) h.ha
  have hA0 : 0 ≤ A := (by positivity : (0 : ℝ) ≤ (a₀ : ℝ) / oR).trans hA.1
  have scale : ∀ {x y z w : ℝ}, 4 * x * y ≤ (z - w) ^ 2 → 4 * (x / oR) * (y / oR) ≤ (z / oR - w / oR) ^ 2 := by
    intro x y z w hx
    have : 4 * (x / oR) * (y / oR) = 4 * x * y / oR ^ 2 := by field_simp
    rw [this, ← sub_div, div_pow]; gcongr
  constructor
  · rcases e2 with e2 | ⟨c1, c2⟩ | ⟨c1, c2⟩
    · rw [e2]; simp only [Nat.cast_zero, zero_div]
      by_contra hB
      rw [not_le] at hB
      -- `B < 0` contradicts `W² ≥ 0`
      have : w2 A B (‖K‖ ^ 2) < 0 := by
        have h1 : w2 A B (‖K‖ ^ 2) = 4 * A * B - (A + B - ‖K‖ ^ 2) ^ 2 := rfl
        rcases eq_or_lt_of_le hA0 with h2 | h2
        · rw [h1, ← h2]
          have h3 : 0 < ‖K‖ ^ 2 := by have := h.hK; positivity
          nlinarith
        · have : A * B < 0 := mul_neg_of_pos_of_neg h2 hB
          rw [h1]; nlinarith [sq_nonneg (A + B - ‖K‖ ^ 2)]
      linarith
    · have ha0 : 0 < a₀ := lt_of_lt_of_le hk2 c1
      obtain ⟨d1, d2⟩ := sub_sq_cast (by positivity) c2
      push_cast at d2
      have d1r : (lo : ℝ) ≤ a₀ + k₂ := by exact_mod_cast d1
      refine edge_lower hA0 (by positivity) hw (A' := (a₀ : ℝ) / oR) (k' := (k₂ : ℝ) / oR)
        (by positivity) (by positivity) (Or.inl ⟨hk.2, nat_div_le c1, hA.1⟩) (by rw [← add_div]; gcongr) ?_
      rw [← add_div]; exact scale d2
    · obtain ⟨d1, d2⟩ := sub_sq_cast (by positivity) c2
      push_cast at d2
      have d1r : (lo : ℝ) ≤ a₁ + k₁ := by exact_mod_cast d1
      refine edge_lower hA0 (by positivity) hw (A' := (a₁ : ℝ) / oR) (k' := (k₁ : ℝ) / oR)
        (by positivity) (by positivity) (Or.inr ⟨hA.2.le, nat_div_le c1, hk.1⟩) (by rw [← add_div]; gcongr) ?_
      rw [← add_div]; exact scale d2
  · obtain ⟨d1, d2⟩ := sub_sq_cast (by positivity) e1
    push_cast at d2
    have d1r : (a₁ : ℝ) + k₂ ≤ hi := by exact_mod_cast d1
    refine edge_upper hA0 (by positivity) hw hA.2 hk.2 (by rw [← add_div]; gcongr) ?_
    rw [← add_div]; exact scale d2

theorem col_edges (h : Ctx K tn k₁ k₂ a₀ a₁ l) {lo hi : ℕ} (he : edgeOK k₁ k₂ a₀ a₁ lo hi = true) :
    colS ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) = cellS K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) ((lo : ℝ) / oR) ((hi : ℝ) / oR) := by
  ext p
  exact ⟨fun hp => ⟨hp, edges_AB h he hp (w2_nonneg K p)⟩, fun hp => hp.1⟩

/-! ### The exact integral -/

/-- Six times the mean value of the majorant over the column. -/
def meanR (a₀ a₁ : ℕ) (C : Col) (z k : ℝ) : ℝ :=
  ((C.s₀₀ : ℝ) + C.s₁₀) * (3 * C.hi) + (C.s₀₁ * (2 * a₀ + a₁ + 3 * k) + C.s₁₁ * (a₀ + 2 * a₁ + 3 * k)) + 6 * C.g * k * (a₀ + a₁)
    - (((C.s₀₁ : ℝ) + C.s₁₁) * (3 * C.lo) + (C.s₀₀ * (2 * a₀ + a₁ + 3 * k) + C.s₁₀ * (a₀ + 2 * a₁ + 3 * k)) + 6 * z)

theorem exactN_ge {a₀ a₁ : ℕ} (ha : a₀ < a₁) (C : Col) (z k : ℕ) :
    Real.pi * (((a₁ : ℝ) - a₀) * meanR a₀ a₁ C z k / 6) ≤ exactN a₀ a₁ C z k := by
  obtain ⟨P, hP⟩ : ∃ P, P = (C.s₀₀ + C.s₁₀) * (3 * C.hi) + (C.s₀₁ * (2 * a₀ + a₁ + 3 * k) + C.s₁₁ * (a₀ + 2 * a₁ + 3 * k))
    + 6 * C.g * k * (a₀ + a₁) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (C.s₀₁ + C.s₁₁) * (3 * C.lo) + (C.s₀₀ * (2 * a₀ + a₁ + 3 * k) + C.s₁₀ * (a₀ + 2 * a₁ + 3 * k)) + 6 * z :=
    ⟨_, rfl⟩
  have e : exactN a₀ a₁ C z k = (a₁ - a₀) * (P - N) * 314159265358979323847 / 600000000000000000000 + 1 := by
    unfold exactN; simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, ndiv]; rw [hP, hN]
  have em : meanR a₀ a₁ C z k = (P : ℝ) - N := by unfold meanR; rw [hP, hN]; push_cast; ring
  have hX : (0 : ℝ) < (a₁ : ℝ) - a₀ := by rw [sub_pos]; exact_mod_cast ha
  have h1 : (P : ℝ) - N ≤ ((P - N : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]; have : P ≤ P - N + N := by omega
    exact_mod_cast this
  have hd := div_le_succ ((a₁ - a₀) * (P - N) * 314159265358979323847) 600000000000000000000
  rw [e, em]
  refine le_trans ?_ hd
  push_cast [Nat.cast_sub ha.le]
  have hpi := Real.pi_lt_d20
  have hpi0 := Real.pi_pos
  have h2 : ((a₁ : ℝ) - a₀) * ((P : ℝ) - N) ≤ ((a₁ : ℝ) - a₀) * ((P - N : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 hX.le
  have h3 : 0 ≤ ((a₁ : ℝ) - a₀) * ((P - N : ℕ) : ℝ) := mul_nonneg hX.le (Nat.cast_nonneg _)
  calc Real.pi * (((a₁ : ℝ) - a₀) * ((P : ℝ) - N) / 6) ≤ Real.pi * (((a₁ : ℝ) - a₀) * ((P - N : ℕ) : ℝ) / 6) := by gcongr
    _ ≤ 3.14159265358979323847 * (((a₁ : ℝ) - a₀) * ((P - N : ℕ) : ℝ) / 6) := by gcongr
    _ = _ := by ring

theorem lint_rCol (h : Ctx K tn k₁ k₂ a₀ a₁ l) (C : Col)
    (h0 : ∀ A ∈ Ioo ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR), ∀ B, 0 ≤ w2 A B (‖K‖ ^ 2) → 0 ≤ rCol C a₀ a₁ l (‖K‖ ^ 2) A B) :
    ∫⁻ p in colS ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR), ENNReal.ofReal (rCol C a₀ a₁ l (‖K‖ ^ 2) (‖p‖ ^ 2) (‖p + K‖ ^ 2)) ≤
      ENNReal.ofReal (bern l (exactN a₀ a₁ C C.z₁ k₁) ((exactN a₀ a₁ C C.z₁ k₁ + exactN a₀ a₁ C C.z₂ k₂ : ℕ) : ℝ)
        (exactN a₀ a₁ C C.z₂ k₂) / 2 ^ 128) := by
  have ho := oR_pos
  have hX : (0 : ℝ) < (a₁ : ℝ) - a₀ := by rw [sub_pos]; exact_mod_cast h.ha
  have hXr : (a₁ : ℝ) / oR - (a₀ : ℝ) / oR = ((a₁ : ℝ) - a₀) / oR := by rw [sub_div]
  obtain ⟨P₀, hP₀⟩ : ∃ x, x = (C.hi : ℝ) * C.s₀₀ - C.lo * C.s₀₁ := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ x, x = (C.hi : ℝ) * C.s₁₀ - C.lo * C.s₁₁ := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ x, x = (C.s₀₁ : ℝ) - C.s₀₀ := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ x, x = (C.s₁₁ : ℝ) - C.s₁₀ := ⟨_, rfl⟩
  have e : ∀ A B k : ℝ, rCol C a₀ a₁ l k A B = majF
      ((P₀ - a₀ / ((a₁ : ℝ) - a₀) * (P₁ - P₀) - mix l C.z₁ C.z₂) / 2 ^ 96) (oR / ((a₁ : ℝ) - a₀) * (P₁ - P₀) / 2 ^ 96)
      (oR * (D₀ - a₀ / ((a₁ : ℝ) - a₀) * (D₁ - D₀)) / 2 ^ 96) (oR ^ 2 / ((a₁ : ℝ) - a₀) * (D₁ - D₀) / 2 ^ 96) (C.g / oR) k A B := by
    intro A B k
    unfold rCol majF sCo
    rw [hXr, hP₀, hP₁, hD₀, hD₁]
    have := hX.ne'
    field_simp; ring
  have h0' : ∀ A ∈ Ioo ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR), ∀ B, 0 ≤ w2 A B (‖K‖ ^ 2) → 0 ≤ majF
      ((P₀ - a₀ / ((a₁ : ℝ) - a₀) * (P₁ - P₀) - mix l C.z₁ C.z₂) / 2 ^ 96) (oR / ((a₁ : ℝ) - a₀) * (P₁ - P₀) / 2 ^ 96)
      (oR * (D₀ - a₀ / ((a₁ : ℝ) - a₀) * (D₁ - D₀)) / 2 ^ 96) (oR ^ 2 / ((a₁ : ℝ) - a₀) * (D₁ - D₀) / 2 ^ 96) (C.g / oR)
      (‖K‖ ^ 2) A B := by
    intro A hA B hB; rw [← e]; exact h0 A hA B hB
  have hab := nat_div_lt h.ha
  have hm := lint_majorant K (by positivity) hab h0'
  simp only [e]
  rw [hm]
  refine ENNReal.ofReal_le_ofReal ?_
  have g1 := exactN_ge h.ha C C.z₁ k₁
  have g2 := exactN_ge h.ha C C.z₂ k₂
  have g3 := mix_mono h.l0 h.l1 g1 g2
  have hb : bern l (exactN a₀ a₁ C C.z₁ k₁) ((exactN a₀ a₁ C C.z₁ k₁ + exactN a₀ a₁ C C.z₂ k₂ : ℕ) : ℝ) (exactN a₀ a₁ C C.z₂ k₂) =
      mix l (exactN a₀ a₁ C C.z₁ k₁) (exactN a₀ a₁ C C.z₂ k₂) := by unfold bern mix; push_cast; ring
  rw [hb, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) g3
  rw [h.hk, hP₀, hP₁, hD₀, hD₁]
  unfold majP mix meanR
  rw [show (2 : ℝ) ^ 96 = oR ^ 3 by norm_num [oR], show (2 : ℝ) ^ 128 = oR ^ 4 by norm_num [oR]]
  have := hX.ne'
  field_simp
  ring

/-- **One column.** -/
theorem column_spec (h : Ctx K tn k₁ k₂ a₀ a₁ l) {C : Col} {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {p₀ p₁ p₂ q₀ q₁ q₂ : ℕ}
    (he : edgeOK k₁ k₂ a₀ a₁ C.lo C.hi = true)
    (hc : cells tn k₁ k₂ a₀ a₁ (uN a₀) (uN a₁) (eN a₀ a₁) C f C.n C.lo C.cells (p₀ + exactN a₀ a₁ C C.z₁ k₁)
      (p₁ + (exactN a₀ a₁ C C.z₁ k₁ + exactN a₀ a₁ C C.z₂ k₂)) (p₂ + exactN a₀ a₁ C C.z₂ k₂) q₀ q₁ q₂ = true) :
    ∃ x₀ x₁ x₂ y₀ y₁ y₂ : ℕ, colI K ((a₀ : ℝ) / oR) ((a₁ : ℝ) / oR) + ENNReal.ofReal (bern l y₀ y₁ y₂ / 2 ^ 128) ≤
      ENNReal.ofReal (bern l x₀ x₁ x₂ / 2 ^ 128) ∧ f (p₀ + x₀) (p₁ + x₁) (p₂ + x₂) (q₀ + y₀) (q₁ + y₁) (q₂ + y₂) = true := by
  obtain ⟨-, x₀, x₁, x₂, y₀, y₁, y₂, hR, hf⟩ := cells_spec h _ _ _ _ _ _ _ _ _ le_rfl hc
  refine ⟨exactN a₀ a₁ C C.z₁ k₁ + x₀, exactN a₀ a₁ C C.z₁ k₁ + exactN a₀ a₁ C C.z₂ k₂ + x₁, exactN a₀ a₁ C C.z₂ k₂ + x₂,
    y₀, y₁, y₂, ?_, ?_⟩
  · have hcol := col_edges h he
    unfold colI
    rw [hcol, bern_ofReal_add h.l0 h.l1]
    refine hR.2.trans (add_le_add ?_ le_rfl)
    rw [← hcol]
    exact lint_rCol h C fun A hA B hB => hR.1 A ⟨hA.1.le, hA.2⟩ B (edges_AB h he ⟨hA.1.le, hA.2⟩ hB)
  · simpa only [Nat.add_assoc] using hf

end

end HubbardFerro.Cert2D
