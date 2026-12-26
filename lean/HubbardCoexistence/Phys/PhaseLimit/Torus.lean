-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseLimit.Window
public import HubbardCoexistence.Phys.PhaseCells
import HubbardCoexistence.Phys.Crossover.Bonds
import Mathlib

/-! # Weighted averages of the spin matrices of a torus ensemble -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseLimit

open scoped BigOperators ComplexOrder

variable {d L n : ℕ} [NeZero L]

/-- Average over the translations `x` of the spin matrices of an ensemble, with weights `w ω x`. -/
def avgFam (Ψ : Fin n → TJConf (Site d L) → ℂ) (w : Fin n → Site d L → ℝ) : LocalFamily d :=
  fun W σ τ => ((L : ℂ) ^ d)⁻¹ * ∑ x, ∑ ω, (w ω x : ℂ) * windowMat (Ψ ω) x W σ τ

variable {Ψ : Fin n → TJConf (Site d L) → ℂ} {w : Fin n → Site d L → ℝ} {W : Window d}

lemma avgFam_eq (W : Window d) : avgFam Ψ w W =
    ((L : ℂ) ^ d)⁻¹ • ∑ x, ∑ ω, (w ω x : ℂ) • Matrix.of (windowMat (Ψ ω) x W) := by
  ext σ τ
  simp [avgFam, Matrix.sum_apply]

/-- Linear functionals of an average. -/
lemma map_avgFam (Λ : Matrix (W → Fin 2) (W → Fin 2) ℂ →ₗ[ℂ] ℂ) : Λ (avgFam Ψ w W) =
    ((L : ℂ) ^ d)⁻¹ * ∑ x, ∑ ω, (w ω x : ℂ) * Λ (Matrix.of (windowMat (Ψ ω) x W)) := by
  rw [avgFam_eq, map_smul, map_sum, smul_eq_mul]
  simp_rw [map_sum, map_smul, smul_eq_mul]

lemma vol_pos : (0 : ℝ) < (L : ℝ) ^ d := by
  have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  positivity

/-- Bound of a volume average by the sum of the bounds. -/
lemma norm_avg_le {F : Fin n → Site d L → ℂ} {b : Fin n → Site d L → ℝ} {B : ℝ}
    (hF : ∀ ω x, ‖F ω x‖ ≤ b ω x) (hb : ∑ ω, ∑ x, b ω x ≤ B * (L : ℝ) ^ d) :
    ‖((L : ℂ) ^ d)⁻¹ * ∑ x, ∑ ω, F ω x‖ ≤ B := by
  have h1 : ‖∑ x, ∑ ω, F ω x‖ ≤ B * (L : ℝ) ^ d := by
    refine le_trans ?_ hb
    rw [Finset.sum_comm]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hF ω x))
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((L : ℝ) ^ d)⁻¹ * ‖∑ x, ∑ ω, F ω x‖ ≤ ((L : ℝ) ^ d)⁻¹ * (B * (L : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr vol_pos.le)
    _ = B := by field_simp [(vol_pos (d := d) (L := L)).ne']

omit [NeZero L] in
lemma site_injective (hinj : Function.Injective fun i : W => toTorus L i.1) (x : Site d L) :
    Function.Injective fun i : W => x + toTorus L i.1 := fun _ _ h => hinj (add_left_cancel h)

lemma avgFam_posSemidef (hinj : Function.Injective fun i : W => toTorus L i.1)
    (hw : ∀ ω x, 0 ≤ w ω x) : (avgFam Ψ w W).PosSemidef := by
  have h0 : ∀ {r : ℝ} {M : Matrix (W → Fin 2) (W → Fin 2) ℂ}, 0 ≤ r → M.PosSemidef →
      ((r : ℂ) • M).PosSemidef := fun hr hM => hM.smul (Complex.zero_le_real.mpr hr)
  have e : ((L : ℂ) ^ d)⁻¹ = ((((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [avgFam_eq, e]
  refine h0 (inv_nonneg.mpr vol_pos.le) (Matrix.posSemidef_sum _ fun x _ =>
    Matrix.posSemidef_sum _ fun ω _ => h0 (hw ω x) ?_)
  have h1 : Matrix.of (windowMat (Ψ ω) x W) =
      Matrix.of (spinMat (Ψ ω) fun i : W => x + toTorus L i.1) := by
    ext σ τ
    exact windowMat_eq _ _ _ _ _
  rw [h1]
  exact spinMat_posSemidef (site_injective hinj x)

lemma norm_windowMat_le (hinj : Function.Injective fun i : W => toTorus L i.1)
    (φ : TJConf (Site d L) → ℂ) (x : Site d L) (σ τ : W → Fin 2) :
    ‖windowMat φ x W σ τ‖ ≤ nsq φ := by
  rw [windowMat_eq]
  exact norm_spinMat_le (site_injective hinj x) σ τ

lemma card_site : (Fintype.card (Site d L) : ℝ) = (L : ℝ) ^ d := by
  simp [Site, ZMod.card]

lemma norm_avgFam_le (hinj : Function.Injective fun i : W => toTorus L i.1)
    (hw : ∀ ω x, 0 ≤ w ω x ∧ w ω x ≤ 1) (hn : ∑ ω, nsq (Ψ ω) = 1) (σ τ : W → Fin 2) :
    ‖avgFam Ψ w W σ τ‖ ≤ 1 := by
  refine norm_avg_le (b := fun ω _ => nsq (Ψ ω)) (fun ω x => ?_) ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw ω x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw ω x).2 |>.trans (norm_windowMat_le hinj _ _ _ _)
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hn, card_site]
    linarith

lemma sum_translate {M : Type*} [AddCommMonoid M] (t : Site d L) (g : Site d L → M) :
    ∑ x, g (x + t) = ∑ x, g x :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ => rfl

lemma sum_vac_window {η : ℝ} (hvac : ∑ ω, ∑ x, vacProb x (Ψ ω) ≤ η * (L : ℝ) ^ d) (W : Window d) :
    ∑ ω, ∑ x, ∑ i : W, vacProb (x + toTorus L i.1) (Ψ ω) ≤ W.card * η * (L : ℝ) ^ d := by
  have h1 : ∀ ω, ∑ x, ∑ i : W, vacProb (x + toTorus L i.1) (Ψ ω) =
      W.card * ∑ x, vacProb x (Ψ ω) := by
    intro ω
    rw [Finset.sum_comm]
    simp_rw [sum_translate (toTorus L _) fun x => vacProb x (Ψ ω)]
    simp
  simp_rw [h1, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hvac (Nat.cast_nonneg _)

omit [NeZero L] in
lemma norm_weight_mul_le (hw : ∀ ω x, 0 ≤ w ω x ∧ w ω x ≤ 1) (ω : Fin n) (x : Site d L) {z : ℂ}
    {b : ℝ} (hz : ‖z‖ ≤ b) : ‖(w ω x : ℂ) * z‖ ≤ b := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw ω x).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw ω x).2).trans hz

/-- The trace of an average is the mean weight up to the vacancies. -/
lemma norm_trace_avgFam_sub_le {η p : ℝ} (hinj : Function.Injective fun i : W => toTorus L i.1)
    (hw : ∀ ω x, 0 ≤ w ω x ∧ w ω x ≤ 1)
    (hvac : ∑ ω, ∑ x, vacProb x (Ψ ω) ≤ η * (L : ℝ) ^ d)
    (hp : ∑ ω, ∑ x, w ω x * nsq (Ψ ω) = p * (L : ℝ) ^ d) :
    ‖(avgFam Ψ w W).trace - (p : ℂ)‖ ≤ W.card * η := by
  have hL : ((L : ℂ) ^ d) ≠ 0 := by exact_mod_cast (vol_pos (d := d) (L := L)).ne'
  have h1 := map_avgFam (Ψ := Ψ) (w := w) (W := W) (Matrix.traceLinearMap (W → Fin 2) ℂ ℂ)
  have h2 : (p : ℂ) = ((L : ℂ) ^ d)⁻¹ * ∑ x, ∑ ω, (w ω x : ℂ) * (nsq (Ψ ω) : ℂ) := by
    have : ∑ x, ∑ ω, (w ω x : ℂ) * (nsq (Ψ ω) : ℂ) = (p : ℂ) * (L : ℂ) ^ d := by
      rw [Finset.sum_comm]
      exact_mod_cast hp
    rw [this]
    field_simp
  simp only [Matrix.traceLinearMap_apply] at h1
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine norm_avg_le (F := fun ω x => (w ω x : ℂ) *
    ((Matrix.of (windowMat (Ψ ω) x W)).trace - (nsq (Ψ ω) : ℂ))) (fun ω x => ?_)
    (sum_vac_window hvac W)
  refine norm_weight_mul_le hw ω x ?_
  have h3 : (Matrix.of (windowMat (Ψ ω) x W)).trace =
      ∑ σ, spinMat (Ψ ω) (fun i : W => x + toTorus L i.1) σ σ :=
    Finset.sum_congr rfl fun σ _ => windowMat_eq _ _ _ _ _
  rw [h3]
  exact norm_trace_sub_le (site_injective hinj x)

/-- Partial trace from a window to a smaller one. -/
def redMat {W W' : Window d} (hW : W ⊆ W') (σ τ : W → Fin 2) :
    Matrix (W' → Fin 2) (W' → Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun M := ∑ σ' : W' → Fin 2, ∑ τ' : W' → Fin 2,
    if (∀ x : W, σ' ⟨x.1, hW x.2⟩ = σ x) ∧ (∀ x : W, τ' ⟨x.1, hW x.2⟩ = τ x) ∧
      (∀ x : W', x.1 ∉ W → σ' x = τ' x) then M σ' τ' else 0
  map_add' M M' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ' _ => by split_ifs <;> simp
  map_smul' z M := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun τ' _ => by
      split_ifs <;> simp

/-- Averages are consistent up to the vacancies. -/
lemma norm_avgFam_sub_redMat_le {η : ℝ} {W W' : Window d} (hW : W ⊆ W')
    (hinj : Function.Injective fun i : W' => toTorus L i.1)
    (hw : ∀ ω x, 0 ≤ w ω x ∧ w ω x ≤ 1)
    (hvac : ∑ ω, ∑ x, vacProb x (Ψ ω) ≤ η * (L : ℝ) ^ d) (σ τ : W → Fin 2) :
    ‖avgFam Ψ w W σ τ - redMat hW σ τ (avgFam Ψ w W')‖ ≤ W'.card * η := by
  rw [map_avgFam]
  unfold avgFam
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine norm_avg_le (F := fun ω x => (w ω x : ℂ) * (windowMat (Ψ ω) x W σ τ -
    redMat hW σ τ (Matrix.of (windowMat (Ψ ω) x W')))) (fun ω x => ?_) (sum_vac_window hvac W')
  refine norm_weight_mul_le hw ω x ?_
  have h1 := norm_partial_trace_sub_le (φ := Ψ ω) (f := fun i : W => (⟨i.1, hW i.2⟩ : W'))
    (fun i k h => Subtype.ext (congrArg (fun z : W' => z.1) h)) (site_injective hinj x) σ τ
  refine le_of_eq_of_le (congrArg _ ?_) h1
  rw [windowMat_eq]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun τ' _ => ?_)
  rw [Matrix.of_apply, windowMat_eq]
  refine if_congr (and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k => ?_) rfl rfl
  refine imp_congr ⟨fun h i hi => h (hi ▸ i.2), fun h hk => h ⟨k.1, hk⟩ rfl⟩ Iff.rfl

omit [NeZero L] in
lemma toTorus_add' (x y : Fin d → ℤ) : toTorus L (x + y) = toTorus L x + toTorus L y := by
  funext j; simp [toTorus]

lemma windowMat_shift {v : Fin d → ℤ}
    (hinj : Function.Injective fun i : shiftWindow v W => toTorus L i.1)
    (φ : TJConf (Site d L) → ℂ) (x : Site d L) (σ τ : shiftWindow v W → Fin 2) :
    windowMat φ x (shiftWindow v W) σ τ = windowMat φ (x + toTorus L v) W
      (fun i => σ ⟨i.1 + v, Finset.mem_image_of_mem _ i.2⟩)
      fun i => τ ⟨i.1 + v, Finset.mem_image_of_mem _ i.2⟩ := by
  let g : W → shiftWindow v W := fun i => ⟨i.1 + v, Finset.mem_image_of_mem _ i.2⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i k h => Subtype.ext (add_right_cancel (congrArg Subtype.val h)), fun k => ?_⟩
    obtain ⟨i, hi, hk⟩ := Finset.mem_image.mp k.2
    exact ⟨⟨i, hi⟩, Subtype.ext hk⟩
  rw [windowMat_eq, windowMat_eq, ← spinMat_comp hg (site_injective hinj x)]
  refine congrArg (fun e => spinMat φ e (σ ∘ g) (τ ∘ g)) (funext fun i => ?_)
  simp only [Function.comp_apply, g, toTorus_add']
  abel

/-- Averages are translation invariant up to the variation of the weights. -/
lemma norm_avgFam_shift_sub_le {B : ℝ} {v : Fin d → ℤ}
    (hinj : Function.Injective fun i : shiftWindow v W => toTorus L i.1)
    (hinj' : Function.Injective fun i : W => toTorus L i.1)
    (hB : ∑ ω, ∑ x, |w ω x - w ω (x + toTorus L v)| * nsq (Ψ ω) ≤ B * (L : ℝ) ^ d)
    (σ τ : shiftWindow v W → Fin 2) :
    ‖avgFam Ψ w (shiftWindow v W) σ τ - avgFam Ψ w W
      (fun i => σ ⟨i.1 + v, Finset.mem_image_of_mem _ i.2⟩)
      fun i => τ ⟨i.1 + v, Finset.mem_image_of_mem _ i.2⟩‖ ≤ B := by
  unfold avgFam
  rw [← sum_translate (toTorus L v) fun x => ∑ ω, (w ω x : ℂ) * windowMat (Ψ ω) x W _ _]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [windowMat_shift hinj, ← Finset.sum_sub_distrib, ← sub_mul]
  refine norm_avg_le (F := fun ω x => ((w ω x : ℂ) - (w ω (x + toTorus L v) : ℂ)) *
    windowMat (Ψ ω) (x + toTorus L v) W _ _) (fun ω x => ?_) hB
  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_windowMat_le hinj' _ _ _ _) (abs_nonneg _)

/-! ### Singlets of the unit bonds -/

/-- The exchange of the two sites of the bond `{0, e_j}`. -/
def bondFlip (j : Fin d) (x : unitBond j) : unitBond j := ⟨Pi.single j 1 - x.1, by
  have hx := x.2
  simp only [unitBond, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with h | h <;> simp [h]⟩

/-- Expectation of the exchange of the two spins of the bond `{0, e_j}`. -/
def flipTr (j : Fin d) : Matrix (unitBond j → Fin 2) (unitBond j → Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun M := ∑ σ : unitBond j → Fin 2, M (fun x => σ (bondFlip j x)) σ
  map_add' M M' := by simp [Finset.sum_add_distrib]
  map_smul' z M := by simp [Finset.mul_sum]

omit [NeZero L] in
lemma bondSinglet_eq (ω : LocalFamily d) (j : Fin d) :
    bondSinglet ω j = (1 - (flipTr j (ω (unitBond j))).re) / 2 := rfl

/-- Singlet expectation of a matrix on the bond `{0, e_j}`, not normalized. -/
def bondNum (F : LocalFamily d) (j : Fin d) : ℝ :=
  ((F (unitBond j)).trace - flipTr j (F (unitBond j))).re / 2

omit [NeZero L] in
lemma toTorus_single' (j : Fin d) : toTorus L (Pi.single j 1) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h; simp [toTorus]
  · simp [toTorus, h]

omit [NeZero L] in
lemma toTorus_zero' : toTorus L (0 : Fin d → ℤ) = 0 := by
  funext i; simp [toTorus]

lemma window_bond (j : Fin d) (hinj : Function.Injective fun i : unitBond j => toTorus L i.1)
    (φ : TJConf (Site d L) → ℂ) (x : Site d L) :
    ((Matrix.of (windowMat φ x (unitBond j))).trace -
      flipTr j (Matrix.of (windowMat φ x (unitBond j)))).re / 2 =
      Crossover.sngl x (x + Pi.single j 1) φ := by
  have hmem : ∀ i : unitBond j, i.1 = 0 ∨ i.1 = Pi.single j 1 := fun i => by
    have := i.2
    simpa only [unitBond, Finset.mem_insert, Finset.mem_singleton] using this
  have hfl : Function.Involutive (bondFlip j) := fun i => Subtype.ext (by simp [bondFlip])
  have h1 := sngl_eq_spinMat (φ := φ) (site_injective hinj x) (u := x) (v := x + Pi.single j 1) hfl
    (fun i => ?_) (fun y => ?_)
  · rw [← h1]
    refine congrArg (fun z : ℂ => z.re / 2) (congrArg₂ _ ?_ ?_)
    · exact Finset.sum_congr rfl fun σ _ => windowMat_eq _ _ _ _ _
    · exact Finset.sum_congr rfl fun σ _ => windowMat_eq _ _ _ _ _
  · rcases hmem i with h | h
    · simp only [bondFlip, h, sub_zero, toTorus_single', toTorus_zero', add_zero, Equiv.swap_apply_left]
    · simp only [bondFlip, h, sub_self, toTorus_single', toTorus_zero', add_zero, Equiv.swap_apply_right]
  · constructor
    · rintro ⟨i, rfl⟩
      rcases hmem i with h | h
      · left; simp only [h, toTorus_zero', add_zero]
      · right; simp only [h, toTorus_single']
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by simp [unitBond]⟩, by simp only [toTorus_zero', add_zero]⟩
      · exact ⟨⟨Pi.single j 1, by simp [unitBond]⟩, by simp only [toTorus_single']⟩

lemma bondNum_avgFam (j : Fin d) (hinj : Function.Injective fun i : unitBond j => toTorus L i.1) :
    bondNum (avgFam Ψ w) j =
      ((L : ℝ) ^ d)⁻¹ * ∑ ω, ∑ x, w ω x * Crossover.sngl x (x + Pi.single j 1) (Ψ ω) := by
  have h1 := map_avgFam (Ψ := Ψ) (w := w) (W := unitBond j)
    (Matrix.traceLinearMap (unitBond j → Fin 2) ℂ ℂ - flipTr j)
  simp only [LinearMap.sub_apply, Matrix.traceLinearMap_apply] at h1
  have e : ((L : ℂ) ^ d)⁻¹ = ((((L : ℝ) ^ d)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  unfold bondNum
  rw [h1, e, Complex.re_ofReal_mul, Finset.sum_comm, Complex.re_sum, mul_div_assoc, Finset.sum_div]
  refine congrArg _ (Finset.sum_congr rfl fun ω _ => ?_)
  rw [Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_ofReal_mul, mul_div_assoc, window_bond j hinj]

/-! ### Cells -/

omit [NeZero L] in
lemma sngl_symm' {V : Type*} [Fintype V] [DecidableEq V] (i j : V) (ψ : TJConf V → ℂ) :
    Crossover.sngl i j ψ = Crossover.sngl j i ψ := by
  unfold Crossover.sngl swapAt
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Equiv.swap_comm]
  simp only [and_comm]

/-- A symmetric sum over ordered bonds is a sum over the positive directions. -/
lemma half_sum_adj (hL : 3 ≤ L) (F : Site d L → Site d L → ℝ) (hF : ∀ x y, F x y = F y x) :
    1 / 2 * ∑ x, ∑ y, (if (torusGraph d L).Adj x y then F x y else 0) =
      ∑ x, ∑ j, F x (x + Pi.single j 1) := by
  classical
  have h1 : ∀ x, ∑ y, (if (torusGraph d L).Adj x y then F x y else 0) =
      ∑ p, F x (Crossover.stepBy p x) := by
    intro x
    rw [← Finset.sum_filter]
    have : (Finset.univ.filter fun y => (torusGraph d L).Adj x y) =
        Finset.univ.image fun p => Crossover.stepBy p x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => (Crossover.exists_stepBy h).imp fun p hp => hp.symm,
        fun ⟨p, hp⟩ => hp ▸ Crossover.adj_stepBy (by omega) p x⟩
    rw [this, Finset.sum_image (Crossover.stepBy_injective hL x).injOn]
  simp_rw [h1, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  have h2 : ∑ x, ∑ j, F x (Crossover.stepBy (j, false) x) = ∑ x, ∑ j, F x (x + Pi.single j 1) := by
    refine Finset.sum_comm.trans (Eq.trans ?_ Finset.sum_comm)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_translate (Pi.single j 1) fun x => F x (Crossover.stepBy (j, false) x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hF]
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk; simp [Crossover.stepBy]
    · simp [Crossover.stepBy, hk]
  have h3 : ∑ x, ∑ j, F x (Crossover.stepBy (j, true) x) = ∑ x, ∑ j, F x (x + Pi.single j 1) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Crossover.stepBy]
  rw [h2, h3]
  ring

/-- Singlets on the bonds that start in the cells `S`, compared with the bonds inside the cells. -/
lemma sum_cells_singlets (hL : 3 ≤ L) (l : ℕ) (S : Finset (Fin d → Fin (L + 1)))
    (φ : TJConf (Site d L) → ℂ) :
    |∑ j, ∑ x, (if torCell l x ∈ S then (1 : ℝ) else 0) * Crossover.sngl x (x + Pi.single j 1) φ -
        ∑ i ∈ S, cellSinglets l i φ| ≤
      (∑ j : Fin d, ((Finset.univ.filter fun x : Site d L =>
        torCell l (x + toTorus L (Pi.single j 1)) ≠ torCell l x).card : ℝ)) * nsq φ := by
  have h1 : ∑ i ∈ S, cellSinglets l i φ = ∑ x, ∑ j,
      if torCell l x ∈ S ∧ torCell l (x + Pi.single j 1) = torCell l x then
        Crossover.sngl x (x + Pi.single j 1) φ else 0 := by
    rw [← half_sum_adj hL (fun x y => if torCell l x ∈ S ∧ torCell l y = torCell l x then
      Crossover.sngl x y φ else 0)]
    · unfold cellSinglets
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases ha : (torusGraph d L).Adj x y
      · simp only [ha, true_and, ite_true]
        by_cases hx : torCell l x ∈ S
        · rw [Finset.sum_eq_single (torCell l x)
            (fun i _ hi => ite_eq_right fun h => hi h.1.symm) fun h => absurd hx h]
          simp only [hx, true_and]
        · rw [ite_eq_right fun h : torCell l x ∈ S ∧ torCell l y = torCell l x => hx h.1]
          refine Finset.sum_eq_zero fun i hi => ?_
          split_ifs with h
          · exact absurd (h.1.symm ▸ hi) hx
          · rfl
      · simp [ha]
    · intro x y
      rw [sngl_symm' x y]
      have hs : ∀ a b : Site d L, torCell l a ∈ S ∧ torCell l b = torCell l a →
          torCell l b ∈ S ∧ torCell l a = torCell l b := fun a b h => ⟨h.2 ▸ h.1, h.2.symm⟩
      exact if_congr ⟨hs x y, hs y x⟩ rfl rfl
  rw [h1, Finset.sum_comm (f := fun x j => if torCell l x ∈ S ∧ _ then _ else _),
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have h2 := Crossover.sngl_nonneg x (x + Pi.single j 1) φ
  have h3 := Crossover.sngl_le_nsq x (x + Pi.single j 1) φ
  have h4 := nsq_nonneg φ
  rw [toTorus_single']
  by_cases hx : torCell l x ∈ S <;>
    by_cases hc : torCell l (x + Pi.single j 1) = torCell l x <;>
    simp [hx, hc, abs_of_nonneg h2, h3, h4]

end HubbardCoexistence.Phys.PhaseLimit
