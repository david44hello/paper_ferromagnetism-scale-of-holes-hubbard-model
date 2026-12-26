-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.Singlet
import all HubbardDoping.Body.Reduce
import all HubbardDoping.Body.Bonds

/-! # The singlet of two spins in neighbouring cells: the sum over all pairs -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory Classical

section Auxiliary

variable {L : ℕ} [NeZero L]

private def singletSum_cells (l M : ℕ) (v : T2 L) (a : Fin 2) (s : T2 L) : Prop :=
  cellIdx l v s ≠ cellIdx l v (sh a M s) ∧
    ∃ k, 2 ≤ k ∧ k < M ∧
      (∀ i ≤ k, cellIdx l v (sh a i (s - ee a)) = cellIdx l v s) ∧
      ∀ i, k < i → i ≤ M + 2 →
        cellIdx l v (sh a i (s - ee a)) = cellIdx l v (sh a M s)

private def singletSum_energy (κ : ℝ) (l : ℕ) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (s s' z : T2 L) : ℝ :=
  (if s ∉ insert z Y ∧ s' ∉ insert z Y then
      HubbardDoping.Spin.pairE s s' (g z) else 0) +
    (κ ^ 2 + 1 / (l : ℝ) ^ 2) *
      ((sitePairs l Y z s (g z) + sitePairs l Y z s' (g z)) / (l : ℝ) ^ 2) +
    sqn (g z) / (l : ℝ) ^ 4

private def singletSum_majorant (κ : ℝ) (l M : ℕ) (v : T2 L)
    (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (s : T2 L) : ℝ :=
  if singletSum_cells l M v a s then
    singletSum_energy κ l Y g s (sh a M s) (s - ee a) +
      singletSum_energy κ l Y g s (sh a M s) (sh a M s + ee a)
  else 0

private lemma singletSum_sh_zero (a : Fin 2) (x : T2 L) :
    sh a 0 x = x := by
  simp [sh]

private lemma singletSum_sh_one (a : Fin 2) (s : T2 L) :
    sh a 1 (s - ee a) = s := by
  ext j
  by_cases hj : j = a
  · subst j
    simp [sh, ee, Pi.single_apply] <;> ring
  · simp [sh, ee, Pi.single_apply, hj, Ne.symm hj]

private lemma singletSum_sh_next (a : Fin 2) (M : ℕ) (s : T2 L) :
    sh a (M + 1) (s - ee a) = sh a M s := by
  ext j
  by_cases hj : j = a
  · subst j
    simp [sh, ee, Pi.single_apply, Nat.cast_add] <;> ring
  · simp [sh, ee, Pi.single_apply, hj, Ne.symm hj]

private lemma singletSum_sh_right (a : Fin 2) (M : ℕ) (s : T2 L) :
    sh a (M + 2) (s - ee a) = sh a M s + ee a := by
  ext j
  by_cases hj : j = a
  · subst j
    simp [sh, ee, Pi.single_apply, Nat.cast_add] <;> ring
  · simp [sh, ee, Pi.single_apply, hj, Ne.symm hj]

private lemma singletSum_cells_of_line
    (κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (s : T2 L)
    (h : LineOK κ l v Y ω a M s) :
    singletSum_cells l M v a s :=
  ⟨h.2.1, h.2.2.2⟩

private lemma singletSum_endpoint_cells
    (l M : ℕ) (v : T2 L) (a : Fin 2) (s : T2 L)
    (h : singletSum_cells l M v a s) :
    cellIdx l v (s - ee a) = cellIdx l v s ∧
      cellIdx l v (sh a M s + ee a) = cellIdx l v (sh a M s) := by
  rcases h.2 with ⟨k, hk, hkM, hfirst, hlast⟩
  constructor
  · have hz := hfirst 0 (by omega)
    simpa only [singletSum_sh_zero] using hz
  · have hz := hlast (M + 2) (by omega) (le_refl _)
    simpa only [singletSum_sh_right] using hz

private lemma singletSum_endpoint_ne
    (l M : ℕ) (v : T2 L) (a : Fin 2) (s : T2 L)
    (h : singletSum_cells l M v a s) :
    s ≠ s - ee a ∧ sh a M s ≠ sh a M s + ee a := by
  have he : ee a ≠ (0 : T2 L) := by
    intro he
    have hone : (1 : ZMod L) = 0 := by
      have ha := congrFun he a
      simpa [ee, Pi.single_apply] using ha
    have hM : (M : ZMod L) = 0 := by
      calc
        (M : ZMod L) = (M : ZMod L) * 1 := (mul_one _).symm
        _ = 0 := by rw [hone, mul_zero]
    have hs : sh a M s = s := by
      simp [sh, hM]
    exact h.1 (congrArg (cellIdx l v) hs.symm)
  constructor
  · intro hs
    apply he
    have hs' : s = s + ee a := sub_eq_iff_eq_add.mp hs.symm
    have heq : s + ee a = s + 0 := by
      simpa only [add_zero] using hs'.symm
    exact add_left_cancel heq
  · intro hs
    apply he
    have heq : sh a M s + ee a = sh a M s + 0 := by
      simpa only [add_zero] using hs.symm
    exact add_left_cancel heq

private lemma singletSum_cross_endpoint_ne
    (l M : ℕ) (v : T2 L) (a : Fin 2) (s : T2 L)
    (h : singletSum_cells l M v a s) :
    sh a M s ≠ s - ee a ∧ s ≠ sh a M s + ee a := by
  have hc := singletSum_endpoint_cells l M v a s h
  constructor
  · intro hs
    exact h.1 (hc.1.symm.trans (congrArg (cellIdx l v) hs.symm))
  · intro hs
    exact h.1 ((congrArg (cellIdx l v) hs).trans hc.2)

private lemma singletSum_unflipped_endpoints
    (l M : ℕ) (v : T2 L) (a : Fin 2) (s : T2 L)
    (ω : T2 L → Label (T2 L))
    (h : ∀ i ≤ M + 2, ¬Flipped l v ω (sh a i (s - ee a))) :
    ¬Flipped l v ω s ∧ ¬Flipped l v ω (sh a M s) := by
  constructor
  · have hs := h 1 (by omega)
    simpa only [singletSum_sh_one] using hs
  · have hs := h (M + 1) (by omega)
    simpa only [singletSum_sh_next] using hs

omit [NeZero L] in
/-- A site near a shifted site. -/
private lemma singletSum_shift {r t : ℕ} (a : Fin 2) (c : ℤ) (hc : |c| ≤ t) {x q : T2 L}
    (hn : Near r (x + Pi.single a (c : ZMod L)) q) : Near (r + t) x q := by
  obtain ⟨u, hu, rfl⟩ := hn
  refine ⟨fun j => u j + (Pi.single a c : Fin 2 → ℤ) j, fun j => ?_, ?_⟩
  · push_cast
    refine (abs_add_le _ _).trans (add_le_add (hu j) ?_)
    by_cases h : j = a
    · subst h
      simpa using hc
    · simp [h]
  · funext j
    by_cases h : j = a
    · subst h
      simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add]
      ring
    · simp only [Pi.add_apply, Pi.single_eq_of_ne h, Int.cast_add, Int.cast_zero]
      ring

private lemma singletSum_near
    (l M : ℕ) (v : T2 L) (a : Fin 2) (s : T2 L)
    (hl : 5 ≤ l) (hL : 16 * l ≤ L) (hM : 1 ≤ M) (hMl : M ≤ l)
    (h : singletSum_cells l M v a s) :
    (∀ r, cellIdx l v r = cellIdx l v s ∨
        cellIdx l v r = cellIdx l v (sh a M s) →
      Near (4 * l) (s - ee a) r) ∧
    (∀ r, cellIdx l v r = cellIdx l v s ∨
        cellIdx l v r = cellIdx l v (sh a M s) →
      Near (4 * l) (sh a M s + ee a) r) := by
  have hc := singletSum_endpoint_cells l M v a s h
  have hM' : |((M : ℤ) + 1)| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  have hM'' : |(-((M : ℤ) + 1))| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_neg]
    exact hM'
  have e1 : (s - ee a) + Pi.single a (((M : ℤ) + 1 : ℤ) : ZMod L) = sh a M s := by
    ext j
    by_cases hj : j = a
    · subst hj
      simp [sh, ee] <;> ring
    · simp [sh, ee, hj]
  have e2 : (sh a M s + ee a) + Pi.single a ((-((M : ℤ) + 1) : ℤ) : ZMod L) = s := by
    ext j
    by_cases hj : j = a
    · subst hj
      simp [sh, ee] <;> ring
    · simp [sh, ee, hj]
  constructor
  · rintro r (hr | hr)
    · exact near_own_cell l hl hL v _ r (hr.trans hc.1.symm)
    · have h1 := near_of_same_cell l (by omega) (by omega) v (sh a M s) r hr.symm
      rw [← e1] at h1
      exact near_mono (by omega) (singletSum_shift a _ hM' h1)
  · rintro r (hr | hr)
    · have h1 := near_of_same_cell l (by omega) (by omega) v s r hr.symm
      have h2 : Near (2 * l) ((sh a M s + ee a) + Pi.single a ((-((M : ℤ) + 1) : ℤ) : ZMod L)) r := by
        rw [e2]
        exact h1
      exact near_mono (by omega) (singletSum_shift a _ hM'' h2)
    · exact near_own_cell l hl hL v _ r (hr.trans hc.2.symm)

private lemma singletSum_amp_hole
    (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) (Y : Finset (T2 L)) :
    IsHoleFamily Y (amp sg f Y) := reduction_amp_hole sg f hf Y

private lemma singletSum_energy_nonneg (κ : ℝ) (l : ℕ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (s s' z : T2 L) :
    0 ≤ singletSum_energy κ l Y g s s' z := by
  unfold singletSum_energy
  have h1 := reduction_site_nonneg l Y z s (g z)
  have h2 := reduction_site_nonneg l Y z s' (g z)
  have h3 := reduction_sqn_nonneg (g z)
  have h4 : 0 ≤ (if s ∉ insert z Y ∧ s' ∉ insert z Y then HubbardDoping.Spin.pairE s s' (g z) else 0) := by
    split_ifs
    · exact reduction_pair_nonneg _ _ _
    · exact le_rfl
  positivity

omit [NeZero L] in
private lemma singletSum_cast (a : Fin 2) (c : ℤ) :
    (fun j => ((Pi.single a c : Fin 2 → ℤ) j : ZMod L)) = (Pi.single a (c : ZMod L) : T2 L) := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp
  · simp [hj]

end Auxiliary

private lemma singletSum_label_estimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l M : ℕ) (v : T2 L) (κ : ℝ)
        (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2),
        5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
        1 ≤ M → M ≤ l → IsHoleFamily Y g →
        Integrable (fun ω => errSing κ l v Y g a M ω) (allMeasure _ _) ∧
        (∫ ω, errSing κ l v Y g a M ω ∂allMeasure _ _) ≤
          C * ∑ s, singletSum_majorant κ l M v Y g a s := by
  classical
  rcases singlet_identity with ⟨C, hC, hid⟩
  refine ⟨C, hC, ?_⟩
  intro L inst l M v κ Y g a hl hL hκ hκ1 hM hMl hg
  let H : T2 L → (T2 L → Label (T2 L)) → ℝ := fun s ω =>
    if LineOK κ l v Y ω a M s then
      ‖singR l v Y g ω s (sh a M s) (s - ee a)‖ ^ 2 +
        ‖singR l v Y g ω s (sh a M s) (sh a M s + ee a)‖ ^ 2
    else 0
  have hterm : ∀ s,
      Integrable (H s) (allMeasure _ _) ∧
        (∫ ω, H s ω ∂allMeasure _ _) ≤
          C * singletSum_majorant κ l M v Y g a s := by
    intro s
    by_cases hstatic : singletSum_cells l M v a s
    · have hcells := singletSum_endpoint_cells l M v a s hstatic
      have hne := singletSum_endpoint_ne l M v a s hstatic
      have hcross := singletSum_cross_endpoint_ne l M v a s hstatic
      have hnear := singletSum_near l M v a s hl hL hM hMl hstatic
      have hleft :=
        hid L l v κ Y g s (sh a M s) (s - ee a)
          hl hL hκ hκ1 hg hne.1 hcross.1 hstatic.1
          (Or.inl hcells.1) hnear.1
      have hright :=
        hid L l v κ Y g s (sh a M s) (sh a M s + ee a)
          hl hL hκ hκ1 hg hcross.2 hne.2 hstatic.1
          (Or.inr hcells.2) hnear.2
      let W : (T2 L → Label (T2 L)) → Prop := fun ω =>
        WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v (sh a M s)) ∧
          ¬Flipped l v ω s ∧ ¬Flipped l v ω (sh a M s)
      let f₁ : (T2 L → Label (T2 L)) → ℝ := fun ω =>
        if W ω then ‖singR l v Y g ω s (sh a M s) (s - ee a)‖ ^ 2 else 0
      let f₂ : (T2 L → Label (T2 L)) → ℝ := fun ω =>
        if W ω then
          ‖singR l v Y g ω s (sh a M s) (sh a M s + ee a)‖ ^ 2
        else 0
      have hi₁ : Integrable f₁ (allMeasure _ _) := hleft.1
      have hi₂ : Integrable f₂ (allMeasure _ _) := hright.1
      have hb₁ : (∫ ω, f₁ ω ∂allMeasure _ _) ≤
          C * singletSum_energy κ l Y g s (sh a M s) (s - ee a) :=
        hleft.2
      have hb₂ : (∫ ω, f₂ ω ∂allMeasure _ _) ≤
          C * singletSum_energy κ l Y g s (sh a M s) (sh a M s + ee a) :=
        hright.2
      let F : (T2 L → Label (T2 L)) → ℝ := fun ω => f₁ ω + f₂ ω
      let B : Set (T2 L → Label (T2 L)) :=
        {ω | ∀ i ≤ M + 2, ¬Flipped l v ω (sh a i (s - ee a))}
      have hB : MeasurableSet B := by
        simpa only [B, Flipped] using
          (measurable_flips (L := L)
            (fun flips => ∀ i ≤ M + 2,
              sh a i (s - ee a) ∉
                flips (cellIdx l v (sh a i (s - ee a)))))
      have hFi : Integrable F (allMeasure _ _) := hi₁.add hi₂
      have hF0 : ∀ ω, 0 ≤ F ω := by
        intro ω
        dsimp [F, f₁, f₂]
        split_ifs <;> positivity
      have hH : H s = B.indicator F := by
        funext ω
        by_cases hb : ω ∈ B
        · have hn := singletSum_unflipped_endpoints l M v a s ω hb
          by_cases hw :
              WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v (sh a M s))
          · have hline : LineOK κ l v Y ω a M s :=
              ⟨hw, hstatic.1, hb, hstatic.2⟩
            have hW : W ω := ⟨hw, hn.1, hn.2⟩
            simp only [H, ite_eq_left hline, Set.indicator_of_mem hb,
              F, f₁, f₂, ite_eq_left hW]
          · have hline : ¬LineOK κ l v Y ω a M s := fun h => hw h.1
            have hW : ¬W ω := fun h => hw h.1
            simp only [H, ite_eq_right hline, Set.indicator_of_mem hb,
              F, f₁, f₂, ite_eq_right hW, add_zero]
        · have hline : ¬LineOK κ l v Y ω a M s :=
            fun h => hb h.2.2.1
          simp only [H, ite_eq_right hline, Set.indicator_of_notMem hb]
      have hHi : Integrable (H s) (allMeasure _ _) := by
        rw [hH]
        exact hFi.indicator hB
      have hmono :
          (∫ ω, H s ω ∂allMeasure _ _) ≤
            ∫ ω, F ω ∂allMeasure _ _ := by
        apply integral_mono hHi hFi
        intro ω
        rw [hH]
        by_cases hb : ω ∈ B
        · simp only [Set.indicator_of_mem hb, le_refl]
        · simpa only [Set.indicator_of_notMem hb] using hF0 ω
      refine ⟨hHi, ?_⟩
      calc
        (∫ ω, H s ω ∂allMeasure _ _) ≤
            ∫ ω, F ω ∂allMeasure _ _ := hmono
        _ = (∫ ω, f₁ ω ∂allMeasure _ _) +
            (∫ ω, f₂ ω ∂allMeasure _ _) := integral_add hi₁ hi₂
        _ ≤ C * singletSum_energy κ l Y g s (sh a M s) (s - ee a) +
            C * singletSum_energy κ l Y g s (sh a M s)
              (sh a M s + ee a) := add_le_add hb₁ hb₂
        _ = C * singletSum_majorant κ l M v Y g a s := by
          simp only [singletSum_majorant, ite_eq_left hstatic, mul_add]
    · have hbad : ∀ ω, ¬LineOK κ l v Y ω a M s := by
        intro ω h
        exact hstatic (singletSum_cells_of_line κ l M v Y ω a s h)
      have hzero : H s = fun _ => 0 := by
        funext ω
        simp only [H, ite_eq_right (hbad ω)]
      constructor <;> simp [hzero, singletSum_majorant, hstatic]
  constructor
  · change Integrable (fun ω => ∑ s, H s ω) (allMeasure _ _)
    exact integrable_finsetSum _ (fun s _ => (hterm s).1)
  · change (∫ ω, (∑ s, H s ω) ∂allMeasure _ _) ≤ _
    rw [integral_finsetSum _ (fun s _ => (hterm s).1)]
    calc
      (∑ s, ∫ ω, H s ω ∂allMeasure _ _) ≤
          ∑ s, C * singletSum_majorant κ l M v Y g a s :=
        Finset.sum_le_sum (fun s _ => (hterm s).2)
      _ = C * ∑ s, singletSum_majorant κ l M v Y g a s := by
        rw [Finset.mul_sum]

/-- The sums of the singlets for two fixed offsets from the hole. -/
private lemma singletSum_offsets (hloop : LoopBound 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ) [NeZero L] (l M : ℕ) (sg : T2 L → T2 L → ℝ)
      (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (u u' : Fin 2 → ℤ), 5 ≤ l → 4 * A * l ≤ L → 1 ≤ M → M ≤ l →
      IsSignRule sg → (∀ X, Dummy X (f X)) → (∀ j, |u j| ≤ ((M + 1 : ℕ) : ℤ)) → (∀ j, |u' j| ≤ ((M + 1 : ℕ) : ℤ)) →
      u ≠ 0 → u' ≠ 0 → u ≠ u' →
      (∑ Y : Finset (T2 L), ∑ x : T2 L, reduction_loopTerm Y x u u' (amp sg f Y x)) ≤
        4 * A * ((M : ℝ) ^ 2 * kinSum sg f) ∧
      (∑ Y : Finset (T2 L), ∑ x : T2 L, sitePairs l Y x (x + fun j => (u j : ZMod L)) (amp sg f Y x)) ≤
        1296 * A * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinSum sg f) := by
  obtain ⟨A, hA, hbound⟩ := hloop
  refine ⟨A, hA, ?_⟩
  intro L _ l M sg f u u' hl hL hM hMl hsg hf hu hu' hu0 hu0' hne
  have hk := reduction_kin_nonneg sg f
  have hAL : A * ((4 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
    push_cast
    linarith
  have hM1 : ((M + 1 : ℕ) : ℝ) ≤ ((4 * l : ℕ) : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ 4 * l)
  constructor
  · have h := hbound L (M + 1) sg f u u' (by omega) ((mul_le_mul_of_nonneg_left hM1 hA.le).trans hAL) hsg hf hu hu'
      hu0 hu0' hne
    refine h.trans ?_
    have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by
      push_cast
      nlinarith
    calc
      A * ((M + 1 : ℕ) : ℝ) ^ 2 * kinSum sg f ≤ A * (4 * (M : ℝ) ^ 2) * kinSum sg f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA.le) hk
      _ = _ := by ring
  · have hbase : 0 ≤ 16 * A * ((l : ℝ) ^ 2 * kinSum sg f) := by positivity
    have hterm (w : Fin 2 → ℤ) (hw : ∀ j, |w j| ≤ ((4 * l : ℕ) : ℤ)) :
        (∑ Y : Finset (T2 L), ∑ x : T2 L, reduction_loopTerm Y x u w (amp sg f Y x)) ≤
          16 * A * ((l : ℝ) ^ 2 * kinSum sg f) := by
      by_cases hzero : u = 0 ∨ w = 0 ∨ u = w
      · have hz (Y : Finset (T2 L)) (x : T2 L) : reduction_loopTerm Y x u w (amp sg f Y x) = 0 :=
          reduction_loop_degenerate Y x u w (amp sg f Y x) hzero
        simp only [hz, Finset.sum_const_zero]
        exact hbase
      · have hw0 : w ≠ 0 := fun h => hzero (Or.inr (Or.inl h))
        have hw1 : u ≠ w := fun h => hzero (Or.inr (Or.inr h))
        refine (hbound L (4 * l) sg f u w (by omega) hAL hsg hf (fun j => (hu j).trans (by omega)) hw hu0 hw0
          hw1).trans (le_of_eq ?_)
        push_cast
        ring
    calc
      _ ≤ ∑ Y : Finset (T2 L), ∑ x : T2 L, ∑ i : reduction_offsets 2 l,
          reduction_loopTerm Y x u (reduction_offset l i) (amp sg f Y x) :=
        Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => reduction_site_offset_sum l Y x u (amp sg f Y x)
      _ = ∑ i : reduction_offsets 2 l, ∑ Y : Finset (T2 L), ∑ x : T2 L,
          reduction_loopTerm Y x u (reduction_offset l i) (amp sg f Y x) := reduction_sum_rotate _
      _ ≤ ∑ _i : reduction_offsets 2 l, 16 * A * ((l : ℝ) ^ 2 * kinSum sg f) :=
        Finset.sum_le_sum fun i _ => hterm (reduction_offset l i) (reduction_offset_bound l i)
      _ = (Fintype.card (reduction_offsets 2 l) : ℝ) * (16 * A * ((l : ℝ) ^ 2 * kinSum sg f)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((9 : ℝ) ^ 2 * (l : ℝ) ^ 2) * (16 * A * ((l : ℝ) ^ 2 * kinSum sg f)) :=
        mul_le_mul_of_nonneg_right (reduction_offsets_card l (by omega)) hbase
      _ = _ := by ring

/-- The sum of the energies for two fixed offsets from the hole. -/
private lemma singletSum_energy_sum (hloop : LoopBound 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ) [NeZero L] (l M : ℕ) (κ : ℝ) (sg : T2 L → T2 L → ℝ)
      (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (u u' : Fin 2 → ℤ), 5 ≤ l → 4 * A * l ≤ L → 1 ≤ M → M ≤ l →
      IsSignRule sg → (∀ X, Dummy X (f X)) → (∀ j, |u j| ≤ ((M + 1 : ℕ) : ℤ)) → (∀ j, |u' j| ≤ ((M + 1 : ℕ) : ℤ)) →
      u ≠ 0 → u' ≠ 0 → u ≠ u' →
      ∑ Y : Finset (T2 L), ∑ z : T2 L, singletSum_energy κ l Y (amp sg f Y) (z + fun j => (u j : ZMod L))
        (z + fun j => (u' j : ZMod L)) z ≤
      4 * A * ((M : ℝ) ^ 2 * kinSum sg f) + 2592 * A * ((κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f) +
        holeSum sg f / (l : ℝ) ^ 4 := by
  obtain ⟨A, hA, h⟩ := singletSum_offsets hloop
  refine ⟨A, hA, ?_⟩
  intro L _ l M κ sg f u u' hl hL hM hMl hsg hf hu hu' hu0 hu0' hne
  obtain ⟨h1, h2⟩ := h L l M sg f u u' hl hL hM hMl hsg hf hu hu' hu0 hu0' hne
  obtain ⟨-, h3⟩ := h L l M sg f u' u hl hL hM hMl hsg hf hu' hu hu0' hu0 hne.symm
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hsum : ∑ Y : Finset (T2 L), ∑ z : T2 L, singletSum_energy κ l Y (amp sg f Y) (z + fun j => (u j : ZMod L))
        (z + fun j => (u' j : ZMod L)) z =
      (∑ Y : Finset (T2 L), ∑ x : T2 L, reduction_loopTerm Y x u u' (amp sg f Y x)) +
      (κ ^ 2 + 1 / (l : ℝ) ^ 2) *
        (((∑ Y : Finset (T2 L), ∑ x : T2 L, sitePairs l Y x (x + fun j => (u j : ZMod L)) (amp sg f Y x)) +
          (∑ Y : Finset (T2 L), ∑ x : T2 L, sitePairs l Y x (x + fun j => (u' j : ZMod L)) (amp sg f Y x))) /
            (l : ℝ) ^ 2) +
      holeSum sg f / (l : ℝ) ^ 4 := by
    unfold holeSum
    simp only [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun z _ => ?_
    unfold singletSum_energy reduction_loopTerm
    congr!
  rw [hsum]
  refine add_le_add (add_le_add h1 ?_) le_rfl
  have h4 := add_le_add h2 h3
  have h5 : 0 ≤ κ ^ 2 + 1 / (l : ℝ) ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hl0.le) h5).trans (le_of_eq ?_)
  field_simp
  ring

private lemma singletSum_loop_estimate
    (hloop : LoopBound 2) (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ 16 ≤ C ∧
      ∀ (L : ℕ) [NeZero L] (l M : ℕ) (v : T2 L) (κ : ℝ)
        (sg : T2 L → T2 L → ℝ)
        (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (a : Fin 2),
        5 ≤ l → C * l ≤ L → 1 ≤ M → M ≤ l →
        IsSignRule sg → (∀ X, Dummy X (f X)) →
        D * (∑ Y : Finset (T2 L), ∑ s,
          singletSum_majorant κ l M v Y (amp sg f Y) a s) ≤
          C * ((M : ℝ) ^ 2 * kinSum sg f +
            (κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f +
            holeSum sg f / (l : ℝ) ^ 4) := by
  obtain ⟨A, hA, h⟩ := singletSum_energy_sum hloop
  refine ⟨16 + 4 * A + D * (46656 * A + 8 * A + 2), by positivity, ?_, ?_⟩
  · have h1 : 0 ≤ 4 * A + D * (46656 * A + 8 * A + 2) := by positivity
    linarith
  intro L _ l M v κ sg f a hl hL hM hMl hsg hf
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hAL : 4 * A * l ≤ L := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hl0) hL
    have h1 : 0 ≤ D * (46656 * A + 8 * A + 2) := by positivity
    linarith
  have hb (c : ℤ) (hc : |c| ≤ ((M + 1 : ℕ) : ℤ)) : ∀ j, |(Pi.single a c : Fin 2 → ℤ) j| ≤ ((M + 1 : ℕ) : ℤ) := by
    intro j
    by_cases hj : j = a
    · subst hj
      simpa using hc
    · rw [Pi.single_eq_of_ne hj, abs_zero]
      positivity
  have hn (c c' : ℤ) (hc : c ≠ c') : (Pi.single a c : Fin 2 → ℤ) ≠ Pi.single a c' :=
    fun e => hc (Pi.single_injective a e)
  have hn0 (c : ℤ) (hc : c ≠ 0) : (Pi.single a c : Fin 2 → ℤ) ≠ 0 := fun e => hc (by simpa using congrFun e a)
  have c1 : |(1 : ℤ)| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_one]
    omega
  have c2 : |((M : ℤ) + 1)| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  have c3 : |(-1 : ℤ)| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_neg]
    exact c1
  have c4 : |(-((M : ℤ) + 1))| ≤ ((M + 1 : ℕ) : ℤ) := by
    rw [abs_neg]
    exact c2
  have r1 := h L l M κ sg f (Pi.single a 1) (Pi.single a ((M : ℤ) + 1)) hl hAL hM hMl hsg hf (hb _ c1) (hb _ c2)
    (hn0 _ (by omega)) (hn0 _ (by omega)) (hn _ _ (by omega))
  have r2 := h L l M κ sg f (Pi.single a (-((M : ℤ) + 1))) (Pi.single a (-1)) hl hAL hM hMl hsg hf (hb _ c4)
    (hb _ c3) (hn0 _ (by omega)) (hn0 _ (by omega)) (hn _ _ (by omega))
  simp only [singletSum_cast] at r1 r2
  have e1 (Y : Finset (T2 L)) :
      ∑ s : T2 L, singletSum_energy κ l Y (amp sg f Y) s (sh a M s) (s - ee a) =
        ∑ z : T2 L, singletSum_energy κ l Y (amp sg f Y) (z + Pi.single a ((1 : ℤ) : ZMod L))
          (z + Pi.single a (((M : ℤ) + 1 : ℤ) : ZMod L)) z := by
    refine Fintype.sum_equiv (Equiv.subRight (ee a)) _ _ fun s => ?_
    have k1 : (s - ee a) + Pi.single a ((1 : ℤ) : ZMod L) = s := by
      rw [Int.cast_one, sub_add_cancel]
    have k2 : (s - ee a) + Pi.single a (((M : ℤ) + 1 : ℤ) : ZMod L) = sh a M s := by
      ext j
      by_cases hj : j = a
      · subst hj
        simp [sh, ee] <;> ring
      · simp [sh, ee, hj]
    rw [Equiv.subRight_apply, k1, k2]
  have e2 (Y : Finset (T2 L)) :
      ∑ s : T2 L, singletSum_energy κ l Y (amp sg f Y) s (sh a M s) (sh a M s + ee a) =
        ∑ z : T2 L, singletSum_energy κ l Y (amp sg f Y) (z + Pi.single a ((-((M : ℤ) + 1) : ℤ) : ZMod L))
          (z + Pi.single a ((-1 : ℤ) : ZMod L)) z := by
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single a (M : ZMod L) + ee a)) _ _ fun s => ?_
    have k0 : s + (Pi.single a (M : ZMod L) + ee a) = sh a M s + ee a := by
      unfold sh
      rw [add_assoc]
    have k1 : (sh a M s + ee a) + Pi.single a ((-((M : ℤ) + 1) : ℤ) : ZMod L) = s := by
      ext j
      by_cases hj : j = a
      · subst hj
        simp [sh, ee] <;> ring
      · simp [sh, ee, hj]
    have k2 : (sh a M s + ee a) + Pi.single a ((-1 : ℤ) : ZMod L) = sh a M s := by
      ext j
      by_cases hj : j = a
      · subst hj
        simp [sh, ee]
      · simp [sh, ee, hj]
    rw [Equiv.coe_addRight]
    beta_reduce
    rw [k0, k1, k2]
  have hmaj : ∑ Y : Finset (T2 L), ∑ s, singletSum_majorant κ l M v Y (amp sg f Y) a s ≤
      2 * (4 * A * ((M : ℝ) ^ 2 * kinSum sg f) +
        2592 * A * ((κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f) + holeSum sg f / (l : ℝ) ^ 4) := by
    calc
      _ ≤ ∑ Y : Finset (T2 L), ∑ s, (singletSum_energy κ l Y (amp sg f Y) s (sh a M s) (s - ee a) +
          singletSum_energy κ l Y (amp sg f Y) s (sh a M s) (sh a M s + ee a)) := by
        refine Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun s _ => ?_
        unfold singletSum_majorant
        split_ifs
        · exact le_rfl
        · exact add_nonneg (singletSum_energy_nonneg _ _ _ _ _ _ _) (singletSum_energy_nonneg _ _ _ _ _ _ _)
      _ = (∑ Y : Finset (T2 L), ∑ z : T2 L, singletSum_energy κ l Y (amp sg f Y) (z + Pi.single a ((1 : ℤ) : ZMod L))
            (z + Pi.single a (((M : ℤ) + 1 : ℤ) : ZMod L)) z) +
          ∑ Y : Finset (T2 L), ∑ z : T2 L, singletSum_energy κ l Y (amp sg f Y)
            (z + Pi.single a ((-((M : ℤ) + 1) : ℤ) : ZMod L)) (z + Pi.single a ((-1 : ℤ) : ZMod L)) z := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_add_distrib, e1, e2]
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add r1 r2
  have hk := reduction_kin_nonneg sg f
  have hh := reduction_hole_nonneg sg f
  have n1 : 0 ≤ (M : ℝ) ^ 2 * kinSum sg f := by positivity
  have n2 : 0 ≤ (κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f := by positivity
  have n3 : 0 ≤ holeSum sg f / (l : ℝ) ^ 4 := by positivity
  refine (mul_le_mul_of_nonneg_left hmaj hD.le).trans ?_
  generalize (M : ℝ) ^ 2 * kinSum sg f = x1 at *
  generalize (κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f = x2 at *
  generalize holeSum sg f / (l : ℝ) ^ 4 = x3 at *
  have m1 := mul_nonneg hA.le n1
  have m2 := mul_nonneg hA.le n2
  have m3 := mul_nonneg hA.le n3
  have w1 := mul_nonneg hD.le m1
  have w2 := mul_nonneg hD.le m2
  have w3 := mul_nonneg hD.le m3
  have q1 := mul_nonneg hD.le n1
  have q2 := mul_nonneg hD.le n2
  nlinarith

/-- Lemma D.2, summed over all pairs `s`, `s + M e_a` and all positions of the holes. -/
theorem singlet_sum (hloop : LoopBound 2) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l M : ℕ) (v : T2 L) (κ : ℝ)
    (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (a : Fin 2), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
    1 ≤ M → M ≤ l → IsSignRule sg → (∀ X, Dummy X (f X)) →
    (∀ Y, Integrable (fun ω => errSing κ l v Y (amp sg f Y) a M ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, errSing κ l v Y (amp sg f Y) a M ω ∂allMeasure _ _ ≤
      C * ((M : ℝ) ^ 2 * kinSum sg f + (κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f +
        holeSum sg f / (l : ℝ) ^ 4) := by
  classical
  rcases singletSum_label_estimate with ⟨D, hD, hlabel⟩
  rcases singletSum_loop_estimate hloop D hD with ⟨C, hC, hC16, hbound⟩
  refine ⟨C, hC, ?_⟩
  intro L inst l M v κ sg f a hl hL hκ hκ1 hM hMl hsg hf
  have h16 : 16 * l ≤ L := by
    have hreal : (16 : ℝ) * (l : ℝ) ≤ (L : ℝ) :=
      (mul_le_mul_of_nonneg_right hC16 (Nat.cast_nonneg l)).trans hL
    exact_mod_cast hreal
  have hY : ∀ Y : Finset (T2 L),
      Integrable (fun ω => errSing κ l v Y (amp sg f Y) a M ω)
          (allMeasure _ _) ∧
        (∫ ω, errSing κ l v Y (amp sg f Y) a M ω ∂allMeasure _ _) ≤
          D * ∑ s, singletSum_majorant κ l M v Y (amp sg f Y) a s := by
    intro Y
    exact hlabel L l M v κ Y (amp sg f Y) a hl h16 hκ hκ1 hM hMl
      (singletSum_amp_hole sg f hf Y)
  refine ⟨fun Y => (hY Y).1, ?_⟩
  calc
    (∑ Y : Finset (T2 L),
        ∫ ω, errSing κ l v Y (amp sg f Y) a M ω ∂allMeasure _ _) ≤
        ∑ Y : Finset (T2 L),
          D * ∑ s, singletSum_majorant κ l M v Y (amp sg f Y) a s :=
      Finset.sum_le_sum (fun Y _ => (hY Y).2)
    _ = D * (∑ Y : Finset (T2 L), ∑ s,
        singletSum_majorant κ l M v Y (amp sg f Y) a s) := by
      rw [Finset.mul_sum]
    _ ≤ C * ((M : ℝ) ^ 2 * kinSum sg f +
        (κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f +
        holeSum sg f / (l : ℝ) ^ 4) :=
      hbound L l M v κ sg f a hl hL hM hMl hsg hf

end HubbardPlane
