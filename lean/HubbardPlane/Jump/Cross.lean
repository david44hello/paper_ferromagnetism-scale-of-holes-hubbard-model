-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.Errors

/-! # The hole crosses a wall on a line without flipped sites -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

private lemma cross_sq_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y + x by linarith)
  nlinarith

private lemma cross_real_sum_sq {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    (∑ i ∈ s, u i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (u i) ^ 2 := by
  classical
  by_cases hs : s = ∅
  · simp [hs]
  let N : ℝ := s.card
  let S : ℝ := ∑ i ∈ s, u i
  let Q : ℝ := ∑ i ∈ s, (u i) ^ 2
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs))
  have hnonneg : 0 ≤ ∑ i ∈ s, (N * u i - S) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp :
      (∑ i ∈ s, (N * u i - S) ^ 2) =
        N ^ 2 * Q - (2 * N * S) * S + N * S ^ 2 := by
    calc
      _ = ∑ i ∈ s,
          (N ^ 2 * (u i) ^ 2 - (2 * N * S) * u i + S ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        rfl
  rw [hexp] at hnonneg
  change S ^ 2 ≤ N * Q
  by_contra! h
  have hp := mul_pos hN (sub_pos.mpr h)
  nlinarith only [hnonneg, hp]

private lemma cross_norm_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
      cross_sq_mono (norm_nonneg _) (norm_sum_le _ _)
    _ ≤ _ := cross_real_sum_sq s fun i => ‖f i‖

private lemma cross_norm_add_sq (u w : ℂ) :
    ‖u + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := cross_sq_mono (norm_nonneg (u + w)) (norm_add_le u w)
  nlinarith [sq_nonneg (‖u‖ - ‖w‖)]

private lemma cross_telescope (β : ℕ → ℂ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (β (i + 1) - β i)) = β m - β 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- A path with a phase `π` at the step `k`, and Cauchy-Schwarz for the other steps. -/
private lemma cross_sequence (β : ℕ → ℂ) (π : ℂ) (hπ : ‖π‖ ≤ 1)
    (k m : ℕ) (hk : k < m) :
    ‖β m - π * β 0‖ ^ 2 ≤
      2 * ‖β (k + 1) - π * β k‖ ^ 2 +
      2 * (m : ℝ) * ∑ i ∈ Finset.range m,
        (if i = k then 0 else ‖β (i + 1) - β i‖ ^ 2) := by
  classical
  let γ : ℕ → ℂ := fun i => if i ≤ k then π * β i else β i
  let d : ℕ → ℂ := fun i => γ (i + 1) - γ i
  let f : ℕ → ℂ := fun i => if i = k then 0 else d i
  have hm : ¬m ≤ k := by omega
  have hsplit :
      (∑ i ∈ Finset.range m, d i) =
        d k + ∑ i ∈ Finset.range m, f i := by
    calc
      _ = ∑ i ∈ Finset.range m,
          ((if i = k then d k else 0) + f i) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hik : i = k
        · subst i
          simp [f]
        · simp [f, hik]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [Finset.mem_range, hk]
  have htel :
      β m - π * β 0 = d k + ∑ i ∈ Finset.range m, f i := by
    calc
      _ = γ m - γ 0 := by simp [γ, hm]
      _ = ∑ i ∈ Finset.range m, d i := (cross_telescope γ m).symm
      _ = _ := hsplit
  have hdk : d k = β (k + 1) - π * β k := by
    simp [d, γ]
  have hnorm :
      (∑ i ∈ Finset.range m, ‖f i‖ ^ 2) ≤
        ∑ i ∈ Finset.range m,
          (if i = k then 0 else ‖β (i + 1) - β i‖ ^ 2) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hik : i = k
    · simp [f, hik]
    · simp only [f, ite_eq_right hik]
      by_cases hik' : i < k
      · have hil : i ≤ k := by omega
        have his : i + 1 ≤ k := by omega
        have hd : d i = π * (β (i + 1) - β i) := by
          simp only [d, γ, ite_eq_left his, ite_eq_left hil]
          ring
        rw [hd, norm_mul]
        apply cross_sq_mono
        · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
        · simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hπ (norm_nonneg (β (i + 1) - β i))
      · have hil : ¬i ≤ k := by omega
        have his : ¬i + 1 ≤ k := by omega
        simp only [d, γ, ite_eq_right his, ite_eq_right hil]
        exact le_rfl
  have hsum := cross_norm_sum_sq (Finset.range m) f
  simp only [Finset.card_range] at hsum
  have hmul := mul_le_mul_of_nonneg_left hnorm
    (show 0 ≤ (m : ℝ) by positivity)
  have hadd := cross_norm_add_sq
    (β (k + 1) - π * β k) (∑ i ∈ Finset.range m, f i)
  rw [htel, hdk]
  nlinarith only [hadd, hsum, hmul]

private lemma cross_phase_norm (χ χ' : Fin 2 → ℂ) :
    ‖wallPhase χ χ'‖ ≤ 1 := by
  by_cases h : ip χ χ' = 0
  · simp [wallPhase, h]
  · have hn : ‖ip χ χ'‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp [wallPhase, h, hn]

private lemma cross_sh_zero {L : ℕ} [NeZero L] (a : Fin 2) (z : T2 L) :
    sh a 0 z = z := by
  simp [sh]

private lemma cross_sh_succ {L : ℕ} [NeZero L] (a : Fin 2) (i : ℕ) (z : T2 L) :
    sh a (i + 1) z = sh a i z + ee a := by
  ext j
  by_cases hj : j = a
  · subst j
    simp [sh, add_assoc]
  · simp [sh, hj]

open Classical in
/-- The change of the amplitude along a line for one label. With the flipped site `s'` the label is `ω'`. -/
theorem cross_path {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω' : T2 L → Label (T2 L)) (a : Fin 2) (z : T2 L) (k m : ℕ) (hk : k < m) (I I' : T2 L) (hI : I ≠ I')
    (h1 : ∀ i ≤ k, cellIdx l v (sh a i z) = I) (h2 : ∀ i, k < i → i ≤ m → cellIdx l v (sh a i z) = I')
    (hf : ∀ i ≤ m, ¬Flipped l v ω' (sh a i z)) :
    ‖amplAt l v Y g ω' (sh a m z) - wallPhase (dirVec (ω' I).1) (dirVec (ω' I').1) * amplAt l v Y g ω' z‖ ^ 2 ≤
      2 * ‖amplAt l v Y g ω' (sh a k z + ee a) - bondPhase l v ω' a (sh a k z) * amplAt l v Y g ω' (sh a k z)‖ ^ 2 +
      2 * (m : ℝ) * ∑ i ∈ Finset.range m, (if freeBond l v ω' a (sh a i z) then
        ‖amplAt l v Y g ω' (sh a i z + ee a) - amplAt l v Y g ω' (sh a i z)‖ ^ 2 else 0) := by
  let β : ℕ → ℂ := fun i => amplAt l v Y g ω' (sh a i z)
  let π : ℂ := wallPhase (dirVec (ω' I).1) (dirVec (ω' I').1)
  have hπ : ‖π‖ ≤ 1 :=
    cross_phase_norm (dirVec (ω' I).1) (dirVec (ω' I').1)
  have hfree :
      ∀ i, i < m → i ≠ k → freeBond l v ω' a (sh a i z) := by
    intro i him hik
    have hc :
        cellIdx l v (sh a i z) = cellIdx l v (sh a i z + ee a) := by
      rw [← cross_sh_succ a i z]
      by_cases hi : i < k
      · rw [h1 i (by omega), h1 (i + 1) (by omega)]
      · rw [h2 i (by omega) (by omega), h2 (i + 1) (by omega) (by omega)]
    refine ⟨hc, hf i (by omega), ?_⟩
    have hn := hf (i + 1) (by omega)
    rw [cross_sh_succ] at hn
    simpa only [Flipped, ← hc] using hn
  have hwall : bondPhase l v ω' a (sh a k z) = π := by
    have hc0 := h1 k (le_refl k)
    have hc1 : cellIdx l v (sh a k z + ee a) = I' := by
      rw [← cross_sh_succ a k z]
      exact h2 (k + 1) (by omega) (by omega)
    dsimp only [π]
    simp only [bondPhase, hc0, hc1, ite_eq_right hI]
  have hsum :
      (∑ i ∈ Finset.range m,
        (if i = k then 0 else ‖β (i + 1) - β i‖ ^ 2)) ≤
      ∑ i ∈ Finset.range m, (if freeBond l v ω' a (sh a i z) then
        ‖amplAt l v Y g ω' (sh a i z + ee a) -
          amplAt l v Y g ω' (sh a i z)‖ ^ 2 else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hik : i = k
    · simp only [ite_eq_left hik]
      split_ifs <;> positivity
    · have hfi := hfree i (Finset.mem_range.mp hi) hik
      simp only [ite_eq_right hik, ite_eq_left hfi, β, cross_sh_succ]
      exact le_rfl
  have hseq := cross_sequence β π hπ k m hk
  have hmul := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 2 * (m : ℝ) by positivity)
  have hh := hseq.trans (add_le_add le_rfl hmul)
  simpa only [β, cross_sh_zero, cross_sh_succ, hwall] using hh

private lemma cross_norm_sub_mul_sq (u p w : ℂ) (hp : ‖p‖ ≤ 1) :
    ‖u - p * w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have hm : ‖p * w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    apply cross_sq_mono (norm_nonneg _)
    rw [norm_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hp (norm_nonneg w)
  have hh :
      ‖u - p * w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖p * w‖ ^ 2 := by
    simpa only [sub_eq_add_neg, norm_neg] using
      cross_norm_add_sq u (-(p * w))
  linarith

private lemma cross_measurable_const {Ω : Type*} [MeasurableSpace Ω] (P : Prop) :
    MeasurableSet {_ω : Ω | P} := by
  classical
  by_cases h : P <;> simp [h]

private lemma cross_measurable_ip {Ω : Type*} [MeasurableSpace Ω]
    (f g : Ω → Fin 2 → ℂ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => ip (f ω) (g ω)) := by
  change Measurable (fun ω => ∑ j : Fin 2, star (f ω j) * g ω j)
  exact Finset.measurable_sum _ fun j _ =>
    (Complex.continuous_conj.measurable.comp ((measurable_pi_apply j).comp hf)).mul
      ((measurable_pi_apply j).comp hg)

private lemma cross_measurable_inner {L : ℕ} [NeZero L] (I I' : T2 L) :
    Measurable (fun ω : T2 L → Label (T2 L) =>
      ip (dirVec (ω I).1) (dirVec (ω I').1)) := by
  apply cross_measurable_ip
  · exact measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply I))
  · exact measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply I'))

open Classical in
private lemma cross_measurable_phase {L : ℕ} [NeZero L] (I I' : T2 L) :
    Measurable (fun ω : T2 L → Label (T2 L) =>
      wallPhase (dirVec (ω I).1) (dirVec (ω I').1)) := by
  let u : (T2 L → Label (T2 L)) → ℂ :=
    fun ω => ip (dirVec (ω I).1) (dirVec (ω I').1)
  have hu : Measurable u := cross_measurable_inner I I'
  have he : MeasurableSet {ω | u ω = 0} :=
    hu (measurableSet_singleton 0)
  have hd : Measurable (fun ω => u ω / (‖u ω‖ : ℂ)) :=
    hu.div (Complex.continuous_ofReal.measurable.comp hu.norm)
  change Measurable (fun ω => if u ω = 0 then (1 : ℂ) else u ω / (‖u ω‖ : ℂ))
  exact Measurable.ite he measurable_const hd

private lemma cross_measurable_weakWall {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (I I' : T2 L) :
    MeasurableSet {ω : T2 L → Label (T2 L) | WeakWall κ l v Y ω I I'} := by
  have hcard (J : T2 L) :
      MeasurableSet {ω : T2 L → Label (T2 L) |
        ((ω J).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ)} :=
    measurable_flips (fun B => ((B J).card : ℝ) ≤ κ ^ 2 * (l : ℝ))
  have ha : Measurable (fun ω : T2 L → Label (T2 L) => cellAngle ω I I') := by
    change Measurable (fun ω : T2 L → Label (T2 L) =>
      (1 : ℝ) - ‖ip (dirVec (ω I).1) (dirVec (ω I').1)‖ ^ 2)
    exact measurable_const.sub ((cross_measurable_inner I I').norm.pow_const 2)
  exact (cross_measurable_const
    (∀ z ∈ Y, cellIdx l v z ≠ I ∧ cellIdx l v z ≠ I')).inter
      ((hcard I).inter ((hcard I').inter (measurableSet_le ha measurable_const)))

private lemma cross_measurable_lineOK {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (a : Fin 2) (M : ℕ) (s : T2 L) :
    MeasurableSet {ω : T2 L → Label (T2 L) | LineOK κ l v Y ω a M s} := by
  unfold LineOK
  refine (cross_measurable_weakWall κ l v Y
    (cellIdx l v s) (cellIdx l v (sh a M s))).inter ?_
  refine (cross_measurable_const _).inter ?_
  refine (measurable_flips (fun B => ∀ i ≤ M + 2,
    sh a i (s - ee a) ∉ B (cellIdx l v (sh a i (s - ee a))))).inter ?_
  exact cross_measurable_const _

open Classical in
private lemma cross_integrable_sq_ite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Ω → Prop) (u p w : Ω → ℂ)
    (hP : MeasurableSet {ω | P ω})
    (hu : Measurable u) (hp : Measurable p) (hw : Measurable w)
    (hiu : Integrable (fun ω => ‖u ω‖ ^ 2) μ)
    (hiw : Integrable (fun ω => ‖w ω‖ ^ 2) μ)
    (hbound : ∀ ω, ‖p ω‖ ≤ 1) :
    Integrable (fun ω => if P ω then ‖u ω - p ω * w ω‖ ^ 2 else 0) μ := by
  have hm :
      Measurable (fun ω => if P ω then ‖u ω - p ω * w ω‖ ^ 2 else 0) := by
    exact Measurable.ite hP ((hu.sub (hp.mul hw)).norm.pow_const 2) measurable_const
  refine ((hiu.const_mul 2).add (hiw.const_mul 2)).mono'
    hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ω => by
    change ‖if P ω then ‖u ω - p ω * w ω‖ ^ 2 else (0 : ℝ)‖ ≤
      2 * ‖u ω‖ ^ 2 + 2 * ‖w ω‖ ^ 2
    by_cases h : P ω
    · rw [ite_eq_left h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact cross_norm_sub_mul_sq (u ω) (p ω) (w ω) (hbound ω)
    · simp only [ite_eq_right h, norm_zero]
      positivity

open Classical in
/-- `errCross` is integrable: it is dominated by squares of amplitudes. -/
private lemma cross_integrable_errCross {L : ℕ} [NeZero L]
    (κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) :
    Integrable (fun ω => errCross κ l v Y g a M ω) (allMeasure _ _) := by
  unfold errCross
  apply integrable_finsetSum
  intro s hs
  have hphase :
      Measurable (fun ω : T2 L → Label (T2 L) =>
        cellPhase l v ω s (sh a M s)) :=
    cross_measurable_phase (cellIdx l v s) (cellIdx l v (sh a M s))
  have hfirst :
      Integrable (fun ω => if LineOK κ l v Y ω a M s then
        ‖amplAt l v Y g (addFlip l v ω (sh a M s)) (sh a M s - ee a) -
          cellPhase l v ω s (sh a M s) *
            amplAt l v Y g (addFlip l v ω (sh a M s)) (s - ee a)‖ ^ 2
        else 0) (allMeasure _ _) := by
    apply cross_integrable_sq_ite
    · exact cross_measurable_lineOK κ l v Y a M s
    · exact (measurable_amplAt l v Y g (sh a M s - ee a)).comp
        (measurable_addFlip l v (sh a M s))
    · exact hphase
    · exact (measurable_amplAt l v Y g (s - ee a)).comp
        (measurable_addFlip l v (sh a M s))
    · exact (integrable_amplAt l v Y g hg (sh a M s - ee a)).2.2 (sh a M s)
    · exact (integrable_amplAt l v Y g hg (s - ee a)).2.2 (sh a M s)
    · intro ω
      exact cross_phase_norm _ _
  have hsecond :
      Integrable (fun ω => if LineOK κ l v Y ω a M s then
        ‖amplAt l v Y g (addFlip l v ω s) (sh a M s + ee a) -
          cellPhase l v ω s (sh a M s) *
            amplAt l v Y g (addFlip l v ω s) (s + ee a)‖ ^ 2
        else 0) (allMeasure _ _) := by
    apply cross_integrable_sq_ite
    · exact cross_measurable_lineOK κ l v Y a M s
    · exact (measurable_amplAt l v Y g (sh a M s + ee a)).comp
        (measurable_addFlip l v s)
    · exact hphase
    · exact (measurable_amplAt l v Y g (s + ee a)).comp
        (measurable_addFlip l v s)
    · exact (integrable_amplAt l v Y g hg (sh a M s + ee a)).2.2 s
    · exact (integrable_amplAt l v Y g hg (s + ee a)).2.2 s
    · intro ω
      exact cross_phase_norm _ _
  exact (hfirst.add hsecond).congr (Filter.Eventually.of_forall fun ω => by
    by_cases h : LineOK κ l v Y ω a M s <;> simp [h])

/-! ### Lines of sites -/

private lemma cross_sh_add {L : ℕ} [NeZero L] (a : Fin 2) (i j : ℕ) (z : T2 L) :
    sh a i (sh a j z) = sh a (i + j) z := by
  unfold sh
  rw [add_assoc, ← Pi.single_add, Nat.cast_add, add_comm (i : ZMod L)]

private lemma cross_sh_one {L : ℕ} [NeZero L] (a : Fin 2) (s : T2 L) : sh a 1 (s - ee a) = s := by
  simp [sh]

/-- Different sites of a line that is shorter than the torus. -/
private lemma cross_sh_ne {L : ℕ} [NeZero L] (a : Fin 2) (z : T2 L) {i j : ℕ} (hi : i < L) (hj : j < L) (hij : i ≠ j) :
    sh a i z ≠ sh a j z := by
  intro h
  have h1 : (i : ZMod L) = (j : ZMod L) := by
    have := congrFun h a
    simpa [sh] using this
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact hij h2

/-! ### The energies of the bonds -/

open Classical in
/-- The energy of a weak bond. -/
private def crossW {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (x : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  if WeakB (2 * κ) l v Y ω a x then
    ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0

open Classical in
/-- The energy of a free bond. -/
private def crossF {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (x : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  if freeBond l v ω a x then ‖amplAt l v Y g ω (x + ee a) - amplAt l v Y g ω x‖ ^ 2 else 0

private lemma crossW_nonneg {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (x : T2 L) (ω : T2 L → Label (T2 L)) : 0 ≤ crossW κ l v Y g a x ω := by
  unfold crossW
  split_ifs <;> positivity

private lemma crossF_nonneg {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (x : T2 L) (ω : T2 L → Label (T2 L)) : 0 ≤ crossF l v Y g a x ω := by
  unfold crossF
  split_ifs <;> positivity

private lemma cross_measurable_bondPhase {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) :
    Measurable fun ω : T2 L → Label (T2 L) => bondPhase l v ω a x := by
  by_cases h : cellIdx l v x = cellIdx l v (x + ee a)
  · simp only [bondPhase, ite_eq_left h]
    exact measurable_const
  · simp only [bondPhase, ite_eq_right h]
    exact cross_measurable_phase _ _

private lemma cross_bondPhase_norm {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (x : T2 L) : ‖bondPhase l v ω a x‖ ≤ 1 := by
  unfold bondPhase
  split_ifs
  · simp
  · exact cross_phase_norm _ _

private lemma cross_measurable_weakB {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (a : Fin 2)
    (x : T2 L) : MeasurableSet {ω : T2 L → Label (T2 L) | WeakB κ l v Y ω a x} := by
  unfold WeakB
  refine (cross_measurable_const _).inter ?_
  refine (measurable_flips fun B => x ∉ B (cellIdx l v x)).inter ?_
  refine (measurable_flips fun B => x + ee a ∉ B (cellIdx l v (x + ee a))).inter ?_
  exact cross_measurable_weakWall _ _ _ _ _ _

private lemma crossW_integrable {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) (x : T2 L) :
    Integrable (crossW κ l v Y g a x) (allMeasure _ _) := by
  unfold crossW
  exact cross_integrable_sq_ite _ _ _ _ _ (cross_measurable_weakB _ l v Y a x) (measurable_amplAt l v Y g _)
    (cross_measurable_bondPhase l v a x) (measurable_amplAt l v Y g _) (integrable_amplAt l v Y g hg _).1
    (integrable_amplAt l v Y g hg _).1 fun ω => cross_bondPhase_norm l v ω a x

/-- The energy of the free bonds is at most the kinetic energy. -/
private lemma crossF_integrable {L : ℕ} [NeZero L] (l : ℕ) (hl : 1 ≤ l) (hL : 4 ≤ L) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) (x : T2 L) :
    Integrable (crossF l v Y g a x) (allMeasure _ _) ∧
      ∫ ω, crossF l v Y g a x ω ∂allMeasure _ _ ≤ sqn (hopVec g a x) := by
  classical
  obtain ⟨h1, h2⟩ := free_bond l hl hL v Y g hg a x
  have e : (fun ω => if freeBond l v ω a x then
      ‖amplAt l v Y g ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) =
      crossF l v Y g a x := by
    funext ω
    unfold crossF
    by_cases h : freeBond l v ω a x
    · have hp : bondPhase l v ω a x = 1 := by
        unfold bondPhase
        exact ite_eq_left h.1
      rw [ite_eq_left h, ite_eq_left h, hp, one_mul]
    · rw [ite_eq_right h, ite_eq_right h]
  have h0 : 0 ≤ sqn (hopVec g a x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← e]
  refine ⟨h1, h2.trans ?_⟩
  split_ifs
  · exact le_rfl
  · exact h0

/-! ### The estimate for one label -/

private lemma cross_addFlip_dir {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (y J : T2 L) :
    (addFlip l v ω y J).1 = (ω J).1 := by
  unfold addFlip
  by_cases h : J = cellIdx l v y
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne h]

private lemma cross_addFlip_card {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (y J : T2 L) :
    ((addFlip l v ω y J).2.card : ℝ) ≤ (ω J).2.card + 1 := by
  unfold addFlip
  by_cases h : J = cellIdx l v y
  · subst h; rw [Function.update_self]
    exact_mod_cast Finset.card_insert_le _ _
  · rw [Function.update_of_ne h]; linarith

/-- One more flipped site: the wall is still of weak type, with `2κ` instead of `κ`. -/
private lemma cross_weakWall_addFlip {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (y I I' : T2 L) (hκl : 1 ≤ κ ^ 2 * l) (hW : WeakWall κ l v Y ω I I') :
    WeakWall (2 * κ) l v Y (addFlip l v ω y) I I' := by
  obtain ⟨h1, h2, h3, h4⟩ := hW
  have hκ2 : 1 ≤ κ ^ 2 * (l : ℝ) := hκl
  refine ⟨h1, ?_, ?_, ?_⟩
  · have := cross_addFlip_card l v ω y I
    nlinarith
  · have := cross_addFlip_card l v ω y I'
    nlinarith
  · unfold cellAngle at h4 ⊢
    rw [cross_addFlip_dir, cross_addFlip_dir]
    nlinarith [sq_nonneg κ]

/-- The path of the hole, with one more flipped site `y` that does not lie on the path. -/
private lemma cross_line {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (y z : T2 L) (k m : ℕ) (hk : k < m) (I I' : T2 L) (hI : I ≠ I')
    (h1 : ∀ i ≤ k, cellIdx l v (sh a i z) = I) (h2 : ∀ i, k < i → i ≤ m → cellIdx l v (sh a i z) = I')
    (hf : ∀ i ≤ m, ¬Flipped l v ω (sh a i z)) (hy : ∀ i ≤ m, sh a i z ≠ y) (hκl : 1 ≤ κ ^ 2 * l)
    (hW : WeakWall κ l v Y ω I I') :
    ‖amplAt l v Y g (addFlip l v ω y) (sh a m z) -
        wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * amplAt l v Y g (addFlip l v ω y) z‖ ^ 2 ≤
      2 * crossW κ l v Y g a (sh a k z) (addFlip l v ω y) +
        2 * (m : ℝ) * ∑ i ∈ Finset.range m, crossF l v Y g a (sh a i z) (addFlip l v ω y) := by
  have hf' : ∀ i ≤ m, ¬Flipped l v (addFlip l v ω y) (sh a i z) := fun i hi => by
    rw [flipped_addFlip_of_ne l v ω (hy i hi)]
    exact hf i hi
  have h := cross_path l v Y g (addFlip l v ω y) a z k m hk I I' hI h1 h2 hf'
  rw [cross_addFlip_dir, cross_addFlip_dir] at h
  have hc : cellIdx l v (sh a k z + ee a) = I' := by
    rw [← cross_sh_succ]
    exact h2 (k + 1) (by omega) (by omega)
  have hb : WeakB (2 * κ) l v Y (addFlip l v ω y) a (sh a k z) := by
    refine ⟨?_, hf' k (by omega), ?_, ?_⟩
    · rw [h1 k le_rfl, hc]
      exact hI
    · rw [← cross_sh_succ]
      exact hf' (k + 1) (by omega)
    · rw [h1 k le_rfl, hc]
      exact cross_weakWall_addFlip κ l v Y ω y I I' hκl hW
  have e : crossW κ l v Y g a (sh a k z) (addFlip l v ω y) =
      ‖amplAt l v Y g (addFlip l v ω y) (sh a k z + ee a) -
        bondPhase l v (addFlip l v ω y) a (sh a k z) * amplAt l v Y g (addFlip l v ω y) (sh a k z)‖ ^ 2 := by
    unfold crossW
    exact ite_eq_left hb
  rw [e]
  exact h

/-- The energies of the bonds of the line from `s - e_a` to `s' + 2 e_a`. -/
private def crossPhi {L : ℕ} [NeZero L] (κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (s : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ i ∈ Finset.range (M + 3), (2 * crossW κ l v Y g a (sh a i (s - ee a)) ω +
    2 * (M : ℝ) * crossF l v Y g a (sh a i (s - ee a)) ω)

private lemma crossPhi_nonneg {L : ℕ} [NeZero L] (κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (s : T2 L) (ω : T2 L → Label (T2 L)) : 0 ≤ crossPhi κ l M v Y g a s ω := by
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 := crossW_nonneg κ l v Y g a (sh a i (s - ee a)) ω
  have h2 := crossF_nonneg l v Y g a (sh a i (s - ee a)) ω
  positivity

open Classical in
/-- The two terms for one site `s` and one label. -/
private lemma cross_one_site {L : ℕ} [NeZero L] (κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (hML : M + 2 < L) (hκl : 1 ≤ κ ^ 2 * l) (s : T2 L)
    (ω : T2 L → Label (T2 L)) :
    (if LineOK κ l v Y ω a M s then
      ‖amplAt l v Y g (addFlip l v ω (sh a M s)) (sh a M s - ee a) -
        cellPhase l v ω s (sh a M s) * amplAt l v Y g (addFlip l v ω (sh a M s)) (s - ee a)‖ ^ 2 +
      ‖amplAt l v Y g (addFlip l v ω s) (sh a M s + ee a) -
        cellPhase l v ω s (sh a M s) * amplAt l v Y g (addFlip l v ω s) (s + ee a)‖ ^ 2 else 0) ≤
      (if ¬Flipped l v ω (sh a M s) then crossPhi κ l M v Y g a s (addFlip l v ω (sh a M s)) else 0) +
        (if ¬Flipped l v ω s then crossPhi κ l M v Y g a s (addFlip l v ω s) else 0) := by
  have p1 := crossPhi_nonneg κ l M v Y g a s (addFlip l v ω (sh a M s))
  have p2 := crossPhi_nonneg κ l M v Y g a s (addFlip l v ω s)
  by_cases hline : LineOK κ l v Y ω a M s
  swap
  · rw [ite_eq_right hline]
    split_ifs <;> positivity
  rw [ite_eq_left hline]
  obtain ⟨hW, hI, hf, k, hk2, hkM, h1, h2⟩ := hline
  obtain ⟨z, hz⟩ : ∃ z, z = s - ee a := ⟨_, rfl⟩
  have es : s = sh a 1 z := by rw [hz, cross_sh_one]
  have es' : sh a M s = sh a (M + 1) z := by rw [es, cross_sh_add]
  have e1 : sh a M s - ee a = sh a M z := by rw [es', cross_sh_succ, add_sub_cancel_right]
  have e2 : sh a M s + ee a = sh a M (sh a 2 z) := by rw [es', ← cross_sh_succ, cross_sh_add]
  have e3 : s + ee a = sh a 2 z := by rw [show s + ee a = sh a 1 z + ee a by rw [← es], ← cross_sh_succ]
  rw [← hz] at hf h1 h2
  have hs : ¬Flipped l v ω s := by rw [es]; exact hf 1 (by omega)
  have hs' : ¬Flipped l v ω (sh a M s) := by rw [es']; exact hf (M + 1) (by omega)
  rw [ite_eq_left hs, ite_eq_left hs']
  have q1 := cross_line κ l v Y g ω a (sh a M s) z k M hkM _ _ hI h1 (fun i hi hi' => h2 i hi (by omega))
    (fun i hi => hf i (by omega)) (fun i hi => by rw [es']; exact cross_sh_ne a z (by omega) (by omega) (by omega))
    hκl hW
  have q2 := cross_line κ l v Y g ω a s (sh a 2 z) (k - 2) M (by omega) _ _ hI
    (fun i hi => by rw [cross_sh_add]; exact h1 _ (by omega))
    (fun i hi hi' => by rw [cross_sh_add]; exact h2 _ (by omega) (by omega))
    (fun i hi => by rw [cross_sh_add]; exact hf _ (by omega))
    (fun i hi => by rw [cross_sh_add, es]; exact cross_sh_ne a z (by omega) (by omega) (by omega)) hκl hW
  have m0 : (0 : ℝ) ≤ 2 * (M : ℝ) := by positivity
  have hPhi : ∀ ω' : T2 L → Label (T2 L), crossPhi κ l M v Y g a s ω' =
      2 * ∑ i ∈ Finset.range (M + 3), crossW κ l v Y g a (sh a i z) ω' +
      2 * (M : ℝ) * ∑ i ∈ Finset.range (M + 3), crossF l v Y g a (sh a i z) ω' := fun ω' => by
    unfold crossPhi
    rw [← hz, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hw : ∀ (ω' : T2 L → Label (T2 L)) (j : ℕ), j < M + 3 → crossW κ l v Y g a (sh a j z) ω' ≤
      ∑ i ∈ Finset.range (M + 3), crossW κ l v Y g a (sh a i z) ω' := fun ω' j hj =>
    Finset.single_le_sum (f := fun i => crossW κ l v Y g a (sh a i z) ω') (fun i _ => crossW_nonneg κ l v Y g a _ ω')
      (Finset.mem_range.mpr hj)
  have f1 : ∀ ω' : T2 L → Label (T2 L), ∑ i ∈ Finset.range M, crossF l v Y g a (sh a i z) ω' ≤
      ∑ i ∈ Finset.range (M + 3), crossF l v Y g a (sh a i z) ω' := fun ω' =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => crossF_nonneg l v Y g a _ ω'
  have f2 : ∀ ω' : T2 L → Label (T2 L), ∑ i ∈ Finset.range M, crossF l v Y g a (sh a i (sh a 2 z)) ω' ≤
      ∑ i ∈ Finset.range (M + 3), crossF l v Y g a (sh a i z) ω' := fun ω' => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
    have n1 := crossF_nonneg l v Y g a (sh a (M + 2) z) ω'
    have n2 := crossF_nonneg l v Y g a (sh a 0 z) ω'
    have n3 := crossF_nonneg l v Y g a (sh a (0 + 1) z) ω'
    simp only [cross_sh_add]
    linarith
  rw [hPhi, hPhi]
  refine add_le_add ?_ ?_
  · rw [e1, ← hz]
    refine (show _ ≤ _ from q1).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (f1 _) m0))
    linarith [hw (addFlip l v ω (sh a M s)) k (by omega)]
  · rw [e2, e3]
    refine (show _ ≤ _ from q2).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (f2 _) m0))
    rw [cross_sh_add]
    linarith [hw (addFlip l v ω s) (k - 2 + 2) (by omega)]

/-- The sum over the sites `s`: every bond is used for `M + 3` sites, and the added flipped site is a shift of the labels. -/
private lemma cross_sum_bound {L : ℕ} [NeZero L] (l M : ℕ) (v : T2 L) (κ : ℝ) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (hκl : 1 ≤ κ ^ 2 * l) (hM : 1 ≤ M) (hMl : M ≤ l)
    (hg : IsHoleFamily Y g) :
    ∫ ω, errCross κ l v Y g a M ω ∂allMeasure _ _ ≤
      16 * (M : ℝ) ^ 2 * ∑ x, sqn (hopVec g a x) + 16 * M * ∑ x, ∫ ω, crossW κ l v Y g a x ω ∂allMeasure _ _ := by
  classical
  have hW := fun x : T2 L => crossW_integrable κ l v Y g hg a x
  have hF := fun x : T2 L => crossF_integrable l (by omega) (by omega) v Y g hg a x
  have hPi : ∀ s : T2 L, Integrable (crossPhi κ l M v Y g a s) (allMeasure _ _) := fun s =>
    integrable_finsetSum _ fun i _ => ((hW _).const_mul 2).add ((hF _).1.const_mul _)
  have hPe : ∀ s : T2 L, ∫ ω, crossPhi κ l M v Y g a s ω ∂allMeasure _ _ =
      ∑ i ∈ Finset.range (M + 3), (2 * ∫ ω, crossW κ l v Y g a (sh a i (s - ee a)) ω ∂allMeasure _ _ +
        2 * (M : ℝ) * ∫ ω, crossF l v Y g a (sh a i (s - ee a)) ω ∂allMeasure _ _) := fun s => by
    unfold crossPhi
    refine (integral_finsetSum _ fun i _ => ((hW _).const_mul 2).add ((hF _).1.const_mul _)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (integral_add ((hW _).const_mul 2) ((hF _).1.const_mul _)).trans ?_
    rw [integral_const_mul, integral_const_mul]
  have s1 := fun s : T2 L => shift_le l v (sh a M s) (crossPhi κ l M v Y g a s) (crossPhi_nonneg κ l M v Y g a s) (hPi s)
  have s2 := fun s : T2 L => shift_le l v s (crossPhi κ l M v Y g a s) (crossPhi_nonneg κ l M v Y g a s) (hPi s)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hSW : 0 ≤ ∑ x, ∫ ω, crossW κ l v Y g a x ω ∂allMeasure _ _ :=
    Finset.sum_nonneg fun x _ => integral_nonneg fun ω => crossW_nonneg κ l v Y g a x ω
  have hSK : 0 ≤ ∑ x, sqn (hopVec g a x) := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSF : ∑ x, ∫ ω, crossF l v Y g a x ω ∂allMeasure _ _ ≤ ∑ x, sqn (hopVec g a x) :=
    Finset.sum_le_sum fun x _ => (hF x).2
  calc ∫ ω, errCross κ l v Y g a M ω ∂allMeasure _ _
      ≤ ∫ ω, ∑ s, ((if ¬Flipped l v ω (sh a M s) then crossPhi κ l M v Y g a s (addFlip l v ω (sh a M s)) else 0) +
        (if ¬Flipped l v ω s then crossPhi κ l M v Y g a s (addFlip l v ω s) else 0)) ∂allMeasure _ _ := by
        refine integral_mono (cross_integrable_errCross κ l M v Y g hg a)
          (integrable_finsetSum _ fun s _ => (s1 s).1.add (s2 s).1) fun ω => ?_
        exact Finset.sum_le_sum fun s _ => cross_one_site κ l M v Y g a (by omega) hκl s ω
    _ = ∑ s, (∫ ω, (if ¬Flipped l v ω (sh a M s) then crossPhi κ l M v Y g a s (addFlip l v ω (sh a M s)) else 0)
          ∂allMeasure _ _ +
        ∫ ω, (if ¬Flipped l v ω s then crossPhi κ l M v Y g a s (addFlip l v ω s) else 0) ∂allMeasure _ _) := by
        refine (integral_finsetSum _ fun s _ => (s1 s).1.add (s2 s).1).trans ?_
        exact Finset.sum_congr rfl fun s _ => integral_add (s1 s).1 (s2 s).1
    _ ≤ ∑ s, 2 * ∫ ω, crossPhi κ l M v Y g a s ω ∂allMeasure _ _ :=
        Finset.sum_le_sum fun s _ => by linarith [(s1 s).2, (s2 s).2]
    _ = ∑ i ∈ Finset.range (M + 3), ∑ s : T2 L, 2 * (2 * ∫ ω, crossW κ l v Y g a (sh a i (s - ee a)) ω ∂allMeasure _ _ +
        2 * (M : ℝ) * ∫ ω, crossF l v Y g a (sh a i (s - ee a)) ω ∂allMeasure _ _) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hPe s, Finset.mul_sum]
    _ = ∑ _i ∈ Finset.range (M + 3), ∑ x : T2 L, 2 * (2 * ∫ ω, crossW κ l v Y g a x ω ∂allMeasure _ _ +
        2 * (M : ℝ) * ∫ ω, crossF l v Y g a x ω ∂allMeasure _ _) :=
        Finset.sum_congr rfl fun i _ =>
          Equiv.sum_comp ((Equiv.subRight (ee a : T2 L)).trans (Equiv.addRight (Pi.single a (i : ZMod L)))) fun x =>
            2 * (2 * ∫ ω, crossW κ l v Y g a x ω ∂allMeasure _ _ +
              2 * (M : ℝ) * ∫ ω, crossF l v Y g a x ω ∂allMeasure _ _)
    _ = ((M : ℝ) + 3) * (4 * ∑ x, ∫ ω, crossW κ l v Y g a x ω ∂allMeasure _ _ +
        4 * (M : ℝ) * ∑ x, ∫ ω, crossF l v Y g a x ω ∂allMeasure _ _) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
        push_cast
        ring
    _ ≤ (4 * (M : ℝ)) * (4 * ∑ x, ∫ ω, crossW κ l v Y g a x ω ∂allMeasure _ _ +
        4 * (M : ℝ) * ∑ x, sqn (hopVec g a x)) := by
        have hSF0 : 0 ≤ ∑ x, ∫ ω, crossF l v Y g a x ω ∂allMeasure _ _ :=
          Finset.sum_nonneg fun x _ => integral_nonneg fun ω => crossF_nonneg l v Y g a x ω
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        gcongr
    _ = _ := by ring

open Classical in
/-- The hole crosses the wall. A bond is used for at most `M + 1` sites `s`. -/
theorem cross_sum : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l M : ℕ) (v : T2 L) (κ : ℝ) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2), 5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 / 4 → 1 ≤ κ ^ 2 * l → 1 ≤ M → M ≤ l →
    IsHoleFamily Y g →
    Integrable (fun ω => errCross κ l v Y g a M ω) (allMeasure _ _) ∧
    ∫ ω, errCross κ l v Y g a M ω ∂allMeasure _ _ ≤
      C * (M : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) +
      C * M * ∑ x, ∫ ω, (if WeakB (2 * κ) l v Y ω a x then
        ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ := by
  refine ⟨16, by norm_num, ?_⟩
  intro L _ l M v κ Y g a hl hL _ _ hκl hM hMl hg
  refine ⟨cross_integrable_errCross κ l M v Y g hg a, (cross_sum_bound l M v κ Y g a hl hL hκl hM hMl hg).trans ?_⟩
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  exact Finset.single_le_sum (f := fun b => ∑ x, sqn (hopVec g b x))
    (fun b _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)

end HubbardPlane
