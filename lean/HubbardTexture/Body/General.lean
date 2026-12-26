-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Body.Label
public import HubbardTexture.Body.Bracket
public import HubbardTexture.Body.Scales
public import HubbardTexture.Flip.Hops
public import HubbardTexture.Wall.Marks
public import HubbardTexture.Angle.Main

/-! # The general lower bound in terms of amplitudes (Theorem 2.1) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

private lemma sqn_nonneg_general {V : Type} [Fintype V] [DecidableEq V]
    (Ψ : Cfg V → ℂ) : 0 ≤ sqn Ψ := by
  classical
  unfold sqn
  positivity

private lemma kinSum_nonneg_general {L : ℕ} [NeZero L]
    (sg : T3 L → T3 L → ℝ)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ) :
    0 ≤ kinSum sg f := by
  classical
  unfold kinSum
  exact Finset.sum_nonneg fun Y _ =>
    Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun x _ => sqn_nonneg_general _

private lemma holeSum_nonneg_general {L : ℕ} [NeZero L]
    (sg : T3 L → T3 L → ℝ)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ) :
    0 ≤ holeSum sg f := by
  classical
  unfold holeSum
  exact Finset.sum_nonneg fun Y _ =>
    Finset.sum_nonneg fun x _ => sqn_nonneg_general _

private lemma amp_hole_family_general {L : ℕ} [NeZero L]
    (sg : T3 L → T3 L → ℝ)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) (Y : Finset (T3 L)) :
    IsHoleFamily Y (amp sg f Y) := by
  classical
  constructor
  · intro x hx
    simp [amp, hx]
  · intro x σ hσ
    by_cases hx : x ∈ Y
    · simp [amp, hx]
    · simp only [amp, if_neg hx, Pi.smul_apply,
        hf (insert x Y) σ hσ, smul_zero]

private lemma ampl_smul_general {V ι : Type}
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (ω : ι → Label V)
    (c : ℂ) (Ψ : Cfg V → ℂ) :
    ampl cell X ω (c • Ψ) = c * ampl cell X ω Ψ := by
  classical
  simp only [ampl, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

private lemma amplAt_eq_amp_general {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L) (sg : T3 L → T3 L → ℝ)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (x : T3 L) :
    amplAt l v Y (amp sg f Y) ω x =
      amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x := by
  classical
  unfold amplAt
  by_cases hx : x ∈ Y
  · simp [amp, hx, ampl]
  · simp only [amp, if_neg hx]
    simpa only [smul_eq_mul] using
      ampl_smul_general (cellIdx l v) (insert x Y) ω
        ((∏ z ∈ Y, sg z x : ℝ) : ℂ) (f (insert x Y))

private lemma ampl_zero_of_hole_flip_general {V ι : Type}
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (ω : ι → Label V)
    (Ψ : Cfg V → ℂ) (x : V) (hx : x ∈ X)
    (hflip : x ∈ (ω (cell x)).2) :
    ampl cell X ω Ψ = 0 := by
  classical
  have hbad : ¬(ω (cell x)).2 ⊆ cellSites cell X (cell x) := by
    intro hsub
    have hmem : x ∈ cellSites cell X (cell x) := hsub hflip
    have hxnot : x ∉ X := (Finset.mem_filter.mp hmem).2.2
    exact hxnot hx
  have hvec (σ : Cfg V) :
      cellVec (cellSites cell X (cell x)) (ω (cell x)) σ = 0 := by
    simp [cellVec, hbad]
  unfold ampl
  apply Finset.sum_eq_zero
  intro σ _
  have hz : (∏ i : ι, cellVec (cellSites cell X i) (ω i) σ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (cell x)) (hvec σ)
  simp [hz]

private lemma amplAt_zero_of_flipped_general {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ)
    (ω : T3 L → Label (T3 L)) (x : T3 L)
    (hx : Flipped l v ω x) :
    amplAt l v Y g ω x = 0 := by
  exact ampl_zero_of_hole_flip_general
    (cellIdx l v) (insert x Y) ω (g x) x
    (Finset.mem_insert_self x Y) hx

private lemma weakWall_double_general {L : ℕ} [NeZero L]
    {κ : ℝ} {l : ℕ} {v : T3 L} {Y : Finset (T3 L)}
    {ω : T3 L → Label (T3 L)} {I I' : T3 L}
    (h : WeakWall κ l v Y ω I I') :
    WeakWall (2 * κ) l v Y ω I I' := by
  rcases h with ⟨hY, hI, hI', hangle⟩
  have hsq : κ ^ 2 ≤ (2 * κ) ^ 2 := by
    nlinarith [sq_nonneg κ]
  have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (l : ℝ))
  exact ⟨hY, hI.trans hmul, hI'.trans hmul, hangle.trans hsq⟩

private lemma weakB_double_general {L : ℕ} [NeZero L]
    {κ : ℝ} {l : ℕ} {v : T3 L} {Y : Finset (T3 L)}
    {ω : T3 L → Label (T3 L)} {a : Fin 3} {x : T3 L}
    (h : WeakB κ l v Y ω a x) :
    WeakB (2 * κ) l v Y ω a x := by
  rcases h with ⟨hc, hx, hy, hw⟩
  exact ⟨hc, hx, hy, weakWall_double_general hw⟩

open Classical in
private lemma weakB_energy_double_general {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ)
    (a : Fin 3) (x : T3 L) :
    (if WeakB κ l v Y ω a x then
      ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) ≤
    (if WeakB (2 * κ) l v Y ω a x then
      ‖β (x + ee a) - bondPhase l v ω a x * β x‖ ^ 2 else 0) := by
  by_cases h : WeakB κ l v Y ω a x
  · simp only [if_pos h, if_pos (weakB_double_general h), le_refl]
  · simp only [if_neg h]
    split_ifs <;> positivity

private lemma kinSum_split_general {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L) (sg : T3 L → T3 L → ℝ)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ) :
    kinSum sg f =
      (∑ Y : Finset (T3 L), ∑ a, ∑ x,
        if cellIdx l v x = cellIdx l v (x + ee a) then
          sqn (hopVec (amp sg f Y) a x) else 0) +
      (∑ Y : Finset (T3 L), ∑ a, ∑ x,
        if cellIdx l v x = cellIdx l v (x + ee a) then
          0 else sqn (hopVec (amp sg f Y) a x)) := by
  classical
  unfold kinSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Y _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cellIdx l v x = cellIdx l v (x + ee a)
  · simp [hx]
  · simp [hx]

private lemma integrate_finset_general {Ξ I : Type*} [MeasurableSpace Ξ]
    (m : Measure Ξ) (s : Finset I) (g : I → Ξ → ℝ) (b : I → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) m ∧ (∫ ω, g i ω ∂m) = b i) :
    Integrable (fun ω => ∑ i ∈ s, g i ω) m ∧
      (∫ ω, (∑ i ∈ s, g i ω) ∂m) = ∑ i ∈ s, b i := by
  classical
  revert hg
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert i s hi ih =>
      intro hg
      have hgi := hg i (Finset.mem_insert_self i s)
      have hgs := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      constructor
      · simp only [Finset.sum_insert hi]
        exact hgi.1.add hgs.1
      · simp only [Finset.sum_insert hi]
        rw [integral_add hgi.1 hgs.1, hgi.2, hgs.2]

private lemma integrate_sum_general {Ξ I : Type*}
    [MeasurableSpace Ξ] [Fintype I]
    (m : Measure Ξ) (g : I → Ξ → ℝ) (b : I → ℝ)
    (hg : ∀ i, Integrable (g i) m ∧ (∫ ω, g i ω ∂m) = b i) :
    Integrable (fun ω => ∑ i, g i ω) m ∧
      (∫ ω, (∑ i, g i ω) ∂m) = ∑ i, b i := by
  exact integrate_finset_general m Finset.univ g b (fun i _ => hg i)

private lemma integral_mass_general {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L) (sg : T3 L → T3 L → ℝ)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) :
    Integrable (fun ω : T3 L → Label (T3 L) =>
      ∑ Y : Finset (T3 L), ∑ x,
        ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) (allMeasure _ _) ∧
    (∫ ω, (∑ Y : Finset (T3 L), ∑ x,
      ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) ∂allMeasure _ _) =
        holeSum sg f := by
  classical
  unfold holeSum
  apply integrate_sum_general
  intro Y
  apply integrate_sum_general
  intro x
  exact integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x)
    ((amp_hole_family_general sg f hf Y).2 x)

private lemma integral_tail_general {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L) (Ω : Finset (T3 L))
    (sg : T3 L → T3 L → ℝ)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) :
    Integrable (fun ω : T3 L → Label (T3 L) =>
      ∑ Y : Finset (T3 L), ∑ x ∈ Ωᶜ,
        ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) (allMeasure _ _) ∧
    (∫ ω, (∑ Y : Finset (T3 L), ∑ x ∈ Ωᶜ,
      ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) ∂allMeasure _ _) =
        ∑ Y : Finset (T3 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
  classical
  apply integrate_sum_general
  intro Y
  apply integrate_finset_general
  intro x _
  exact integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x)
    ((amp_hole_family_general sg f hf Y).2 x)

private lemma integral_norm_general {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) :
    Integrable (fun ω : T3 L → Label (T3 L) =>
      ∑ X : Finset (T3 L), ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2)
      (allMeasure _ _) ∧
    (∫ ω, (∑ X : Finset (T3 L),
      ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2) ∂allMeasure _ _) =
        ∑ X : Finset (T3 L), sqn (f X) := by
  classical
  apply integrate_sum_general
  intro X
  exact integral_ampl (cellIdx l v) X (f X) (hf X)

private lemma gradM_nonneg_general {L : ℕ} [NeZero L]
    (b l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ)
    (ω : T3 L → Label (T3 L)) :
    0 ≤ gradM b l v Y g ω := by
  classical
  unfold gradM
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro y _
  split_ifs <;> positivity

private lemma summed_prop_6_4_general {L : ℕ} [NeZero L]
    (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l)
    (hL : 8 * b + 4 ≤ L) (v : T3 L)
    (sg : T3 L → T3 L → ℝ)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ)
    (hf : ∀ X, Dummy X (f X))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Integrable (fun ω : T3 L → Label (T3 L) =>
      ∑ Y : Finset (T3 L),
        (freeE l v ω (amplAt l v Y (amp sg f Y) ω) -
          (1 - δ) * kap0 *
            dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω)))
      (allMeasure _ _) ∧
    Integrable (fun ω : T3 L → Label (T3 L) =>
      ∑ Y : Finset (T3 L), gradM b l v Y (amp sg f Y) ω)
      (allMeasure _ _) ∧
    (∫ ω, (∑ Y : Finset (T3 L),
      (freeE l v ω (amplAt l v Y (amp sg f Y) ω) -
        (1 - δ) * kap0 *
          dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω)))
      ∂allMeasure _ _) +
      (1 - δ) * alpha3 *
        (∫ ω, (∑ Y : Finset (T3 L),
          gradM b l v Y (amp sg f Y) ω) ∂allMeasure _ _) ≤
      ∑ Y : Finset (T3 L), ∑ a, ∑ x,
        if cellIdx l v x = cellIdx l v (x + ee a) then
          sqn (hopVec (amp sg f Y) a x) else 0 := by
  classical
  have hp (Y : Finset (T3 L)) :=
    prop_4_4 b l hb hl hL v Y (amp sg f Y)
      (amp_hole_family_general sg f hf Y) δ hδ hδ1
  have hB (Y : Finset (T3 L)) :
      Integrable (fun ω =>
        freeE l v ω (amplAt l v Y (amp sg f Y) ω) -
          (1 - δ) * kap0 *
            dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω))
        (allMeasure _ _) :=
    (hp Y).1.sub ((hp Y).2.1.const_mul ((1 - δ) * kap0))
  have hG (Y : Finset (T3 L)) :
      Integrable (fun ω => gradM b l v Y (amp sg f Y) ω)
        (allMeasure _ _) :=
    (hp Y).2.2.1
  have hBI := integrate_sum_general
    (allMeasure (T3 L) (T3 L))
    (fun (Y : Finset (T3 L)) ω =>
      freeE l v ω (amplAt l v Y (amp sg f Y) ω) -
        (1 - δ) * kap0 *
          dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω))
    (fun Y => ∫ ω,
      (freeE l v ω (amplAt l v Y (amp sg f Y) ω) -
        (1 - δ) * kap0 *
          dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω))
      ∂allMeasure _ _)
    (fun Y => ⟨hB Y, rfl⟩)
  have hGI := integrate_sum_general
    (allMeasure (T3 L) (T3 L))
    (fun (Y : Finset (T3 L)) ω => gradM b l v Y (amp sg f Y) ω)
    (fun Y => ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _)
    (fun Y => ⟨hG Y, rfl⟩)
  refine ⟨hBI.1, hGI.1, ?_⟩
  rw [hBI.2, hGI.2]
  calc
    _ = ∑ Y : Finset (T3 L),
        ((∫ ω,
          (freeE l v ω (amplAt l v Y (amp sg f Y) ω) -
            (1 - δ) * kap0 *
              dipE b l v Y ω (amplAt l v Y (amp sg f Y) ω))
          ∂allMeasure _ _) +
          (1 - δ) * alpha3 *
            (∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun Y _ => (hp Y).2.2.2

private lemma integrate_three_terms_le_general {Ξ : Type*}
    [MeasurableSpace Ξ] (m : Measure Ξ)
    (F G H B : Ξ → ℝ) (a b c d : ℝ)
    (hF : Integrable F m) (hG : Integrable G m)
    (hH : Integrable H m) (hB : Integrable B m)
    (h : ∀ ω, a * F ω - b * G ω - c * H ω ≤ d * B ω) :
    a * (∫ ω, F ω ∂m) - b * (∫ ω, G ω ∂m) -
        c * (∫ ω, H ω ∂m) ≤ d * (∫ ω, B ω ∂m) := by
  have hFG : Integrable (fun ω => a * F ω - b * G ω) m :=
    (hF.const_mul a).sub (hG.const_mul b)
  have hFGH : Integrable (fun ω => a * F ω - b * G ω - c * H ω) m :=
    hFG.sub (hH.const_mul c)
  have hI := integral_mono hFGH (hB.const_mul d) h
  rw [integral_sub hFG (hH.const_mul c),
    integral_sub (hF.const_mul a) (hG.const_mul b)] at hI
  simpa only [integral_const_mul] using hI

open Classical in
set_option maxHeartbeats 1000000 in
private lemma averaged_bracket_scales_general
    (hloop : LoopBound 3) (htwo : TwoHoleBound 3) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / C →
      ∀ (b : ℕ) (Cw : ℝ), 1 ≤ b → 0 < Cw →
      ∀ κ₁ : ℝ, 0 < κ₁ →
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ₁ ∧
      ∀ D₂ : ℝ, 0 < D₂ →
      ∃ ε₀ C₁ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧
      ∀ (ε : ℝ) (L : ℕ) [NeZero L]
        (sg : T3 L → T3 L → ℝ)
        (f : Finset (T3 L) → Cfg (T3 L) → ℂ),
        0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L →
        IsSignRule sg → (∀ X, Dummy X (f X)) →
        ∃ (l : ℕ) (v : T3 L) (w β₁ : ℝ),
          D₂ ≤ l ∧ D₂ * l ≤ L ∧
          0 < w ∧ w ≤ 1 ∧ Cw ≤ w * l ∧
          D₂ * ε * l ≤ 1 ∧ D₂ * ε ≤ β₁ ∧
          Integrable (labelBracket b l v δ κ w β₁ sg f)
            (allMeasure _ _) ∧
          (∫ ω, labelBracket b l v δ κ w β₁ sg f ω
            ∂allMeasure _ _) ≤
              (1 + C * δ) * kinSum sg f +
                C * δ * ε ^ 2 * holeSum sg f := by
  obtain ⟨C, hC, HB⟩ := bracket_average hloop htwo
  have hC0 : 0 < C := by linarith
  refine ⟨2 * C + 1, by linarith, ?_⟩
  intro δ hδ hδ1 b Cw hb hCw κ₁ hκ₁
  have hδC : δ < 1 / C := hδ1.trans_le (one_div_le_one_div_of_le hC0 (by linarith))
  have hδone : δ ≤ 1 := by
    have h1 : 1 / (2 * C + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  obtain ⟨κ₀, hκ₀, HB⟩ := HB δ hδ hδC b hb
  have hr : 0 < δ / Cw := by positivity
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min κ₁ (min κ₀ (min 1 (δ / Cw))) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact lt_min hκ₁ (lt_min hκ₀ (lt_min one_pos hr))
  have k1 : κ ≤ κ₁ := by rw [hκdef]; exact min_le_left _ _
  have k0 : κ ≤ κ₀ := by rw [hκdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have k2 : κ ≤ 1 := by
    rw [hκdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : κ ≤ δ / Cw := by
    rw [hκdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have k4 : Cw * κ ^ 2 ≤ δ := by
    have h1 : Cw * κ ≤ δ := by
      have h2 := (le_div_iff₀ hCw).mp k3
      linarith
    have h3 : κ ^ 2 ≤ κ := by nlinarith
    exact (mul_le_mul_of_nonneg_left h3 hCw.le).trans h1
  refine ⟨κ, hκ, k1, ?_⟩
  intro D₂ hD₂
  obtain ⟨l₀, C', hC', HB⟩ := HB κ hκ k0
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max C' 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact le_max_right _ _
  have hAC : C' ≤ A := by rw [hA]; exact le_max_left _ _
  have hA0 : 0 < A := by linarith
  obtain ⟨ε₀, C₁, hε₀, hC₁, HS⟩ := scale_choice (D₂ * A + D₂ + C + 2 * A) δ
    (max (max D₂ (l₀ : ℝ)) (max (4 * Cw) (8 * (b : ℝ) + 4))) (by positivity) hδ
  refine ⟨ε₀, C₁, hε₀, hC₁, ?_⟩
  intro ε L _ sg f hε hεle hL hsg hf
  obtain ⟨l, hl1, hl0, s1, s2, s3, HL⟩ := HS ε hε hεle
  obtain ⟨t1, t2⟩ := HL L hL
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hlp : (0 : ℝ) < l := by linarith
  have q1 : D₂ ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hl0)
  have q2 : (l₀ : ℝ) ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl0)
  have q3 : 4 * Cw ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hl0)
  have q4 : 8 * (b : ℝ) + 4 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans t2)
  have hDA : 0 ≤ D₂ * A := by positivity
  have p1 : D₂ * l ≤ L := le_trans (mul_le_mul_of_nonneg_right (by linarith) hlp.le) t1
  have p2 : C * l ≤ L := le_trans (mul_le_mul_of_nonneg_right (by linarith) hlp.le) t1
  obtain ⟨v, HV⟩ := HB L l sg f (by exact_mod_cast q2) p2 (by exact_mod_cast q4) hsg hf
  have hw0 : 0 < Cw / l := by positivity
  have hw1 : Cw / l ≤ 1 / 4 := by
    rw [div_le_iff₀ hlp]
    linarith
  have hβ0 : 0 < δ / (A * (l : ℝ) ^ 2) := by positivity
  have hβ1 : δ / (A * (l : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl
    nlinarith
  obtain ⟨HI, HE⟩ := HV (Cw / l) (δ / (A * (l : ℝ) ^ 2)) hw0.le hw1 hβ0.le
  have hk : 0 ≤ kinSum sg f := kinSum_nonneg_general sg f
  have hh : 0 ≤ holeSum sg f := holeSum_nonneg_general sg f
  refine ⟨l, v, Cw / l, δ / (A * (l : ℝ) ^ 2), q1, p1, hw0, by linarith, ?_, ?_, ?_, HI, HE.trans ?_⟩
  · exact (div_mul_cancel₀ Cw hlp.ne').ge
  · refine le_trans ?_ s2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hε.le) hlp.le
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ s1
    have h1 : 0 ≤ ε * (l : ℝ) ^ 2 := by positivity
    have h2 : D₂ * A ≤ D₂ * A + D₂ + C + 2 * A := by linarith
    calc D₂ * ε * (A * (l : ℝ) ^ 2) = D₂ * A * (ε * (l : ℝ) ^ 2) := by ring
      _ ≤ (D₂ * A + D₂ + C + 2 * A) * (ε * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2 h1
      _ = (D₂ * A + D₂ + C + 2 * A) * ε * (l : ℝ) ^ 2 := by ring
  · have e1 : C * (Cw / l) * κ ^ 2 * l * kinSum sg f ≤ C * δ * kinSum sg f := by
      have h1 : C * (Cw / l) * κ ^ 2 * l = C * (Cw * κ ^ 2) := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k4 hC0.le) hk
    have e2 : C' * (δ / (A * (l : ℝ) ^ 2)) * (l : ℝ) ^ 2 * kinSum sg f ≤ δ * kinSum sg f := by
      refine mul_le_mul_of_nonneg_right ?_ hk
      have h1 : C' * (δ / (A * (l : ℝ) ^ 2)) * (l : ℝ) ^ 2 = C' / A * δ := by field_simp
      rw [h1]
      exact mul_le_of_le_one_left hδ.le ((div_le_one hA0).mpr hAC)
    have e3 : C' * (1 / (l : ℝ) ^ 5 + δ / (A * (l : ℝ) ^ 2) / (l : ℝ) ^ 6) ≤ δ * ε ^ 2 := by
      have h5 : 0 < (l : ℝ) ^ 5 := by positivity
      have h1 : δ / (A * (l : ℝ) ^ 2) / (l : ℝ) ^ 6 ≤ 1 / (l : ℝ) ^ 5 := by
        refine div_le_div₀ (by norm_num) hβ1 h5 ?_
        exact pow_le_pow_right₀ hl (by norm_num)
      have h2 : C' * (1 / (l : ℝ) ^ 5 + δ / (A * (l : ℝ) ^ 2) / (l : ℝ) ^ 6) ≤ A * (2 * (1 / (l : ℝ) ^ 5)) := by
        refine mul_le_mul hAC (by linarith) (by positivity) hA0.le
      refine h2.trans (le_trans ?_ s3)
      rw [show A * (2 * (1 / (l : ℝ) ^ 5)) = 2 * A / (l : ℝ) ^ 5 by ring]
      exact div_le_div_of_nonneg_right (by linarith) h5.le
    have e4 := mul_le_mul_of_nonneg_right e3 hh
    have e5 : 0 ≤ C * δ * ε ^ 2 * holeSum sg f := by positivity
    clear * - e1 e2 e4 e5
    linarith [e1, e2, e4, e5]

private lemma averaged_bracket_parameters_general
    (hloop : LoopBound 3) (htwo : TwoHoleBound 3) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / C →
      ∀ (b : ℕ) (Cw : ℝ), 1 ≤ b → 0 < Cw →
      ∀ κ₁ : ℝ, 0 < κ₁ →
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ₁ ∧
      ∀ ε₁ D₁ D₂ : ℝ, 0 < ε₁ → 0 < D₁ → 0 < D₂ →
      ∃ ε₀ C₁ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧
      ∀ (ε : ℝ) (L : ℕ) [NeZero L]
        (sg : T3 L → T3 L → ℝ)
        (f : Finset (T3 L) → Cfg (T3 L) → ℂ),
        0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L →
        IsSignRule sg → (∀ X, Dummy X (f X)) →
        ε ≤ ε₁ ∧ D₁ / ε ≤ L ∧
        ∃ (l : ℕ) (v : T3 L) (w β₁ : ℝ),
          D₂ ≤ l ∧ D₂ * l ≤ L ∧
          0 < w ∧ w ≤ 1 ∧ Cw ≤ w * l ∧
          D₂ * ε * l ≤ 1 ∧ D₂ * ε ≤ β₁ ∧
          (∀ (Y : Finset (T3 L)) (x : T3 L) (ω : T3 L → Label (T3 L)),
            Flipped l v ω x → amplAt l v Y (amp sg f Y) ω x = 0) ∧
          Integrable (labelBracket b l v δ κ w β₁ sg f)
            (allMeasure _ _) ∧
          (∫ ω, labelBracket b l v δ κ w β₁ sg f ω
            ∂allMeasure _ _) ≤
              (1 + C * δ) * kinSum sg f +
                C * δ * ε ^ 2 * holeSum sg f := by
  classical
  obtain ⟨C, hC, hcore⟩ := averaged_bracket_scales_general hloop htwo
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδC b Cw hb hCw κ₁ hκ₁
  obtain ⟨κ, hκ, hκκ₁, hκchoice⟩ :=
    hcore δ hδ hδC b Cw hb hCw κ₁ hκ₁
  refine ⟨κ, hκ, hκκ₁, ?_⟩
  intro ε₁ D₁ D₂ hε₁ hD₁ hD₂
  obtain ⟨η, R, hη, hR, hchoice⟩ := hκchoice D₂ hD₂
  refine ⟨min η ε₁, max R D₁, by positivity,
    lt_of_lt_of_le hR (le_max_left R D₁), ?_⟩
  intro ε L inst sg f hε hε' hL hsg hf
  have hεη : ε ≤ η := hε'.trans (min_le_left η ε₁)
  have hLscale (r : ℝ) (hr : r ≤ max R D₁) :
      r / ε ≤ (L : ℝ) :=
    (div_le_div_of_nonneg_right hr hε.le).trans hL
  obtain ⟨l, v, w, β₁, hl, hlL, hw, hw1, hwl, hscale, hβ, hI, hE⟩ :=
    hchoice ε L sg f hε hεη (hLscale R (le_max_left R D₁)) hsg hf
  refine ⟨hε'.trans (min_le_right η ε₁),
    hLscale D₁ (le_max_right R D₁),
    l, v, w, β₁, hl, hlL, hw, hw1, hwl, hscale, hβ, ?_, hI, hE⟩
  intro Y x ω hx
  exact amplAt_zero_of_flipped_general l v Y (amp sg f Y) ω x hx

private lemma enlarge_integrated_constants_general
    (c d C δ m e k t A : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hsmall : c * δ ≤ 1) (hC : c + 2 * d ≤ C)
    (hm : 0 ≤ m) (he : 0 ≤ e) (hk : 0 ≤ k) (hA : 0 ≤ A)
    (h : (1 - c * δ) * m - c * δ * e - t - (1 + c * δ) * A ≤
      (1 + c * δ) * ((1 + d * δ) * k + d * δ * e)) :
    (1 - C * δ) * m - C * δ * e - t - (1 + C * δ) * A ≤
      (1 + C * δ) * k + C * δ * e := by
  have hcC : c ≤ C := by linarith
  have hδc := mul_le_mul_of_nonneg_right hcC hδ
  have hm' := mul_le_mul_of_nonneg_right
    (show 1 - C * δ ≤ 1 - c * δ by linarith) hm
  have he' := mul_le_mul_of_nonneg_right hδc he
  have hA' := mul_le_mul_of_nonneg_right
    (show 1 + c * δ ≤ 1 + C * δ by linarith) hA
  have hleft :
      (1 - C * δ) * m - C * δ * e - t - (1 + C * δ) * A ≤
        (1 - c * δ) * m - c * δ * e - t - (1 + c * δ) * A := by
    linarith
  have hcross := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hd hδ)
  have hCd := mul_le_mul_of_nonneg_right hC hδ
  have hcδ := mul_nonneg hc hδ
  have hcoeffK : (1 + c * δ) * (1 + d * δ) ≤ 1 + C * δ := by
    nlinarith only [hcross, hCd]
  have hcoeffE : (1 + c * δ) * (d * δ) ≤ C * δ := by
    nlinarith only [hcross, hCd, hcδ]
  have hright :
      (1 + c * δ) * ((1 + d * δ) * k + d * δ * e) ≤
        (1 + C * δ) * k + C * δ * e := by
    calc
      _ = ((1 + c * δ) * (1 + d * δ)) * k +
          ((1 + c * δ) * (d * δ)) * e := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right hcoeffK hk)
        (mul_le_mul_of_nonneg_right hcoeffE he)
  exact hleft.trans (h.trans hright)

private lemma choose_delta_general (C M ζ : ℝ)
    (hC : 1 ≤ C) (hM : 1 ≤ M) (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / C ∧ δ ≤ ζ ∧
      2 * (C * δ) * (M + 1) ≤ ζ := by
  have hCp : 0 < C := by linarith
  have hMp : 0 < M + 1 := by linarith
  have hden : 0 < 4 * C * (M + 1) := by positivity
  let δ : ℝ := ζ / (4 * C * (M + 1))
  have hδ : 0 < δ := by
    simp only [δ]
    exact div_pos hζ hden
  have hid : (4 * C * (M + 1)) * δ = ζ := by
    simp only [δ]
    field_simp [ne_of_gt hCp, ne_of_gt hMp] <;> ring
  have hsmall : 2 * (C * δ) * (M + 1) ≤ ζ := by
    nlinarith [hid]
  have haζ : C * δ ≤ ζ := by
    have hp : 0 ≤ (C * δ) * (2 * M + 1) :=
      mul_nonneg (mul_nonneg hCp.le hδ.le) (by linarith)
    nlinarith [hsmall]
  have hδa : δ ≤ C * δ := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hC hδ.le
  have hδC : δ < 1 / C := by
    apply (lt_div_iff₀ hCp).2
    nlinarith [haζ]
  exact ⟨δ, hδ, hδC, hδa.trans haζ, hsmall⟩

private lemma absorb_perturbation_general
    (a M ζ e m k t A : ℝ)
    (he : 0 ≤ e) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (ha : 0 ≤ a) (hM : 1 ≤ M)
    (hsmall : 2 * a * (M + 1) ≤ ζ)
    (hm : m ≤ M * e)
    (happrox :
      (1 - a) * m - a * e - t - (1 + a) * A ≤
        (1 + a) * k + a * e) :
    m - ζ * e - (1 + ζ) * A ≤ k + t := by
  have haζ : a ≤ ζ := by
    have hp : 0 ≤ a * (2 * M + 1) :=
      mul_nonneg ha (by linarith)
    nlinarith [hsmall]
  have hζ : 0 ≤ ζ := ha.trans haζ
  by_cases hmk : m ≤ k
  · have hζe := mul_nonneg hζ he
    have hζA := mul_nonneg (show 0 ≤ 1 + ζ by linarith) hA
    nlinarith
  · have hkm : k ≤ m := le_of_lt (lt_of_not_ge hmk)
    have hak := mul_le_mul_of_nonneg_left hkm ha
    have ham := mul_le_mul_of_nonneg_left hm ha
    have herr := mul_le_mul_of_nonneg_right hsmall he
    have hAz := mul_le_mul_of_nonneg_right haζ hA
    nlinarith

private lemma integrated_label_bound_general
    (hloop : LoopBound 3) (htwo : TwoHoleBound 3) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ δ M₀ : ℝ, 0 < δ → δ < 1 / C → 1 ≤ M₀ →
      ∃ ε₀ C₁ Q₀ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ 0 < Q₀ ∧
      ∀ (ε : ℝ) (L : ℕ) [NeZero L] (μ : ℝ) (Ω : Finset (T3 L))
        (sg : T3 L → T3 L → ℝ)
        (f : Finset (T3 L) → Cfg (T3 L) → ℂ),
        0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → 0 < μ →
        δ * ε ^ 2 ≤ μ → μ ≤ M₀ * ε ^ 2 →
        IsSignRule sg → (∀ X, Dummy X (f X)) →
        μ * (1 - C * δ) * holeSum sg f -
            C * δ * ε ^ 2 * holeSum sg f -
            Q₀ * ε ^ 2 * ∑ Y : Finset (T3 L), ∑ x ∈ Ωᶜ,
              sqn (amp sg f Y x) -
            (1 + C * δ) * L13 * μ ^ (5 / 2 : ℝ) * Ω.card *
              ∑ X, sqn (f X) ≤
          (1 + C * δ) * kinSum sg f +
            C * δ * ε ^ 2 * holeSum sg f := by
  classical
  obtain ⟨c, hc, hlabel⟩ := label_bound
  obtain ⟨d, hd, hparameters⟩ := averaged_bracket_parameters_general hloop htwo
  let C : ℝ := c + 2 * d + 1
  have hC : 1 ≤ C := by
    simp only [C]
    linarith
  have hcC : c ≤ C := by
    simp only [C]
    linarith
  have hdC : d ≤ C := by
    simp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro δ M₀ hδ hδC hM
  have hCp : 0 < C := by linarith
  have hδlim : ∀ D : ℝ, 0 < D → D ≤ C → δ < 1 / D := by
    intro D hD hDC
    apply (lt_div_iff₀ hD).2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hDC hδ.le)
      ((lt_div_iff₀ hCp).1 hδC)
  have hδc : δ < 1 / c := hδlim c hc hcC
  have hδd : δ < 1 / d := hδlim d (by linarith) hdC
  obtain ⟨b, Cw, hb, hCw, κ₁, hκ₁, hlabels⟩ :=
    hlabel δ M₀ hδ hδc hM
  obtain ⟨κ, hκ, hκκ₁, hchoose⟩ :=
    hparameters δ hδ hδd b Cw hb hCw κ₁ hκ₁
  obtain ⟨εLabel, D₁, D₂, Q₀, hεLabel, hD₁, hD₂, hQ₀, hlabelκ⟩ :=
    hlabels κ hκ hκκ₁
  obtain ⟨ε₀, C₁, hε₀, hC₁, hchoice⟩ :=
    hchoose εLabel D₁ D₂ hεLabel hD₁ hD₂
  refine ⟨ε₀, C₁, Q₀, hε₀, hC₁, hQ₀, ?_⟩
  intro ε L inst μ Ω sg f hε hε' hL hμ hμlow hμup hsg hf
  obtain ⟨hεLabel', hLLabel, l, v, w, β₁,
      hlD₂, hlL, hw, hw1, hwl, hscale, hβ, hflip, hB, hBE⟩ :=
    hchoice ε L sg f hε hε' hL hsg hf
  have hmass := integral_mass_general l v sg f hf
  have htail := integral_tail_general l v Ω sg f hf
  have hnorm := integral_norm_general l v f hf
  have hpoint : ∀ ω : T3 L → Label (T3 L),
      (μ * (1 - c * δ) - c * δ * ε ^ 2) *
          (∑ Y : Finset (T3 L), ∑ x,
            ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
        (Q₀ * ε ^ 2) *
          (∑ Y : Finset (T3 L), ∑ x ∈ Ωᶜ,
            ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
        ((1 + c * δ) * L13 * μ ^ (5 / 2 : ℝ) * Ω.card) *
          (∑ X : Finset (T3 L), ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2) ≤
        (1 + c * δ) * labelBracket b l v δ κ w β₁ sg f ω := by
    intro ω
    have hamp (Y : Finset (T3 L)) :
        amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y =
          amplAt l v Y (amp sg f Y) ω := by
      funext x
      exact (amplAt_eq_amp_general l v sg f Y ω x).symm
    have hp := hlabelκ ε μ w β₁ l L v Ω sg
      (fun X => ampl (cellIdx l v) X ω (f X)) ω
      hε hεLabel' hLLabel hlD₂ hlL hμlow hμup
      hw hw1 hwl hscale hβ hsg (by
        intro Y x hx
        rw [hamp Y]
        exact hflip Y x ω hx)
    simp_rw [hamp] at hp
    convert hp using 1 <;> (try simp only [labelBracket]) <;> ring
  have hi := integrate_three_terms_le_general
    (allMeasure (T3 L) (T3 L))
    (fun ω => ∑ Y : Finset (T3 L), ∑ x,
      ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2)
    (fun ω => ∑ Y : Finset (T3 L), ∑ x ∈ Ωᶜ,
      ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2)
    (fun ω => ∑ X : Finset (T3 L),
      ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2)
    (labelBracket b l v δ κ w β₁ sg f)
    (μ * (1 - c * δ) - c * δ * ε ^ 2)
    (Q₀ * ε ^ 2)
    ((1 + c * δ) * L13 * μ ^ (5 / 2 : ℝ) * Ω.card)
    (1 + c * δ)
    hmass.1 htail.1 hnorm.1 hB hpoint
  rw [hmass.2, htail.2, hnorm.2] at hi
  let A : ℝ :=
    L13 * μ ^ (5 / 2 : ℝ) * (Ω.card : ℝ) *
      ∑ X : Finset (T3 L), sqn (f X)
  have hH : 0 ≤ holeSum sg f := holeSum_nonneg_general sg f
  have hK : 0 ≤ kinSum sg f := kinSum_nonneg_general sg f
  have hS : 0 ≤ ∑ X : Finset (T3 L), sqn (f X) :=
    Finset.sum_nonneg fun X _ => sqn_nonneg_general _
  have hL13 : 0 ≤ L13 := by
    unfold L13
    positivity
  have hA : 0 ≤ A := by
    simp only [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hL13 (Real.rpow_nonneg hμ.le _))
        (Nat.cast_nonneg _))
      hS
  have hbase :
      (1 - c * δ) * (μ * holeSum sg f) -
          c * δ * (ε ^ 2 * holeSum sg f) -
          (Q₀ * ε ^ 2 *
            ∑ Y : Finset (T3 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x)) -
          (1 + c * δ) * A ≤
        (1 + c * δ) *
          ((1 + d * δ) * kinSum sg f +
            d * δ * (ε ^ 2 * holeSum sg f)) := by
    calc
      _ ≤ (1 + c * δ) *
          (∫ ω, labelBracket b l v δ κ w β₁ sg f ω
            ∂allMeasure _ _) := by
        convert hi using 1 <;> (try simp only [A]) <;> ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hBE
          (show 0 ≤ 1 + c * δ by positivity) using 1 <;> ring
  have hsmall : c * δ ≤ 1 := by
    have hlt := (lt_div_iff₀ hc).1 hδc
    nlinarith
  have hfinal := enlarge_integrated_constants_general
    c d C δ (μ * holeSum sg f) (ε ^ 2 * holeSum sg f)
    (kinSum sg f)
    (Q₀ * ε ^ 2 *
      ∑ Y : Finset (T3 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x))
    A hc.le (by linarith) hδ.le hsmall
    (by simp only [C]; linarith)
    (mul_nonneg hμ.le hH)
    (mul_nonneg (sq_nonneg ε) hH) hK hA hbase
  convert hfinal using 1 <;> (try simp only [A]) <;> ring

/-- **Theorem 2.1** for a state that is given by a function `f` on the sets of holes. -/
theorem general_bound (hloop : LoopBound 3) (htwo : TwoHoleBound 3) (M₀ ζ : ℝ) (hM : 1 ≤ M₀) (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ ε₀ C₁ Q₀ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ 0 < Q₀ ∧ ∀ (ε : ℝ) (L : ℕ) [NeZero L] (μ : ℝ) (Ω : Finset (T3 L))
      (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ), 0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → 0 < μ → μ ≤ M₀ * ε ^ 2 →
      IsSignRule sg → (∀ X, Dummy X (f X)) →
      (μ - ζ * ε ^ 2) * holeSum sg f - (1 + ζ) * L13 * μ ^ (5 / 2 : ℝ) * Ω.card * ∑ X, sqn (f X) ≤
        kinSum sg f + Q₀ * ε ^ 2 * ∑ Y : Finset (T3 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
  classical
  obtain ⟨C, hC, hbound⟩ := integrated_label_bound_general hloop htwo
  obtain ⟨δ, hδ, hδC, hδζ, hsmall⟩ :=
    choose_delta_general C M₀ ζ hC hM hζ hζ'
  obtain ⟨ε₀, C₁, Q₀, hε₀, hC₁, hQ₀, hest⟩ :=
    hbound δ M₀ hδ hδC hM
  refine ⟨ε₀, C₁, Q₀, hε₀, hC₁, hQ₀, ?_⟩
  intro ε L inst μ Ω sg f hε hε' hL hμ hμ' hsg hf
  let H : ℝ := holeSum sg f
  let K : ℝ := kinSum sg f
  let T : ℝ := ∑ Y : Finset (T3 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x)
  let S : ℝ := ∑ X : Finset (T3 L), sqn (f X)
  let A : ℝ := L13 * μ ^ (5 / 2 : ℝ) * (Ω.card : ℝ) * S
  have hH : 0 ≤ H := holeSum_nonneg_general sg f
  have hK : 0 ≤ K := kinSum_nonneg_general sg f
  have hT : 0 ≤ T := by
    simp only [T]
    exact Finset.sum_nonneg fun Y _ =>
      Finset.sum_nonneg fun x _ => sqn_nonneg_general _
  have hS : 0 ≤ S := by
    simp only [S]
    exact Finset.sum_nonneg fun X _ => sqn_nonneg_general _
  have hL13 : 0 ≤ L13 := by
    unfold L13
    positivity
  have hA : 0 ≤ A := by
    simp only [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hL13 (Real.rpow_nonneg hμ.le _))
        (Nat.cast_nonneg _))
      hS
  have htail : 0 ≤ Q₀ * ε ^ 2 * T :=
    mul_nonneg (mul_nonneg hQ₀.le (sq_nonneg ε)) hT
  have hfinal :
      (μ - ζ * ε ^ 2) * H - (1 + ζ) * A ≤
        K + Q₀ * ε ^ 2 * T := by
    by_cases hμδ : δ * ε ^ 2 ≤ μ
    · have hest' :=
        hest ε L μ Ω sg f hε hε' hL hμ hμδ hμ' hsg hf
      have hpert :
          (1 - C * δ) * (μ * H) - (C * δ) * (ε ^ 2 * H) -
              (Q₀ * ε ^ 2 * T) - (1 + C * δ) * A ≤
            (1 + C * δ) * K + (C * δ) * (ε ^ 2 * H) := by
        simp only [H, K, T, A, S]
        convert hest' using 1 <;> ring
      have hmass : μ * H ≤ M₀ * (ε ^ 2 * H) := by
        calc
          μ * H ≤ (M₀ * ε ^ 2) * H :=
            mul_le_mul_of_nonneg_right hμ' hH
          _ = M₀ * (ε ^ 2 * H) := by ring
      have ha : 0 ≤ C * δ :=
        mul_nonneg (by linarith) hδ.le
      have habs :=
        absorb_perturbation_general
          (C * δ) M₀ ζ (ε ^ 2 * H) (μ * H) K
          (Q₀ * ε ^ 2 * T) A
          (mul_nonneg (sq_nonneg ε) hH) htail hA ha hM hsmall
          hmass hpert
      convert habs using 1 <;> ring
    · have hδε : δ * ε ^ 2 ≤ ζ * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hδζ (sq_nonneg ε)
      have hcoef : μ - ζ * ε ^ 2 ≤ 0 :=
        sub_nonpos.mpr ((le_of_lt (lt_of_not_ge hμδ)).trans hδε)
      have hlinear : (μ - ζ * ε ^ 2) * H ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoef hH
      have hpenalty : 0 ≤ (1 + ζ) * A :=
        mul_nonneg (by linarith) hA
      have hrhs : 0 ≤ K + Q₀ * ε ^ 2 * T :=
        add_nonneg hK htail
      linarith
  convert hfinal using 1 <;> (try simp only [H, K, T, S, A]) <;> ring

end HubbardTexture
