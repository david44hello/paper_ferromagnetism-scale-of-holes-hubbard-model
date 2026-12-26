-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.Label
public import HubbardPlane.Body.Bracket

/-! # The lower bound for the kinetic energy (Theorem 2.1) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

private lemma sqn_nonneg_general {V : Type} [Fintype V] [DecidableEq V]
    (Ψ : Cfg V → ℂ) : 0 ≤ sqn Ψ := by
  classical
  unfold sqn
  positivity

private lemma kinSum_nonneg_general {L : ℕ} [NeZero L]
    (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ) :
    0 ≤ kinSum sg f := by
  classical
  unfold kinSum
  exact Finset.sum_nonneg fun Y _ =>
    Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun x _ => sqn_nonneg_general _

private lemma holeSum_nonneg_general {L : ℕ} [NeZero L]
    (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ) :
    0 ≤ holeSum sg f := by
  classical
  unfold holeSum
  exact Finset.sum_nonneg fun Y _ =>
    Finset.sum_nonneg fun x _ => sqn_nonneg_general _

private lemma amp_hole_family_general {L : ℕ} [NeZero L]
    (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) (Y : Finset (T2 L)) :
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
    (l : ℕ) (v : T2 L) (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ)
    (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (x : T2 L) :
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
    (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (x : T2 L)
    (hx : Flipped l v ω x) :
    amplAt l v Y g ω x = 0 := by
  exact ampl_zero_of_hole_flip_general
    (cellIdx l v) (insert x Y) ω (g x) x
    (Finset.mem_insert_self x Y) hx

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
    (l : ℕ) (v : T2 L) (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) :
    Integrable (fun ω : T2 L → Label (T2 L) =>
      ∑ Y : Finset (T2 L), ∑ x,
        ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) (allMeasure _ _) ∧
    (∫ ω, (∑ Y : Finset (T2 L), ∑ x,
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
    (l : ℕ) (v : T2 L) (Ω : Finset (T2 L))
    (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) :
    Integrable (fun ω : T2 L → Label (T2 L) =>
      ∑ Y : Finset (T2 L), ∑ x ∈ Ωᶜ,
        ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) (allMeasure _ _) ∧
    (∫ ω, (∑ Y : Finset (T2 L), ∑ x ∈ Ωᶜ,
      ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) ∂allMeasure _ _) =
        ∑ Y : Finset (T2 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
  classical
  apply integrate_sum_general
  intro Y
  apply integrate_finset_general
  intro x _
  exact integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x)
    ((amp_hole_family_general sg f hf Y).2 x)

private lemma integral_norm_general {L : ℕ} [NeZero L]
    (l : ℕ) (v : T2 L)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) :
    Integrable (fun ω : T2 L → Label (T2 L) =>
      ∑ X : Finset (T2 L), ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2)
      (allMeasure _ _) ∧
    (∫ ω, (∑ X : Finset (T2 L),
      ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2) ∂allMeasure _ _) =
        ∑ X : Finset (T2 L), sqn (f X) := by
  classical
  apply integrate_sum_general
  intro X
  exact integral_ampl (cellIdx l v) X (f X) (hf X)

private lemma integrate_ineq_general {Ξ : Type*}
    [MeasurableSpace Ξ] (m : Measure Ξ)
    (F G H A B E : Ξ → ℝ) (a b c p q r : ℝ)
    (hF : Integrable F m) (hG : Integrable G m) (hH : Integrable H m)
    (hA : Integrable A m) (hB : Integrable B m) (hE : Integrable E m)
    (h : ∀ ω, a * F ω - b * G ω - c * H ω ≤ p * A ω + q * B ω + r * E ω) :
    a * (∫ ω, F ω ∂m) - b * (∫ ω, G ω ∂m) - c * (∫ ω, H ω ∂m) ≤
      p * (∫ ω, A ω ∂m) + q * (∫ ω, B ω ∂m) + r * (∫ ω, E ω ∂m) := by
  have hFG : Integrable (fun ω => a * F ω - b * G ω) m :=
    (hF.const_mul a).sub (hG.const_mul b)
  have hFGH : Integrable (fun ω => a * F ω - b * G ω - c * H ω) m :=
    hFG.sub (hH.const_mul c)
  have hAB : Integrable (fun ω => p * A ω + q * B ω) m :=
    (hA.const_mul p).add (hB.const_mul q)
  have hABE : Integrable (fun ω => p * A ω + q * B ω + r * E ω) m :=
    hAB.add (hE.const_mul r)
  have hI := integral_mono hFGH hABE h
  rw [integral_sub hFG (hH.const_mul c),
    integral_sub (hF.const_mul a) (hG.const_mul b),
    integral_add hAB (hE.const_mul r),
    integral_add (hA.const_mul p) (hB.const_mul q)] at hI
  simpa only [integral_const_mul] using hI

private lemma enlarge_constants_general
    (c₁ c₂ C δ m e k t A : ℝ)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hδ : 0 ≤ δ)
    (hsmall : c₁ * δ ≤ 1) (hC : c₁ + 3 * c₂ + c₁ * c₂ ≤ C)
    (hm : 0 ≤ m) (he : 0 ≤ e) (hk : 0 ≤ k) (hA : 0 ≤ A)
    (h : (1 - c₁ * δ) * m - c₁ * δ * e - t - (1 + c₁ * δ) * A ≤
      (1 + c₁ * δ) * ((1 + c₂ * δ) * k + c₂ * δ * e) +
        c₁ * c₂ * δ * (k + e) + c₂ * δ * (k + e)) :
    (1 - C * δ) * m - C * δ * e - t - (1 + C * δ) * A ≤
      (1 + C * δ) * k + C * δ * e := by
  have hc₁₂ : 0 ≤ c₁ * c₂ := mul_nonneg (by linarith) (by linarith)
  have hc₁C : c₁ ≤ C := by linarith
  have hδc₁ := mul_le_mul_of_nonneg_right hc₁C hδ
  have hm' := mul_le_mul_of_nonneg_right
    (show 1 - C * δ ≤ 1 - c₁ * δ by linarith) hm
  have he' := mul_le_mul_of_nonneg_right hδc₁ he
  have hA' := mul_le_mul_of_nonneg_right
    (show 1 + c₁ * δ ≤ 1 + C * δ by linarith) hA
  have hleft :
      (1 - C * δ) * m - C * δ * e - t - (1 + C * δ) * A ≤
        (1 - c₁ * δ) * m - c₁ * δ * e - t - (1 + c₁ * δ) * A := by
    linarith
  have hcross : (c₁ * δ) * (c₂ * δ) ≤ c₂ * δ := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsmall (mul_nonneg (by linarith) hδ)
  have hCδ : (c₁ + 3 * c₂ + c₁ * c₂) * δ ≤ C * δ :=
    mul_le_mul_of_nonneg_right hC hδ
  have hcoeffK :
      (1 + c₁ * δ) * (1 + c₂ * δ) + c₁ * c₂ * δ + c₂ * δ ≤ 1 + C * δ := by
    have hexp :
        (1 + c₁ * δ) * (1 + c₂ * δ) + c₁ * c₂ * δ + c₂ * δ =
          1 + (c₁ + 3 * c₂ + c₁ * c₂) * δ + ((c₁ * δ) * (c₂ * δ) - c₂ * δ) := by
      ring
    linarith
  have hcoeffE :
      (1 + c₁ * δ) * (c₂ * δ) + c₁ * c₂ * δ + c₂ * δ ≤ C * δ := by
    have hc₁δ : 0 ≤ c₁ * δ := mul_nonneg (by linarith) hδ
    have hexp :
        (1 + c₁ * δ) * (c₂ * δ) + c₁ * c₂ * δ + c₂ * δ =
          (c₁ + 3 * c₂ + c₁ * c₂) * δ + ((c₁ * δ) * (c₂ * δ) - c₂ * δ) - c₁ * δ := by
      ring
    linarith
  have hright :
      (1 + c₁ * δ) * ((1 + c₂ * δ) * k + c₂ * δ * e) +
          c₁ * c₂ * δ * (k + e) + c₂ * δ * (k + e) ≤
        (1 + C * δ) * k + C * δ * e := by
    calc
      _ = ((1 + c₁ * δ) * (1 + c₂ * δ) + c₁ * c₂ * δ + c₂ * δ) * k +
          ((1 + c₁ * δ) * (c₂ * δ) + c₁ * c₂ * δ + c₂ * δ) * e := by ring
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

/-- **Theorem 2.1** for a state that is given by a function `f` on the sets of holes. -/
theorem general_bound (hloop : LoopBound 2) (htwo : TwoHoleBound 2) (M₀ ζ : ℝ) (hM : 1 ≤ M₀) (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ ε₀ C₁ Q₀ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ 0 < Q₀ ∧ ∀ (ε : ℝ) (L : ℕ) [NeZero L] (μ : ℝ) (Ω : Finset (T2 L))
      (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ), 0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → 0 < μ → μ ≤ M₀ * ε ^ 2 →
      IsSignRule sg → (∀ X, Dummy X (f X)) →
      (μ - ζ * ε ^ 2) * holeSum sg f - (1 + ζ) * L12 * μ ^ 2 * Ω.card * ∑ X, sqn (f X) ≤
        kinSum sg f + Q₀ * ε ^ 2 * ∑ Y : Finset (T2 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) := by
  classical
  obtain ⟨c₁, hc₁, hlabel⟩ := label_bound
  obtain ⟨c₂, hc₂, hbrack⟩ := bracket_average hloop htwo
  let C : ℝ := 10 * (c₁ + 1) * (c₂ + 1)
  have hc₁₂ : 0 ≤ c₁ * c₂ := mul_nonneg (by linarith) (by linarith)
  have hCexp : C = 10 * (c₁ * c₂) + 10 * c₁ + 10 * c₂ + 10 := by
    simp only [C]
    ring
  have hC : 1 ≤ C := by linarith
  have hC_ge : c₁ + 3 * c₂ + c₁ * c₂ ≤ C := by linarith
  have hc₁C : c₁ ≤ C := by linarith
  have hc₂C : c₂ ≤ C := by linarith
  obtain ⟨δ, hδ, hδC, hδζ, hsmall⟩ :=
    choose_delta_general C M₀ ζ hC hM hζ hζ'
  have hCp : 0 < C := by linarith
  have hδlim : ∀ R : ℝ, 0 < R → R ≤ C → δ < 1 / R := by
    intro R hR hRC
    apply (lt_div_iff₀ hR).2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRC hδ.le)
      ((lt_div_iff₀ hCp).1 hδC)
  have hδc₁ : δ < 1 / c₁ := hδlim c₁ (by linarith) hc₁C
  have hδc₂ : δ < 1 / c₂ := hδlim c₂ (by linarith) hc₂C
  have hc₁δ1 : c₁ * δ ≤ 1 := by
    have hlt := (lt_div_iff₀ (show 0 < c₁ by linarith)).1 hδc₁
    rw [mul_comm] at hlt
    linarith
  obtain ⟨b, D, Q₀, c, ε₁, hb, hD, hQ₀, hc, hε₁, hlabel'⟩ :=
    hlabel δ M₀ hδ hδc₁ hM
  obtain ⟨κ, ε₀', C₁', hκ, hκδ, hε₀', hC₁', hbrack'⟩ :=
    hbrack δ hδ hδc₂ b D c hb hD hc
  refine ⟨min ε₁ ε₀', max D C₁', Q₀, lt_min hε₁ hε₀',
    lt_of_lt_of_le hC₁' (le_max_right D C₁'), hQ₀, ?_⟩
  intro ε L inst μ Ω sg f hε hεle hL hμ hμ' hsg hf
  let H : ℝ := holeSum sg f
  let K : ℝ := kinSum sg f
  let T : ℝ := ∑ Y : Finset (T2 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x)
  let S : ℝ := ∑ X : Finset (T2 L), sqn (f X)
  let A : ℝ := L12 * μ ^ 2 * (Ω.card : ℝ) * S
  have hH : 0 ≤ H := holeSum_nonneg_general sg f
  have hK : 0 ≤ K := kinSum_nonneg_general sg f
  have hT : 0 ≤ T := by
    simp only [T]
    exact Finset.sum_nonneg fun Y _ =>
      Finset.sum_nonneg fun x _ => sqn_nonneg_general _
  have hS : 0 ≤ S := by
    simp only [S]
    exact Finset.sum_nonneg fun X _ => sqn_nonneg_general _
  have hL12 : 0 ≤ L12 := by
    unfold L12
    positivity
  have hA : 0 ≤ A := by
    simp only [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hL12 (sq_nonneg μ))
        (Nat.cast_nonneg _))
      hS
  have htail : 0 ≤ Q₀ * ε ^ 2 * T :=
    mul_nonneg (mul_nonneg hQ₀.le (sq_nonneg ε)) hT
  have hfinal :
      (μ - ζ * ε ^ 2) * H - (1 + ζ) * A ≤
        K + Q₀ * ε ^ 2 * T := by
    by_cases hμδ : δ * ε ^ 2 ≤ μ
    · have hε₁' : ε ≤ ε₁ := hεle.trans (min_le_left ε₁ ε₀')
      have hε₀'' : ε ≤ ε₀' := hεle.trans (min_le_right ε₁ ε₀')
      have hLD : D / ε ≤ (L : ℝ) :=
        (div_le_div_of_nonneg_right (le_max_left D C₁') hε.le).trans hL
      have hLC₁' : C₁' / ε ≤ (L : ℝ) :=
        (div_le_div_of_nonneg_right (le_max_right D C₁') hε.le).trans hL
      obtain ⟨s₀, hs₀c, _, hlabelω⟩ :=
        hlabel' ε μ L hε hε₁' hLD hμδ hμ'
      obtain ⟨l, v, w, β₁, hlD, hlL, hls₀, hwl, hw, hβ₁, hβ₁s₀,
          hIA, hIB, hIC, hEA, hEB, hEC⟩ :=
        hbrack' ε L sg f s₀ hε hε₀'' hLC₁' hs₀c hsg hf
      have hmass := integral_mass_general l v sg f hf
      have htailInt := integral_tail_general l v Ω sg f hf
      have hnorm := integral_norm_general l v f hf
      have hpoint : ∀ ω : T2 L → Label (T2 L),
          (μ * (1 - c₁ * δ) - c₁ * δ * ε ^ 2) *
              (∑ Y : Finset (T2 L), ∑ x,
                ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
            (Q₀ * ε ^ 2) *
              (∑ Y : Finset (T2 L), ∑ x ∈ Ωᶜ,
                ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) -
            ((1 + c₁ * δ) * L12 * μ ^ 2 * Ω.card) *
              (∑ X : Finset (T2 L), ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2) ≤
            (1 + c₁ * δ) * energyA b l v δ κ sg f ω +
              (c₁ * δ) * energyB b l v κ w β₁ sg f ω +
              D * energyC l s₀ v κ sg f ω := by
        intro ω
        have hamp (Y : Finset (T2 L)) :
            amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y =
              amplAt l v Y (amp sg f Y) ω := by
          funext x
          exact (amplAt_eq_amp_general l v sg f Y ω x).symm
        have hp := hlabelω κ w β₁ l v Ω sg
          (fun X => ampl (cellIdx l v) X ω (f X)) ω
          (fun Y => nAmp l v Y (amp sg f Y) ω)
          hκ hκδ hlD hlL hls₀ hwl hw hβ₁ hβ₁s₀ hsg
          (fun Y x hx => by
            rw [hamp Y]
            exact amplAt_zero_of_flipped_general l v Y (amp sg f Y) ω x hx)
          (fun Y I x hx => nAmp_flipped l v Y (amp sg f Y) ω I x hx)
        simp_rw [hamp] at hp
        convert hp using 1 <;> (try simp only [energyA, energyB, energyC]) <;> ring
      have hi := integrate_ineq_general
        (allMeasure (T2 L) (T2 L))
        (fun ω => ∑ Y : Finset (T2 L), ∑ x,
          ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2)
        (fun ω => ∑ Y : Finset (T2 L), ∑ x ∈ Ωᶜ,
          ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2)
        (fun ω => ∑ X : Finset (T2 L),
          ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2)
        (energyA b l v δ κ sg f)
        (energyB b l v κ w β₁ sg f)
        (energyC l s₀ v κ sg f)
        (μ * (1 - c₁ * δ) - c₁ * δ * ε ^ 2)
        (Q₀ * ε ^ 2)
        ((1 + c₁ * δ) * L12 * μ ^ 2 * Ω.card)
        (1 + c₁ * δ)
        (c₁ * δ)
        D
        hmass.1 htailInt.1 hnorm.1 hIA hIB hIC hpoint
      rw [hmass.2, htailInt.2, hnorm.2] at hi
      have hRHS1 :
          (1 + c₁ * δ) * (∫ ω, energyA b l v δ κ sg f ω ∂allMeasure (T2 L) (T2 L)) ≤
            (1 + c₁ * δ) * ((1 + c₂ * δ) * K + c₂ * δ * (ε ^ 2 * H)) := by
        have h1 : 0 ≤ 1 + c₁ * δ :=
          add_nonneg zero_le_one (mul_nonneg (by linarith) hδ.le)
        calc
          _ ≤ (1 + c₁ * δ) *
                ((1 + c₂ * δ) * kinSum sg f + c₂ * δ * ε ^ 2 * holeSum sg f) :=
            mul_le_mul_of_nonneg_left hEA h1
          _ = (1 + c₁ * δ) * ((1 + c₂ * δ) * K + c₂ * δ * (ε ^ 2 * H)) := by
            simp only [K, H]
            ring
      have hRHS2 :
          (c₁ * δ) * (∫ ω, energyB b l v κ w β₁ sg f ω ∂allMeasure (T2 L) (T2 L)) ≤
            c₁ * c₂ * δ * (K + ε ^ 2 * H) := by
        have h1 : 0 ≤ c₁ := by linarith
        calc
          (c₁ * δ) * (∫ ω, energyB b l v κ w β₁ sg f ω ∂allMeasure (T2 L) (T2 L))
              = c₁ * (δ * ∫ ω, energyB b l v κ w β₁ sg f ω ∂allMeasure (T2 L) (T2 L)) := by
            ring
          _ ≤ c₁ * (c₂ * δ * (kinSum sg f + ε ^ 2 * holeSum sg f)) :=
            mul_le_mul_of_nonneg_left hEB h1
          _ = c₁ * c₂ * δ * (K + ε ^ 2 * H) := by
            simp only [K, H]
            ring
      have hRHS3 :
          D * (∫ ω, energyC l s₀ v κ sg f ω ∂allMeasure (T2 L) (T2 L)) ≤
            c₂ * δ * (K + ε ^ 2 * H) := by
        simpa only [K, H] using hEC
      have hbase :
          (1 - c₁ * δ) * (μ * H) - c₁ * δ * (ε ^ 2 * H) -
              (Q₀ * ε ^ 2 * T) - (1 + c₁ * δ) * A ≤
            (1 + c₁ * δ) * ((1 + c₂ * δ) * K + c₂ * δ * (ε ^ 2 * H)) +
              c₁ * c₂ * δ * (K + ε ^ 2 * H) + c₂ * δ * (K + ε ^ 2 * H) := by
        have hLHS :
            (1 - c₁ * δ) * (μ * H) - c₁ * δ * (ε ^ 2 * H) -
                (Q₀ * ε ^ 2 * T) - (1 + c₁ * δ) * A =
              (μ * (1 - c₁ * δ) - c₁ * δ * ε ^ 2) * holeSum sg f -
                (Q₀ * ε ^ 2) *
                  (∑ Y : Finset (T2 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x)) -
                ((1 + c₁ * δ) * L12 * μ ^ 2 * Ω.card) *
                  (∑ X : Finset (T2 L), sqn (f X)) := by
          simp only [H, T, A, S]
          ring
        linarith
      have hpert :
          (1 - C * δ) * (μ * H) - (C * δ) * (ε ^ 2 * H) -
              (Q₀ * ε ^ 2 * T) - (1 + C * δ) * A ≤
            (1 + C * δ) * K + (C * δ) * (ε ^ 2 * H) :=
        enlarge_constants_general c₁ c₂ C δ (μ * H) (ε ^ 2 * H) K
          (Q₀ * ε ^ 2 * T) A hc₁ hc₂ hδ.le hc₁δ1 hC_ge
          (mul_nonneg hμ.le hH) (mul_nonneg (sq_nonneg ε) hH) hK hA hbase
      have hmass_ub : μ * H ≤ M₀ * (ε ^ 2 * H) := by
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
          hmass_ub hpert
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

end HubbardPlane
