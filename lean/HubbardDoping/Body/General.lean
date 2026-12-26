-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Body.Reduce
public import HubbardDoping.Body.Pointwise

/-! # The general lower bound (Proposition 7.1) -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Body

open scoped BigOperators
open MeasureTheory Classical HubbardDoping.Spin

/-- For a fixed label the amplitudes are the values of an antisymmetric function of the positions of the holes. -/
theorem amplAt_eq_amp {d L : ℕ} [NeZero L] (l : ℕ) (v : Tor d L) (sg : Tor d L → Tor d L → ℝ)
    (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ) (ω : Tor d L → Label (Tor d L)) (Y : Finset (Tor d L)) (x : Tor d L) :
    amplAt l v Y (amp sg f Y) ω x = amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x := by
  by_cases hx : x ∈ Y
  · simp [amplAt, amp, hx, ampl]
  · simp only [amplAt, amp, ite_eq_right hx, ampl, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    ring

private lemma general_sqn_nonneg {V : Type*} [Fintype V] [DecidableEq V] (Ψ : Cfg V → ℂ) :
    0 ≤ sqn Ψ := by
  unfold sqn
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma general_amp_dummy {V : Type} [Fintype V] [DecidableEq V]
    (sg : V → V → ℝ) (f : Finset V → Cfg V → ℂ)
    (hf : ∀ X, Dummy X (f X)) (Y : Finset V) (x : V) :
    Dummy (insert x Y) (amp sg f Y x) := by
  intro σ hσ
  by_cases hx : x ∈ Y
  · simp [amp, hx]
  · simp only [amp, ite_eq_right hx, Pi.smul_apply, smul_eq_mul]
    rw [hf (insert x Y) σ hσ, mul_zero]

private lemma general_potBound_nonneg (d L : ℕ) [NeZero L] (σ : ℝ)
    (P : Tor d L → ℝ) (hσ : 0 < σ) :
    0 ≤ potBound d L σ P := by
  have hg₁ : 0 < Real.Gamma ((3 / 2 : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by norm_num)
  have hg₂ : 0 < Real.Gamma ((3 / 2 : ℝ) + 1 + (d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  unfold potBound ltConst
  positivity

private lemma general_bondPhase_norm {d L : ℕ} [NeZero L] (l : ℕ)
    (v : Tor d L) (ω : Tor d L → Label (Tor d L)) (a : Fin d) (x : Tor d L) :
    ‖bondPhase l v ω a x‖ = 1 := by
  unfold bondPhase
  split_ifs with h
  · simp
  · unfold wallPhase
    split_ifs with h'
    · simp
    · rw [norm_div]
      have hn :
          ‖ip (dirVec (ω (cellIdx l v x)).1)
            (dirVec (ω (cellIdx l v (x + Pi.single a 1))).1)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr h'
      simpa using div_self hn

private lemma general_bond_weight {d L : ℕ} [NeZero L] (l : ℕ)
    (v : Tor d L) (κ w : ℝ) (ω : Tor d L → Label (Tor d L))
    (Y : Finset (Tor d L)) (a : Fin d) (x : Tor d L) :
    (if weakBond l v κ ω Y a x then w / 2
      else if droppedBond l v κ ω Y a x then 0 else 1) =
    (if freeBond l v ω a x then (1 : ℝ)
      else if weakBond l v κ ω Y a x then w / 2 else 0) := by
  by_cases hfree : freeBond l v ω a x
  · have hweak : ¬weakBond l v κ ω Y a x := fun h => h.1 hfree.1
    simp [hfree, hweak, droppedBond]
  · by_cases hweak : weakBond l v κ ω Y a x
    · simp [hfree, hweak]
    · simp [hfree, hweak, droppedBond]

private lemma general_integrate_finset {Ω I : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) (s : Finset I) (g : I → Ω → ℝ) (b : I → ℝ)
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

private lemma general_integrate_sum {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (m : Measure Ω) (g : I → Ω → ℝ) (b : I → ℝ)
    (hg : ∀ i, Integrable (g i) m ∧ (∫ ω, g i ω ∂m) = b i) :
    Integrable (fun ω => ∑ i, g i ω) m ∧
      (∫ ω, (∑ i, g i ω) ∂m) = ∑ i, b i := by
  exact general_integrate_finset m Finset.univ g b (fun i _ => hg i)

private def generalAveragedKinetic {d L : ℕ} [NeZero L] (l : ℕ)
    (v : Tor d L) (κ w : ℝ) (sg : Tor d L → Tor d L → ℝ)
    (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ) : ℝ :=
  ∑ Y : Finset (Tor d L), ∑ a, ∑ x, ∫ ω,
    (if freeBond l v ω a x then (1 : ℝ)
      else if weakBond l v κ ω Y a x then w / 2 else 0) *
      ‖amplAt l v Y (amp sg f Y) ω (x + Pi.single a 1) -
        bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2
      ∂allMeasure _ _

private def generalAveragedMarked {d L : ℕ} [NeZero L] (l : ℕ)
    (v : Tor d L) (κ : ℝ) (sg : Tor d L → Tor d L → ℝ)
    (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ) : ℝ :=
  ∑ Y : Finset (Tor d L), ∑ x, ∫ ω,
    (if ∃ a, droppedBond l v κ ω Y a x ∨
        droppedBond l v κ ω Y a (x - Pi.single a 1) then
      ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0) ∂allMeasure _ _

/-- A length `l` with `ε l² → 0` and `ε² l⁶ → ∞`: take `l = ⌈ε^(-2/5)⌉`. -/
private lemma general_exists_length (η R : ℝ) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ l : ℕ, R ≤ (l : ℝ) ∧ ε * (l : ℝ) ^ 2 ≤ η ∧ R ≤ ε ^ 2 * (l : ℝ) ^ 6 := by
  obtain ⟨T, hT₁, hTR, hTη⟩ : ∃ T : ℝ, 1 ≤ T ∧ R ≤ T ∧ 4 / η ≤ T :=
    ⟨max 1 (max R (4 / η)), le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hT₀ : 0 < T := by linarith
  refine ⟨(T ^ 5)⁻¹, by positivity, ?_⟩
  intro ε hε hεT
  obtain ⟨t, ht₀, ht₅⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 5 = ε⁻¹ :=
    ⟨(ε⁻¹) ^ (((5 : ℕ) : ℝ)⁻¹), by positivity,
      Real.rpow_inv_natCast_pow (by positivity) (by norm_num)⟩
  have hTt : T ≤ t := by
    have hpow : T ^ 5 ≤ t ^ 5 := by
      rw [ht₅]
      exact (le_inv_comm₀ hε (by positivity)).1 hεT
    exact (pow_le_pow_iff_left₀ hT₀.le ht₀ (by norm_num)).1 hpow
  have hεt : ε * t ^ 5 = 1 := by
    rw [ht₅]
    exact mul_inv_cancel₀ hε.ne'
  have ht₁ : 1 ≤ t := le_trans hT₁ hTt
  have htt : t ≤ t ^ 2 := by nlinarith only [ht₁]
  have hlow : t ^ 2 ≤ (⌈t ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hupp : (⌈t ^ 2⌉₊ : ℝ) ≤ 2 * t ^ 2 := by
    have h := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ t ^ 2 by positivity)).le
    linarith
  refine ⟨⌈t ^ 2⌉₊, by linarith, ?_, ?_⟩
  · have hsq : (⌈t ^ 2⌉₊ : ℝ) ^ 2 ≤ (2 * t ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hupp 2
    have hfour : 4 ≤ η * t := by
      have h := (div_le_iff₀ hη).1 (le_trans hTη hTt)
      linarith
    calc
      ε * (⌈t ^ 2⌉₊ : ℝ) ^ 2 ≤ ε * (2 * t ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hε.le
      _ = 4 * (ε * t ^ 4) := by ring
      _ ≤ (η * t) * (ε * t ^ 4) :=
        mul_le_mul_of_nonneg_right hfour (by positivity)
      _ = η * (ε * t ^ 5) := by ring
      _ = η := by rw [hεt, mul_one]
  · have hsix : (t ^ 2) ^ 6 ≤ (⌈t ^ 2⌉₊ : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hlow 6
    calc
      R ≤ t ^ 2 := by linarith
      _ = (ε * t ^ 5) ^ 2 * t ^ 2 := by rw [hεt]; ring
      _ = ε ^ 2 * (t ^ 2) ^ 6 := by ring
      _ ≤ ε ^ 2 * (⌈t ^ 2⌉₊ : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_left hsix (sq_nonneg ε)

private lemma general_choose_scales (d : ℕ) (hd : 2 ≤ d)
    (Cᵣ C₁ C₂ δ : ℝ) (hCᵣ : 0 < Cᵣ) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (hδ : 0 < δ) :
    ∃ ε₀ C₃ : ℝ, 0 < ε₀ ∧ 0 < C₃ ∧
      ∀ (ε : ℝ) (L : ℕ), 0 < ε → ε ≤ ε₀ → C₃ / ε ≤ (L : ℝ) →
        ∃ (l : ℕ) (κ w β : ℝ),
          ε ≤ 1 ∧
          C₁ / ε ≤ (L : ℝ) ∧
          5 ≤ l ∧
          16 * l ≤ L ∧
          Cᵣ * (l : ℝ) ≤ (L : ℝ) ∧
          0 < κ ∧ κ ≤ 1 ∧
          0 < w ∧ w ≤ 1 ∧
          C₂ * ε ^ 2 ≤ 1 ∧
          C₂ ≤ w / 2 * (l : ℝ) ∧
          C₂ * ε * (l : ℝ) ≤ 1 ∧
          C₂ * ε ≤ β ∧
          0 ≤ β ∧
          Cᵣ * w / (l : ℝ) *
              ((κ ^ 2 + 1 / (l : ℝ) ^ d) * (l : ℝ) ^ 2) ≤ δ ∧
          Cᵣ * w / (l : ℝ) / (l : ℝ) ^ (2 * d) ≤ δ * ε ^ 2 ∧
          β * (Cᵣ / κ ^ 4) * (l : ℝ) ^ 2 ≤ δ ∧
          β * (Cᵣ / κ ^ 4) / (l : ℝ) ^ (2 * d) ≤ δ * ε ^ 2 := by
  -- `κ` depends on `δ`, `Cᵣ`, `C₂` only
  obtain ⟨κ, hκ, hκ₁, hκs⟩ :
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 4 * Cᵣ * C₂ * κ ^ 2 ≤ δ := by
    have hq : 0 < δ / (4 * Cᵣ * C₂) := by positivity
    obtain ⟨κ, hκ, hκm⟩ := exists_between (lt_min one_pos hq)
    have hκ₁ : κ ≤ 1 := (lt_of_lt_of_le hκm (min_le_left _ _)).le
    have hκq : κ ≤ δ / (4 * Cᵣ * C₂) :=
      (lt_of_lt_of_le hκm (min_le_right _ _)).le
    have hκκ : κ ^ 2 ≤ κ := by nlinarith only [hκ, hκ₁]
    refine ⟨κ, hκ, hκ₁, ?_⟩
    have h₁ := (le_div_iff₀ (show 0 < 4 * Cᵣ * C₂ by positivity)).1 hκq
    have h₂ := mul_le_mul_of_nonneg_left hκκ
      (show 0 ≤ 4 * Cᵣ * C₂ by positivity)
    linarith
  obtain ⟨η, hη, hη₁, hηC, hηβ⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ C₂ * η ≤ 1 ∧ C₂ * Cᵣ * η ≤ δ * κ ^ 4 := by
    have h₁ : 0 < 1 / C₂ := by positivity
    have h₂ : 0 < δ * κ ^ 4 / (C₂ * Cᵣ) := by positivity
    obtain ⟨η, hη, hηm⟩ := exists_between (lt_min one_pos (lt_min h₁ h₂))
    have hm₁ : η ≤ 1 := (lt_of_lt_of_le hηm (min_le_left _ _)).le
    have hm₂ : η ≤ 1 / C₂ :=
      (lt_of_lt_of_le hηm (le_trans (min_le_right _ _) (min_le_left _ _))).le
    have hm₃ : η ≤ δ * κ ^ 4 / (C₂ * Cᵣ) :=
      (lt_of_lt_of_le hηm (le_trans (min_le_right _ _) (min_le_right _ _))).le
    have h₃ := (le_div_iff₀ hC₂).1 hm₂
    have h₄ := (le_div_iff₀ (show 0 < C₂ * Cᵣ by positivity)).1 hm₃
    exact ⟨η, hη, hm₁, by linarith, by linarith⟩
  obtain ⟨R, hR₅, hRw, hRκ, hRδ⟩ :
      ∃ R : ℝ, 5 ≤ R ∧ 2 * C₂ ≤ R ∧ 1 / κ ^ 2 ≤ R ∧ 2 * Cᵣ * C₂ / δ ≤ R :=
    ⟨max (max 5 (2 * C₂)) (max (1 / κ ^ 2) (2 * Cᵣ * C₂ / δ)),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  obtain ⟨ε₁, hε₁, hlength⟩ := general_exists_length η R hη
  refine ⟨min 1 ε₁, C₁ + 16 + Cᵣ, lt_min one_pos hε₁, by positivity, ?_⟩
  intro ε L hε hεm hLL
  have hε_one : ε ≤ 1 := le_trans hεm (min_le_left _ _)
  obtain ⟨l, hRl, hlη, hRε⟩ :=
    hlength ε hε (le_trans hεm (min_le_right _ _))
  have hl₅ : (5 : ℝ) ≤ (l : ℝ) := le_trans hR₅ hRl
  have hl₀ : (0 : ℝ) < (l : ℝ) := by linarith
  have hl₁ : (1 : ℝ) ≤ (l : ℝ) := by linarith
  have hll : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith only [hl₁]
  have hεl : ε * (l : ℝ) ≤ η :=
    le_trans (mul_le_mul_of_nonneg_left hll hε.le) hlη
  have hεη : ε ≤ η := by
    have h := mul_le_mul_of_nonneg_left hl₁ hε.le
    linarith
  have hLε : C₁ + 16 + Cᵣ ≤ (L : ℝ) * ε := (div_le_iff₀ hε).1 hLL
  -- everything of the size `c l` with `c ≤ C₁ + 16 + Cᵣ` is at most `L`
  have hbelow (c : ℝ) (hc : 0 ≤ c) (hcC : c ≤ C₁ + 16 + Cᵣ) :
      c * (l : ℝ) ≤ (L : ℝ) := by
    have h₁ : c * (l : ℝ) * ε ≤ (L : ℝ) * ε := by
      calc
        c * (l : ℝ) * ε = c * (ε * (l : ℝ)) := by ring
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left (le_trans hεl hη₁) hc
        _ ≤ (L : ℝ) * ε := by linarith
    exact le_of_mul_le_mul_right h₁ hε
  have hld : 1 / (l : ℝ) ^ d ≤ κ ^ 2 := by
    have hpow : (l : ℝ) ≤ (l : ℝ) ^ d := by
      simpa only [pow_one] using
        pow_le_pow_right₀ hl₁ (show 1 ≤ d by omega)
    rw [div_le_iff₀ (by positivity)]
    have h₁ := (div_le_iff₀ (show 0 < κ ^ 2 by positivity)).1
      (le_trans hRκ (le_trans hRl hpow))
    linarith
  have hRpow : R ≤ ε ^ 2 * (l : ℝ) ^ (2 * d + 2) :=
    le_trans hRε (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl₁ (by omega)) (sq_nonneg ε))
  have hsplit : (l : ℝ) ^ (2 * d + 2) = (l : ℝ) ^ (2 * d) * (l : ℝ) ^ 2 :=
    pow_add _ _ _
  have hlpos : 0 < (l : ℝ) ^ (2 * d + 2) := by positivity
  refine ⟨l, κ, 2 * C₂ / (l : ℝ), δ * κ ^ 4 / (Cᵣ * (l : ℝ) ^ 2),
    hε_one, ?_, by exact_mod_cast hl₅, ?_, hbelow Cᵣ hCᵣ.le (by linarith),
    hκ, hκ₁, by positivity, ?_, ?_, ?_, ?_, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hε]
    linarith
  · exact_mod_cast hbelow 16 (by norm_num) (by linarith)
  · rw [div_le_one hl₀]
    exact le_trans hRw hRl
  · have hεε : ε ^ 2 ≤ η := by nlinarith only [hε, hε_one, hεη]
    exact le_trans (mul_le_mul_of_nonneg_left hεε hC₂.le) hηC
  · exact le_of_eq (by field_simp)
  · rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hεl hC₂.le) hηC
  · rw [le_div_iff₀ (by positivity)]
    calc
      C₂ * ε * (Cᵣ * (l : ℝ) ^ 2) = C₂ * Cᵣ * (ε * (l : ℝ) ^ 2) := by ring
      _ ≤ C₂ * Cᵣ * η := mul_le_mul_of_nonneg_left hlη (by positivity)
      _ ≤ δ * κ ^ 4 := hηβ
  · calc
      Cᵣ * (2 * C₂ / (l : ℝ)) / (l : ℝ) *
          ((κ ^ 2 + 1 / (l : ℝ) ^ d) * (l : ℝ) ^ 2) =
          2 * Cᵣ * C₂ * (κ ^ 2 + 1 / (l : ℝ) ^ d) := by
        generalize 1 / (l : ℝ) ^ d = r
        field_simp
      _ ≤ 2 * Cᵣ * C₂ * (κ ^ 2 + κ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * Cᵣ * C₂ * κ ^ 2 := by ring
      _ ≤ δ := hκs
  · have heq : Cᵣ * (2 * C₂ / (l : ℝ)) / (l : ℝ) / (l : ℝ) ^ (2 * d) =
        2 * Cᵣ * C₂ / (l : ℝ) ^ (2 * d + 2) := by
      rw [hsplit]
      field_simp
    rw [heq, div_le_iff₀ hlpos]
    have h₁ := (div_le_iff₀ hδ).1 (le_trans hRδ hRpow)
    linarith
  · exact le_of_eq (by field_simp)
  · have heq : δ * κ ^ 4 / (Cᵣ * (l : ℝ) ^ 2) * (Cᵣ / κ ^ 4) /
        (l : ℝ) ^ (2 * d) = δ / (l : ℝ) ^ (2 * d + 2) := by
      rw [hsplit]
      field_simp
    rw [heq, div_le_iff₀ hlpos]
    have h₁ : δ * 1 ≤ δ * (ε ^ 2 * (l : ℝ) ^ (2 * d + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    linarith

private lemma general_integrate_pointwise {d L : ℕ} [NeZero L]
    (l : ℕ) (v : Tor d L) (κ w β δ C ε μ σ : ℝ)
    (P : Tor d L → ℝ) (sg : Tor d L → Tor d L → ℝ)
    (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ)
    (hd : 1 ≤ d) (hl : 5 ≤ l) (hL : 16 * l ≤ L)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (hf : ∀ X, Dummy X (f X))
    (hlabel : ∀ ω : Tor d L → Label (Tor d L),
      μ * (1 - C * δ) *
          ∑ Y : Finset (Tor d L), ∑ x,
            ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x‖ ^ 2 -
        C * δ * ε ^ 2 *
          ∑ Y : Finset (Tor d L), ∑ x,
            ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x‖ ^ 2 -
        (1 + C * δ) * potBound d L σ P *
          ∑ X, ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2 ≤
      (1 + C * δ) * ∑ Y : Finset (Tor d L),
        ((∑ a, ∑ x,
            (if weakBond l v κ ω Y a x then w / 2
              else if droppedBond l v κ ω Y a x then 0 else 1) *
              ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y
                    (x + Pi.single a 1) -
                bondPhase l v ω a x *
                  amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x‖ ^ 2) +
          β * (∑ x,
            if ∃ a, droppedBond l v κ ω Y a x ∨
                droppedBond l v κ ω Y a (x - Pi.single a 1) then
              ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x‖ ^ 2
            else 0) +
          ∑ x, (μ - P x) *
            ‖amp sg (fun X => ampl (cellIdx l v) X ω (f X)) Y x‖ ^ 2)) :
    μ * (1 - C * δ) * holeSum sg f -
        C * δ * ε ^ 2 * holeSum sg f -
        (1 + C * δ) * potBound d L σ P * ∑ X, sqn (f X) ≤
      (1 + C * δ) *
        (generalAveragedKinetic l v κ w sg f +
          β * generalAveragedMarked l v κ sg f +
          ∑ Y : Finset (Tor d L), ∑ x, (μ - P x) * sqn (amp sg f Y x)) := by
  let m := allMeasure (Tor d L) (Tor d L)
  let A := fun ω : Tor d L → Label (Tor d L) =>
    ∑ Y : Finset (Tor d L), ∑ x, ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2
  let N := fun ω : Tor d L → Label (Tor d L) =>
    ∑ X : Finset (Tor d L), ‖ampl (cellIdx l v) X ω (f X)‖ ^ 2
  let K := fun ω : Tor d L → Label (Tor d L) =>
    ∑ Y : Finset (Tor d L), ∑ a, ∑ x,
      (if freeBond l v ω a x then (1 : ℝ)
        else if weakBond l v κ ω Y a x then w / 2 else 0) *
        ‖amplAt l v Y (amp sg f Y) ω (x + Pi.single a 1) -
          bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2
  let T := fun ω : Tor d L → Label (Tor d L) =>
    ∑ Y : Finset (Tor d L), ∑ x,
      if ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - Pi.single a 1) then
        ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0
  let V := fun ω : Tor d L → Label (Tor d L) =>
    ∑ Y : Finset (Tor d L), ∑ x,
      (μ - P x) * ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2
  have hfamily (Y : Finset (Tor d L)) : IsHoleFamily Y (amp sg f Y) := by
    constructor
    · intro x hx
      simp [amp, hx]
    · intro x
      exact general_amp_dummy sg f hf Y x
  have ha (Y : Finset (Tor d L)) (x : Tor d L) :
      Integrable (fun ω => ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2) m ∧
        (∫ ω, ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂m) =
          sqn (amp sg f Y x) := by
    exact integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x)
      (general_amp_dummy sg f hf Y x)
  have hA : Integrable A m ∧ (∫ ω, A ω ∂m) = holeSum sg f := by
    dsimp only [A]
    unfold holeSum
    exact general_integrate_sum m _ _ (fun Y =>
      general_integrate_sum m _ _ (fun x => ha Y x))
  have hN : Integrable N m ∧ (∫ ω, N ω ∂m) = ∑ X, sqn (f X) := by
    exact general_integrate_sum m _ _ (fun X =>
      integral_ampl (cellIdx l v) X (f X) (hf X))
  obtain ⟨Cw, hCw, hweak⟩ := weak_bond d hd
  have hki (Y : Finset (Tor d L)) (a : Fin d) (x : Tor d L) :
      Integrable (fun ω =>
        (if freeBond l v ω a x then (1 : ℝ)
          else if weakBond l v κ ω Y a x then w / 2 else 0) *
          ‖amplAt l v Y (amp sg f Y) ω (x + Pi.single a 1) -
            bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2) m := by
    have hfree := (free_bond l (by omega) (by omega) v Y
      (amp sg f Y) (hfamily Y) a x).1
    have hweak' := (hweak L l v κ Y (amp sg f Y) a x
      hl hL hκ hκ' (hfamily Y)).1
    let Q := fun ω : Tor d L → Label (Tor d L) =>
      ‖amplAt l v Y (amp sg f Y) ω (x + Pi.single a 1) -
        bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2
    change Integrable (fun ω =>
      (if freeBond l v ω a x then (1 : ℝ)
        else if weakBond l v κ ω Y a x then w / 2 else 0) * Q ω) m
    have hfun :
        (fun ω => (if freeBond l v ω a x then (1 : ℝ)
          else if weakBond l v κ ω Y a x then w / 2 else 0) * Q ω) =
        (fun ω => (if freeBond l v ω a x then Q ω else 0) +
          w / 2 * (if weakBond l v κ ω Y a x then Q ω else 0)) := by
      funext ω
      by_cases hfr : freeBond l v ω a x
      · have hwe : ¬weakBond l v κ ω Y a x := fun h => h.1 hfr.1
        simp [hfr, hwe]
      · by_cases hwe : weakBond l v κ ω Y a x <;> simp [hfr, hwe]
    rw [hfun]
    exact hfree.add (hweak'.const_mul (w / 2))
  have hK : Integrable K m ∧
      (∫ ω, K ω ∂m) = generalAveragedKinetic l v κ w sg f := by
    dsimp only [K, generalAveragedKinetic]
    exact general_integrate_sum m _ _ (fun Y =>
      general_integrate_sum m _ _ (fun a =>
        general_integrate_sum m _ _ (fun x => ⟨hki Y a x, rfl⟩)))
  obtain ⟨Cm, hCm, hmarked⟩ := marked_site d hd
  have hT : Integrable T m ∧
      (∫ ω, T ω ∂m) = generalAveragedMarked l v κ sg f := by
    dsimp only [T, generalAveragedMarked]
    exact general_integrate_sum m _ _ (fun Y =>
      general_integrate_sum m _ _ (fun x =>
        ⟨(hmarked L l v κ Y (amp sg f Y) x
          hl hL hκ hκ' (hfamily Y)).1, rfl⟩))
  have hV : Integrable V m ∧
      (∫ ω, V ω ∂m) =
        ∑ Y : Finset (Tor d L), ∑ x, (μ - P x) * sqn (amp sg f Y x) := by
    dsimp only [V]
    refine general_integrate_sum m _ _ (fun Y => ?_)
    refine general_integrate_sum m _ _ (fun x => ?_)
    refine ⟨(ha Y x).1.const_mul (μ - P x), ?_⟩
    rw [integral_const_mul, (ha Y x).2]
  have hpoint : ∀ ω,
      μ * (1 - C * δ) * A ω - C * δ * ε ^ 2 * A ω -
          (1 + C * δ) * potBound d L σ P * N ω ≤
        (1 + C * δ) * (K ω + β * T ω + V ω) := by
    intro ω
    have hp := hlabel ω
    simp only [← amplAt_eq_amp, general_bond_weight] at hp
    simpa only [A, N, K, T, V, Finset.sum_add_distrib,
      ← Finset.mul_sum] using hp
  have hleft : Integrable (fun ω =>
      μ * (1 - C * δ) * A ω - C * δ * ε ^ 2 * A ω -
        (1 + C * δ) * potBound d L σ P * N ω) m :=
    ((hA.1.const_mul (μ * (1 - C * δ))).sub
      (hA.1.const_mul (C * δ * ε ^ 2))).sub
        (hN.1.const_mul ((1 + C * δ) * potBound d L σ P))
  have hright : Integrable
      (fun ω => (1 + C * δ) * (K ω + β * T ω + V ω)) m :=
    ((hK.1.add (hT.1.const_mul β)).add hV.1).const_mul (1 + C * δ)
  have hmono := integral_mono hleft hright hpoint
  have hleftEval :
      (∫ ω, (μ * (1 - C * δ) * A ω - C * δ * ε ^ 2 * A ω -
        (1 + C * δ) * potBound d L σ P * N ω) ∂m) =
      μ * (1 - C * δ) * holeSum sg f -
        C * δ * ε ^ 2 * holeSum sg f -
        (1 + C * δ) * potBound d L σ P * ∑ X, sqn (f X) := by
    have hdiff : Integrable (fun ω =>
        μ * (1 - C * δ) * A ω - C * δ * ε ^ 2 * A ω) m :=
      (hA.1.const_mul (μ * (1 - C * δ))).sub
        (hA.1.const_mul (C * δ * ε ^ 2))
    rw [integral_sub hdiff (hN.1.const_mul _),
      integral_sub (hA.1.const_mul _) (hA.1.const_mul _)]
    simp only [integral_const_mul, hA.2, hN.2]
  have hrightEval :
      (∫ ω, (1 + C * δ) * (K ω + β * T ω + V ω) ∂m) =
      (1 + C * δ) *
        (generalAveragedKinetic l v κ w sg f +
          β * generalAveragedMarked l v κ sg f +
          ∑ Y : Finset (Tor d L), ∑ x, (μ - P x) * sqn (amp sg f Y x)) := by
    have hsum : Integrable (fun ω => K ω + β * T ω) m :=
      hK.1.add (hT.1.const_mul β)
    rw [integral_const_mul,
      integral_add hsum hV.1,
      integral_add hK.1 (hT.1.const_mul β)]
    simp only [integral_const_mul, hK.2, hT.2, hV.2]
  rw [hleftEval, hrightEval] at hmono
  exact hmono

private lemma general_absorb_errors
    (C δ M ζ ε μ H B K V : ℝ)
    (hC : 0 < C) (hδ : 0 < δ) (hζ : 0 < ζ)
    (ht : (C + 1) * δ ≤ 1)
    (hsmall : (6 * M + 5) * ((C + 1) * δ) ≤ ζ)
    (hμ : 0 ≤ μ) (hμM : μ ≤ M * ε ^ 2)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hraw :
      μ * (1 - C * δ) * H - C * δ * ε ^ 2 * H - (1 + C * δ) * B ≤
        (1 + C * δ) * ((1 + 2 * δ) * K + 2 * δ * ε ^ 2 * H + V)) :
    (μ - ζ * ε ^ 2) * H - (1 + ζ) * B ≤ K + V := by
  let t : ℝ := (C + 1) * δ
  let D : ℝ := (1 + C * δ) * (1 + 2 * δ)
  have hq : 0 ≤ C * δ := le_of_lt (mul_pos hC hδ)
  have ht₀ : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht₁ : t ≤ 1 := ht
  have hqt : C * δ ≤ t := by
    dsimp [t]
    nlinarith only [hδ]
  have hδt : δ ≤ t := by
    dsimp [t]
    nlinarith only [hq]
  have hq₁ : C * δ ≤ 1 := le_trans hqt ht₁
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  have hDa : 1 + C * δ ≤ D := by
    have hm : 0 ≤ (1 + C * δ) * (2 * δ) := by positivity
    dsimp [D]
    nlinarith only [hm]
  have hD₁ : 1 ≤ D := by
    linarith
  have hDt : D ≤ (1 + t) * (1 + 2 * t) := by
    dsimp only [D]
    exact mul_le_mul (by linarith) (by linarith)
      (by linarith) (by linarith)
  have htt : t * t ≤ t := by
    have hm : 0 ≤ (1 - t) * t :=
      mul_nonneg (by linarith) ht₀
    nlinarith only [hm]
  have hD₅ : D ≤ 1 + 5 * t := by
    nlinarith only [hDt, htt]
  have hgap : D - 1 + C * δ ≤ 6 * t := by
    linarith
  have herror : C * δ + 2 * (1 + C * δ) * δ ≤ 5 * t := by
    have hm : 2 * (1 + C * δ) * δ ≤ 4 * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ.le
    linarith
  have hμerror :
      (D - 1 + C * δ) * μ ≤ (6 * t) * (M * ε ^ 2) :=
    mul_le_mul hgap hμM hμ (by positivity)
  have hεerror :
      (C * δ + 2 * (1 + C * δ) * δ) * ε ^ 2 ≤ 5 * t * ε ^ 2 :=
    mul_le_mul_of_nonneg_right herror (sq_nonneg ε)
  have hsmallt : (6 * M + 5) * t ≤ ζ := hsmall
  have hsmallε :
      (6 * M + 5) * t * ε ^ 2 ≤ ζ * ε ^ 2 :=
    mul_le_mul_of_nonneg_right hsmallt (sq_nonneg ε)
  have hζD : ζ ≤ D * ζ := by
    have hm : 0 ≤ (D - 1) * ζ :=
      mul_nonneg (by linarith) hζ.le
    nlinarith only [hm]
  have hζDε : ζ * ε ^ 2 ≤ D * ζ * ε ^ 2 :=
    mul_le_mul_of_nonneg_right hζD (sq_nonneg ε)
  have hcoeff :
      D * (μ - ζ * ε ^ 2) ≤
        μ * (1 - C * δ) - C * δ * ε ^ 2 -
          (1 + C * δ) * (2 * δ * ε ^ 2) := by
    nlinarith only [hμerror, hεerror, hsmallε, hζDε]
  have hcoeffH := mul_le_mul_of_nonneg_right hcoeff hH
  have hDz : 0 ≤ D * ζ := mul_nonneg hDpos.le hζ.le
  have hpotcoeff : 1 + C * δ ≤ D * (1 + ζ) := by
    nlinarith only [hDa, hDz]
  have hpot : (1 + C * δ) * B ≤ D * (1 + ζ) * B :=
    mul_le_mul_of_nonneg_right hpotcoeff hB
  have hVboost : (1 + C * δ) * V ≤ D * V :=
    mul_le_mul_of_nonneg_right hDa hV
  have hraw' :
      μ * (1 - C * δ) * H - C * δ * ε ^ 2 * H -
          (1 + C * δ) * B - (1 + C * δ) * (2 * δ * ε ^ 2) * H ≤
        D * (K + V) := by
    dsimp only [D] at hVboost ⊢
    nlinarith only [hraw, hVboost]
  have htarget :
      D * ((μ - ζ * ε ^ 2) * H - (1 + ζ) * B) ≤ D * (K + V) := by
    nlinarith only [hraw', hcoeffH, hpot]
  by_contra hnot
  have hlt :
      D * (K + V) <
        D * ((μ - ζ * ε ^ 2) * H - (1 + ζ) * B) :=
    mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hDpos
  exact (not_lt_of_ge htarget) hlt

/-- **Proposition 7.1.** -/
theorem general_bound (d : ℕ) (hd : 2 ≤ d) (hloop : LoopBound d) (htwo : TwoHoleBound d)
    (M₀ ζ : ℝ) (hM : 1 ≤ M₀) (hζ : 0 < ζ) (hζ' : ζ < 1) : ∃ ε₀ C₁ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧
    ∀ (ε : ℝ) (L : ℕ) [NeZero L] (μ σ : ℝ) (P : Tor d L → ℝ) (sg : Tor d L → Tor d L → ℝ)
      (f : Finset (Tor d L) → Cfg (Tor d L) → ℂ), 0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → 0 < μ → 0 < σ → μ + σ ≤ M₀ * ε ^ 2 →
      (∀ x, P x ≤ μ) → IsSignRule sg → (∀ X, Dummy X (f X)) →
      (μ - ζ * ε ^ 2) * holeSum sg f - (1 + ζ) * potBound d L σ P * ∑ X, sqn (f X) ≤
        kinSum sg f + ∑ Y : Finset (Tor d L), ∑ x, (μ - P x) * sqn (amp sg f Y x) := by
  have hd₁ : 1 ≤ d := by omega
  obtain ⟨Cₚ, hCₚ, hpoint⟩ := pointwise_bound d hd₁
  obtain ⟨Cᵣ, hCᵣ, hreduce⟩ := reduced_bound d hd₁ hloop htwo
  let A : ℝ := (6 * M₀ + 5) * (Cₚ + 1)
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hmin : 0 < min (1 / Cₚ) (ζ / A) :=
    lt_min (div_pos (by norm_num) hCₚ) (div_pos hζ hA)
  obtain ⟨δ, hδ, hδsmall⟩ := exists_between hmin
  have hδCₚ : δ < 1 / Cₚ :=
    lt_of_lt_of_le hδsmall (min_le_left _ _)
  have hδζ : δ < ζ / A :=
    lt_of_lt_of_le hδsmall (min_le_right _ _)
  have hsmall₀ : δ * A < ζ := (lt_div_iff₀ hA).mp hδζ
  have hsmall : (6 * M₀ + 5) * ((Cₚ + 1) * δ) ≤ ζ := by
    dsimp [A] at hsmall₀
    nlinarith only [hsmall₀]
  have ht₀ : 0 ≤ (Cₚ + 1) * δ := by positivity
  have ht₁ : (Cₚ + 1) * δ ≤ 1 := by
    have hc : 1 ≤ 6 * M₀ + 5 := by linarith
    have hm := mul_le_mul_of_nonneg_right hc ht₀
    linarith
  obtain ⟨Cₚ₁, Cₚ₂, hCₚ₁, hCₚ₂, hpoint⟩ :=
    hpoint δ M₀ hδ hδCₚ hM
  obtain ⟨ε₀, C₁, hε₀, hC₁, hscales⟩ :=
    general_choose_scales d hd Cᵣ Cₚ₁ Cₚ₂ δ hCᵣ hCₚ₁ hCₚ₂ hδ
  refine ⟨ε₀, C₁, hε₀, hC₁, ?_⟩
  intro ε L _ μ σ P sg f hε hε₀' hLL hμ hσ hμσ hP hsg hf
  obtain ⟨l, κ, w, β, hε₁, hpointL, hl, hL₁₆, hreduceL,
    hκ, hκ₁, hw, hw₁, hC₂ε, hweight, hC₂εl, hβ, hβ₀,
    hkinCoeff, hholeCoeff, hmarkedKin, hmarkedHole⟩ :=
    hscales ε L hε hε₀' hLL
  obtain ⟨v, hR, hS⟩ :=
    hreduce L l κ w sg f hl hreduceL hκ hκ₁ hw hw₁ hsg hf
  have hseparated (ω : Tor d L → Label (Tor d L))
      (Y : Finset (Tor d L)) :
      LineSeparated l (weakBond l v κ ω Y) := by
    intro a x i hi hx hy
    exact wall_separated l (by omega) (by omega) v x a i hi hx.1 hy.1
  have hlabel (ω : Tor d L → Label (Tor d L)) :=
    hpoint ε μ σ (w / 2) β l L P sg
      (fun X => ampl (cellIdx l v) X ω (f X))
      (bondPhase l v ω) (weakBond l v κ ω) (droppedBond l v κ ω)
      hε hε₁ hpointL (by omega) (by omega) hμ hσ hμσ hP hC₂ε
      (by positivity) (by linarith) hweight hC₂εl hβ
      hsg.1 hsg.2
      (fun a x => general_bondPhase_norm l v ω a x)
      (hseparated ω)
      (fun Y a x h => h.2.2 h.1)
  have havg :=
    general_integrate_pointwise l v κ w β δ Cₚ ε μ σ P sg f
      hd₁ hl hL₁₆ hκ hκ₁ hf hlabel
  have hK : 0 ≤ kinSum sg f := by
    unfold kinSum
    exact Finset.sum_nonneg fun Y _ =>
      Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun x _ => general_sqn_nonneg _
  have hH : 0 ≤ holeSum sg f := by
    unfold holeSum
    exact Finset.sum_nonneg fun Y _ =>
      Finset.sum_nonneg fun x _ => general_sqn_nonneg _
  have hN : 0 ≤ ∑ X, sqn (f X) :=
    Finset.sum_nonneg fun X _ => general_sqn_nonneg _
  have hB : 0 ≤ potBound d L σ P * ∑ X, sqn (f X) :=
    mul_nonneg (general_potBound_nonneg d L σ P hσ) hN
  have hV :
      0 ≤ ∑ Y : Finset (Tor d L), ∑ x, (μ - P x) * sqn (amp sg f Y x) :=
    Finset.sum_nonneg fun Y _ =>
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (sub_nonneg.mpr (hP x)) (general_sqn_nonneg _)
  have hR' :
      generalAveragedKinetic l v κ w sg f ≤
        (1 + δ) * kinSum sg f + δ * ε ^ 2 * holeSum sg f := by
    calc
      generalAveragedKinetic l v κ w sg f ≤
          kinSum sg f + Cᵣ * w / (l : ℝ) *
            ((κ ^ 2 + 1 / (l : ℝ) ^ d) * (l : ℝ) ^ 2 * kinSum sg f +
              holeSum sg f / (l : ℝ) ^ (2 * d)) := hR
      _ = kinSum sg f +
          (Cᵣ * w / (l : ℝ) *
            ((κ ^ 2 + 1 / (l : ℝ) ^ d) * (l : ℝ) ^ 2)) * kinSum sg f +
          (Cᵣ * w / (l : ℝ) / (l : ℝ) ^ (2 * d)) * holeSum sg f := by ring
      _ ≤ kinSum sg f + δ * kinSum sg f +
          (δ * ε ^ 2) * holeSum sg f := by
        exact add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hkinCoeff hK))
          (mul_le_mul_of_nonneg_right hholeCoeff hH)
      _ = (1 + δ) * kinSum sg f + δ * ε ^ 2 * holeSum sg f := by ring
  have hS' :
      β * generalAveragedMarked l v κ sg f ≤
        δ * kinSum sg f + δ * ε ^ 2 * holeSum sg f := by
    calc
      β * generalAveragedMarked l v κ sg f ≤
          β * (Cᵣ / κ ^ 4 *
            ((l : ℝ) ^ 2 * kinSum sg f +
              holeSum sg f / (l : ℝ) ^ (2 * d))) :=
        mul_le_mul_of_nonneg_left hS hβ₀
      _ = (β * (Cᵣ / κ ^ 4) * (l : ℝ) ^ 2) * kinSum sg f +
          (β * (Cᵣ / κ ^ 4) / (l : ℝ) ^ (2 * d)) * holeSum sg f := by ring
      _ ≤ δ * kinSum sg f + δ * ε ^ 2 * holeSum sg f :=
        add_le_add (mul_le_mul_of_nonneg_right hmarkedKin hK)
          (mul_le_mul_of_nonneg_right hmarkedHole hH)
  have henergy :
      generalAveragedKinetic l v κ w sg f +
          β * generalAveragedMarked l v κ sg f +
          (∑ Y : Finset (Tor d L), ∑ x, (μ - P x) * sqn (amp sg f Y x)) ≤
        (1 + 2 * δ) * kinSum sg f + 2 * δ * ε ^ 2 * holeSum sg f +
          (∑ Y : Finset (Tor d L), ∑ x, (μ - P x) * sqn (amp sg f Y x)) := by
    nlinarith only [hR', hS']
  have htotal :=
    le_trans havg
      (mul_le_mul_of_nonneg_left henergy
        (show 0 ≤ 1 + Cₚ * δ by positivity))
  have hμM : μ ≤ M₀ * ε ^ 2 := by linarith
  have hfinal :=
    general_absorb_errors Cₚ δ M₀ ζ ε μ (holeSum sg f)
      (potBound d L σ P * ∑ X, sqn (f X)) (kinSum sg f)
      (∑ Y : Finset (Tor d L), ∑ x, (μ - P x) * sqn (amp sg f Y x))
      hCₚ hδ hζ ht₁ hsmall hμ.le hμM hH hB hV
      (by nlinarith only [htotal])
  simpa only [mul_assoc] using hfinal

end HubbardDoping.Body
