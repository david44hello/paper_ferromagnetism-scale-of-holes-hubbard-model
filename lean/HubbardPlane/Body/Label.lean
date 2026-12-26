-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.OneBody
public import HubbardPlane.Body.Window

/-! # The lower bound for one label (Appendix A.7) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body
open scoped ComplexConjugate

private lemma conj_mul_self (u : ℂ) : starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext <;> simp <;> ring

private lemma norm_conj_sq (u : ℂ) : ‖starRingEnd ℂ u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp

private lemma dirVec_sq2 (z : Dir) : ∑ i : Fin 2, ‖dirVec z i‖ ^ 2 = 1 := by
  unfold dirVec
  by_cases hz : z = 0
  · rw [if_pos hz, Fin.sum_univ_two]
    simp
  · rw [if_neg hz]
    have hnorm : ‖z‖ ^ 2 = ∑ i : Fin 2, ‖z i‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hreal : ∀ r : ℝ, ‖(r : ℂ)‖ ^ 2 = r ^ 2 := fun r => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    calc
      _ = ∑ i : Fin 2, (‖z‖⁻¹) ^ 2 * ‖z i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, mul_pow, hreal]
      _ = (‖z‖⁻¹) ^ 2 * ∑ i : Fin 2, ‖z i‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (‖z‖⁻¹) ^ 2 * ‖z‖ ^ 2 := by rw [hnorm]
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hnz, one_pow]

private lemma cbar_unit {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (x : T2 L) :
    ip (cbar l v ω x) (cbar l v ω x) = 1 := by
  unfold ip
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  have h1 : ∀ i : Fin 2, starRingEnd ℂ (cbar l v ω x i) * cbar l v ω x i =
      ((‖dirVec (ω (cellIdx l v x)).1 i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [conj_mul_self]
    unfold cbar
    rw [norm_conj_sq]
  simp_rw [h1]
  rw [Fin.sum_univ_two, ← Complex.ofReal_add]
  have h2 := dirVec_sq2 (ω (cellIdx l v x)).1
  simp only [sq2, Fin.sum_univ_two] at h2
  rw [h2, Complex.ofReal_one]

private lemma sq2_cbar {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (x : T2 L) :
    sq2 (cbar l v ω x) = 1 := by
  have h := cbar_unit l v ω x
  have e : ip (cbar l v ω x) (cbar l v ω x) = ((sq2 (cbar l v ω x) : ℝ) : ℂ) := by
    simp only [ip, sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast
    ring
  rw [e] at h
  exact_mod_cast h

private lemma sq2_smul (c : ℂ) (u : Fin 2 → ℂ) : sq2 (fun i => u i * c) = sq2 u * ‖c‖ ^ 2 := by
  simp only [sq2, norm_mul, mul_pow, Finset.sum_mul]

private lemma jumpSum_nonneg {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) (N : T2 L → T2 L → ℂ) :
    0 ≤ jumpSum κ l v Y ω g N := by
  unfold jumpSum
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
  split_ifs <;> positivity

private lemma weakSum_nonneg {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) :
    0 ≤ weakSum κ l v Y ω g := by
  unfold weakSum
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
  split_ifs <;> positivity

private lemma markSum_nonneg {L : ℕ} [NeZero L] (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) :
    0 ≤ markSum b κ l v Y ω g := by
  unfold markSum
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs <;> positivity

private lemma rawSize_nonneg {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) :
    0 ≤ rawSize l v Y ω N := by
  unfold rawSize
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun k _ => ?_
  split_ifs <;> positivity

private lemma rawFree_nonneg {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) :
    0 ≤ rawFree l v Y ω N := by
  unfold rawFree
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun k _ => ?_
  split_ifs <;> positivity

private lemma rawWeak_nonneg {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) :
    0 ≤ rawWeak κ l v Y ω N := by
  unfold rawWeak
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun e _ => ?_
  split_ifs <;> positivity

/-- The choice of the scale `s₀`. -/
private lemma choose_scale (n₀ : ℕ) {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ) (h : Real.sqrt μ * 2 ^ n₀ ≤ η) : ∃ s₀ : ℕ, 1 ≤ s₀ ∧
    η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) ∧ Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η := by
  have hq : 0 < Real.sqrt μ * 2 ^ n₀ := by positivity
  set q := Real.sqrt μ * 2 ^ n₀ with hqdef
  have h1 : 1 ≤ η / q := (one_le_div hq).2 h
  have hs : 1 ≤ ⌊η / q⌋₊ := Nat.le_floor (by simpa using h1)
  have h2 : ((⌊η / q⌋₊ : ℕ) : ℝ) ≤ η / q := Nat.floor_le (by positivity)
  have h3 : η / q < (⌊η / q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs' : (1 : ℝ) ≤ (⌊η / q⌋₊ : ℝ) := by exact_mod_cast hs
  have e : ∀ t : ℝ, Real.sqrt μ * (2 ^ n₀ * t) = q * t := fun t => by rw [hqdef]; ring
  refine ⟨⌊η / q⌋₊, hs, ?_, ?_⟩
  · rw [e]
    have h4 : η < q * ((⌊η / q⌋₊ : ℝ) + 1) := by
      rw [div_lt_iff₀ hq] at h3
      linarith
    nlinarith
  · rw [e]
    rw [le_div_iff₀ hq] at h2
    linarith

private lemma final_arith {K C δ ε μ M₀ A B R Ns S SΩ Tc G Q Q' Q₀ DT D₁ D : ℝ}
    (hK : 1 ≤ K) (hC : C = 100 * K) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hμ : 0 < μ) (hμM : μ ≤ M₀ * ε ^ 2)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hNs : 0 ≤ Ns) (hS : 0 ≤ S) (hT : 0 ≤ Tc) (hG : 0 ≤ G)
    (hD₁ : (1 + δ) * D₁ ≤ D)
    (hsplit : S = SΩ + Tc)
    (h1 : μ * SΩ - (1 + 3 * δ) * G ≤ Q' + 3 * δ * ε ^ 2 * S)
    (h2 : Q' ≤ (1 + δ) * Q + DT * Tc)
    (h3 : Q ≤ (1 + K * δ) * B + K * δ * (R + ε ^ 2 * S) + D₁ * Ns)
    (hDT : DT ≤ 8 * (1 + 1 / δ) * A * ε ^ 2)
    (hQ₀ : Q₀ = 8 * (1 + 1 / δ) * A + M₀) :
    μ * (1 - C * δ) * S - C * δ * ε ^ 2 * S - Q₀ * ε ^ 2 * Tc - (1 + C * δ) * G ≤
      (1 + C * δ) * B + C * δ * R + D * Ns := by
  have hK0 : 0 < K := by linarith
  have k1 : 0 ≤ K * δ * (1 - δ) := mul_nonneg (mul_nonneg hK0.le hδ.le) (by linarith)
  have k2 : 0 ≤ δ * (K - 1) := mul_nonneg hδ.le (by linarith)
  have k3 : 0 ≤ K * δ := mul_nonneg hK0.le hδ.le
  have a1 : μ * Tc ≤ M₀ * ε ^ 2 * Tc := mul_le_mul_of_nonneg_right hμM hT
  have a2 : DT * Tc ≤ 8 * (1 + 1 / δ) * A * ε ^ 2 * Tc := mul_le_mul_of_nonneg_right hDT hT
  have a3 : (1 + δ) * Q ≤ (1 + δ) * ((1 + K * δ) * B + K * δ * (R + ε ^ 2 * S) + D₁ * Ns) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have a4 : 0 ≤ μ * (C * δ) * S := by rw [hC]; positivity
  have a5 : (1 + δ) * (1 + K * δ) ≤ 1 + C * δ := by rw [hC]; linarith
  have a6 : (1 + δ) * (1 + K * δ) * B ≤ (1 + C * δ) * B := mul_le_mul_of_nonneg_right a5 hB
  have a7 : (1 + 3 * δ) * G ≤ (1 + C * δ) * G := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hG
  have a8 : ((1 + δ) * (K * δ) + 3 * δ) * (ε ^ 2 * S) ≤ C * δ * (ε ^ 2 * S) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by positivity)
  have a9 : (1 + δ) * (K * δ) * R ≤ C * δ * R :=
    mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hR
  have a10 : (1 + δ) * D₁ * Ns ≤ D * Ns := mul_le_mul_of_nonneg_right hD₁ hNs
  have e : Q₀ * ε ^ 2 * Tc = 8 * (1 + 1 / δ) * A * ε ^ 2 * Tc + M₀ * ε ^ 2 * Tc := by rw [hQ₀]; ring
  rw [e]
  have e2 : μ * S = μ * SΩ + μ * Tc := by rw [hsplit]; ring
  have e3 : (1 + δ) * ((1 + K * δ) * B + K * δ * (R + ε ^ 2 * S) + D₁ * Ns) + 3 * δ * ε ^ 2 * S =
      (1 + δ) * (1 + K * δ) * B + (1 + δ) * (K * δ) * R +
        ((1 + δ) * (K * δ) + 3 * δ) * (ε ^ 2 * S) + (1 + δ) * D₁ * Ns := by ring
  have e4 : μ * (1 - C * δ) * S = μ * S - μ * (C * δ) * S := by ring
  have e5 : C * δ * ε ^ 2 * S = C * δ * (ε ^ 2 * S) := by ring
  linarith

open Classical in
/-- The lower bound for one label `ω`. `F` is the amplitude for this label, as an antisymmetric function of the positions of the holes, and
`N Y I` stands for the uncertainty of the cell `I`. The smallest scale `s₀` is of the order `1 / ε`. -/
theorem label_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ M₀ : ℝ, 0 < δ → δ < 1 / C → 1 ≤ M₀ → ∃ (b : ℕ) (D Q₀ c ε₁ : ℝ), 1 ≤ b ∧ 1 ≤ D ∧ 0 < Q₀ ∧ 0 < c ∧
    0 < ε₁ ∧ ∀ (ε μ : ℝ) (L : ℕ) [NeZero L], 0 < ε → ε ≤ ε₁ → D / ε ≤ L → δ * ε ^ 2 ≤ μ → μ ≤ M₀ * ε ^ 2 →
    ∃ s₀ : ℕ, c / ε ≤ s₀ ∧ 1 ≤ s₀ ∧
    ∀ (κ w β₁ : ℝ) (l : ℕ) (v : T2 L) (Ω : Finset (T2 L)) (sg : T2 L → T2 L → ℝ) (F : Finset (T2 L) → ℂ) (ω : T2 L → Label (T2 L))
      (N : Finset (T2 L) → T2 L → T2 L → ℂ),
      0 < κ → κ ≤ δ ^ 2 → D ≤ l → D * l ≤ L → (l : ℝ) / δ ^ 4 ≤ s₀ → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ → IsSignRule sg →
      (∀ Y x, Flipped l v ω x → amp sg F Y x = 0) → (∀ Y I x, Flipped l v ω x → N Y I x = 0) →
      μ * (1 - C * δ) * ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 - C * δ * ε ^ 2 * ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 -
          Q₀ * ε ^ 2 * ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg F Y x‖ ^ 2 - (1 + C * δ) * L12 * μ ^ 2 * Ω.card * ∑ X, ‖F X‖ ^ 2 ≤
        (1 + C * δ) * ∑ Y, (freeE l v ω (amp sg F Y) - (1 - δ) * kap0 * dipE b l v Y ω (amp sg F Y) +
            alpha0 * jumpSum κ l v Y ω (amp sg F Y) (N Y)) +
          C * δ * ∑ Y, (w * weakSum κ l v Y ω (amp sg F Y) + β₁ * markSum b κ l v Y ω (amp sg F Y)) +
          D * ∑ Y, (rawSize l v Y ω (N Y) / ((s₀ : ℝ) * l) + rawFree l v Y ω (N Y) + rawWeak κ l v Y ω (N Y) / l) := by
  obtain ⟨K, hK, hone⟩ := one_body
  refine ⟨100 * K, by linarith, ?_⟩
  intro δ M₀ hδ hδC hM₀
  have hK0 : 0 < K := by linarith
  have hM0 : 0 < M₀ := by linarith
  have hδK : δ < 1 / K := hδC.trans_le (one_div_le_one_div_of_le hK0 (by linarith))
  have hδ8 : δ < 1 / 8 := hδC.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨n₀, hn₀, hone⟩ := hone δ hδ hδK
  obtain ⟨η₀, hη₀, htr⟩ := trace_step n₀ hn₀ δ δ M₀ hδ hδ8 hδ hδ1 hM₀
  obtain ⟨η, hη, hηη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ 1 :=
    ⟨min η₀ 1, lt_min hη₀ one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨εT, CT, hεT, hCT, htr⟩ := htr η hη hηη
  have hp1 : (1 : ℝ) ≤ (2 ^ n₀) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * (2 ^ n₀) ^ 2 * M₀ / η ^ 2 := ⟨_, rfl⟩
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
  have hAM : 1 ≤ (2 ^ n₀) ^ 2 * M₀ := one_le_mul_of_one_le_of_one_le hp1 hM₀
  have hA1 : 1 ≤ A := by
    rw [hA, le_div_iff₀ (by positivity)]
    nlinarith
  have hA0 : 0 < A := by linarith
  obtain ⟨b, D₁, hb, hD₁, hone⟩ := hone A hA1
  have hD₁0 : 0 < D₁ := by linarith
  have hsM : 0 < Real.sqrt M₀ := Real.sqrt_pos.2 hM0
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hq : 0 < η / (Real.sqrt M₀ * 2 ^ n₀) := by positivity
  refine ⟨b, 2 * D₁ + CT + 8 * η / Real.sqrt δ, 8 * (1 + 1 / δ) * A + M₀, η / (2 * Real.sqrt M₀ * 2 ^ n₀),
    min (min εT (1 / D₁)) (η / (Real.sqrt M₀ * 2 ^ n₀)), hb,
    (by have h8 : 0 < 8 * η / Real.sqrt δ := (by positivity)
        linarith),
    by positivity, by positivity, lt_min (lt_min hεT (by positivity)) hq, ?_⟩
  intro ε μ L _ hε hεε hL hμ hμM
  have hεT' : ε ≤ εT := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεD : ε ≤ 1 / D₁ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεη : ε * (Real.sqrt M₀ * 2 ^ n₀) ≤ η := (le_div_iff₀ (by positivity)).1 (hεε.trans (min_le_right _ _))
  have hD₁ε2 : D₁ * ε ^ 2 ≤ 1 := by
    have h1 : D₁ * ε ≤ 1 := by
      rw [le_div_iff₀ hD₁0] at hεD
      linarith
    have h2 : ε ≤ 1 := hεD.trans ((div_le_one hD₁0).2 hD₁)
    calc
      D₁ * ε ^ 2 = (D₁ * ε) * ε := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 hε.le zero_le_one
      _ = 1 := one_mul 1
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ0
  have hsμ1 : Real.sqrt μ ≤ Real.sqrt M₀ * ε := by
    refine (Real.sqrt_le_sqrt hμM).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hM0.le, Real.sqrt_sq hε.le]
  have hsμ2 : Real.sqrt δ * ε ≤ Real.sqrt μ := by
    refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hμ)
    rw [Real.sqrt_mul hδ.le, Real.sqrt_sq hε.le]
  obtain ⟨s₀, hs₀, hs1, hs2⟩ := choose_scale n₀ hη hμ0 (by
    have : Real.sqrt μ * 2 ^ n₀ ≤ Real.sqrt M₀ * ε * 2 ^ n₀ := mul_le_mul_of_nonneg_right hsμ1 (by positivity)
    linarith)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs₀
  have hcε : η / (2 * Real.sqrt M₀ * 2 ^ n₀) / ε ≤ (s₀ : ℝ) := by
    have h1 : η / 2 ≤ Real.sqrt M₀ * ε * (2 ^ n₀ * (s₀ : ℝ)) :=
      hs1.trans (mul_le_mul_of_nonneg_right hsμ1 (by positivity))
    rw [div_div, div_le_iff₀ (by positivity)]
    have h2 : (s₀ : ℝ) * (2 * Real.sqrt M₀ * 2 ^ n₀ * ε) = 2 * (Real.sqrt M₀ * ε * (2 ^ n₀ * (s₀ : ℝ))) := by ring
    linarith
  have hL1 : CT / ε ≤ (L : ℝ) := by
    have h1 : CT ≤ 2 * D₁ + CT + 8 * η / Real.sqrt δ := by
      have : 0 < 8 * η / Real.sqrt δ := by positivity
      linarith
    exact (div_le_div_of_nonneg_right h1 hε.le).trans hL
  have hL3 : 2 ^ (n₀ + 3) * s₀ ≤ L := by
    have h1 : (2 : ℝ) ^ (n₀ + 3) * s₀ ≤ 8 * η / (Real.sqrt δ * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : Real.sqrt δ * ε * (2 ^ n₀ * (s₀ : ℝ)) ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right hsμ2 (by positivity)
      have h3 : (2 : ℝ) ^ (n₀ + 3) * (s₀ : ℝ) * (Real.sqrt δ * ε) =
          8 * (Real.sqrt δ * ε * (2 ^ n₀ * (s₀ : ℝ))) := by
        rw [pow_add]
        ring
      linarith
    have h4 : 8 * η / (Real.sqrt δ * ε) ≤ (L : ℝ) := by
      rw [← div_div]
      have h5 : 8 * η / Real.sqrt δ ≤ 2 * D₁ + CT + 8 * η / Real.sqrt δ := by linarith
      exact (div_le_div_of_nonneg_right h5 hε.le).trans hL
    exact_mod_cast h1.trans h4
  have hL2 : 2 ^ (n₀ + 2) * s₀ ≤ L :=
    (Nat.mul_le_mul_right s₀ (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hL3
  have hsA : 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 := by
    have h1 : (η / 2) ^ 2 ≤ (Real.sqrt μ * (2 ^ n₀ * s₀)) ^ 2 := pow_le_pow_left₀ (by positivity) hs1 2
    have h2 : (Real.sqrt μ * (2 ^ n₀ * s₀)) ^ 2 = μ * ((2 ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hμ0.le, mul_pow]
    have h3 : μ * ((2 ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) ≤ M₀ * ε ^ 2 * ((2 ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hμM (by positivity)
    rw [div_le_iff₀ (by positivity), hA]
    have h4 : 4 * (2 ^ n₀) ^ 2 * M₀ / η ^ 2 * ε ^ 2 * (s₀ : ℝ) ^ 2 =
        4 * (M₀ * ε ^ 2 * ((2 ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2)) / η ^ 2 := by ring
    rw [h4, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨s₀, hcε, hs₀, ?_⟩
  intro κ w β₁ l v Ω sg F ω N hκ hκδ hl hlL hlδ hwl hw hβ₁ hβ₁s hsg hflip hNflip
  have hD₁D : D₁ ≤ 2 * D₁ + CT + 8 * η / Real.sqrt δ := by
    have : 0 < 8 * η / Real.sqrt δ := by positivity
    linarith
  have hl1 : D₁ ≤ (l : ℝ) := hD₁D.trans hl
  have hlL1 : D₁ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right hD₁D (Nat.cast_nonneg l)).trans hlL
  have hY := fun Y : Finset (T2 L) =>
    hone ε κ w β₁ s₀ l L v Y ω (amp sg F Y) (N Y) hε hD₁ε2 hs₀ hsA hL3 hκ hκδ hl1 hlL1 hlδ hwl hw hβ₁ hβ₁s
      (hflip Y) (hNflip Y)
  have hT := htr ε μ s₀ L Ω sg F (cbar l v ω) hε hεT' hL1 hμ0 hμM hs₀ hs1 hs2 hL2 hsg (cbar_unit l v ω)
  have hcut : ∀ Y : Finset (T2 L), torQbar δ n₀ s₀ (cbar l v ω)
        (fun x => if x ∈ Ω then fun i => cbar l v ω x i * amp sg F Y x else 0) ≤
      (1 + δ) * torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * amp sg F Y x) +
        (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) * ∑ x ∈ Ωᶜ, ‖amp sg F Y x‖ ^ 2 := by
    intro Y
    have h1 := torQbar_add_le δ n₀ s₀ hn₀ hs₀ (cbar l v ω) (fun x i => cbar l v ω x i * amp sg F Y x)
      (fun x => if x ∈ Ω then 0 else fun i => cbar l v ω x i * (-amp sg F Y x)) (cbar_unit l v ω) hδ
    have h2 : (fun x => (fun i => cbar l v ω x i * amp sg F Y x) +
        (if x ∈ Ω then 0 else fun i => cbar l v ω x i * (-amp sg F Y x))) =
        fun x => if x ∈ Ω then fun i => cbar l v ω x i * amp sg F Y x else 0 := by
      funext x i
      by_cases hx : x ∈ Ω <;> simp [hx]
    have h3 : ∑ x, sq2 (if x ∈ Ω then 0 else fun i => cbar l v ω x i * (-amp sg F Y x)) =
        ∑ x ∈ Ωᶜ, ‖amp sg F Y x‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Ω)]
      have e1 : ∑ x ∈ Finset.univ.filter (fun x => x ∈ Ω),
          sq2 (if x ∈ Ω then 0 else fun i => cbar l v ω x i * (-amp sg F Y x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp [(Finset.mem_filter.1 hx).2, sq2]
      rw [e1, zero_add]
      refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
      have hx' : x ∉ Ω := by simpa using hx
      rw [if_neg hx', sq2_smul, sq2_cbar, norm_neg, one_mul]
    rw [h2, h3] at h1
    exact h1
  have hQ' := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (T2 L)))) fun Y _ => hcut Y
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hQ'
  have hR_split :
      ∑ Y : Finset (T2 L), (w * weakSum κ l v Y ω (amp sg F Y) + β₁ * markSum b κ l v Y ω (amp sg F Y) +
          ε ^ 2 * ∑ x, ‖amp sg F Y x‖ ^ 2) =
        (∑ Y, (w * weakSum κ l v Y ω (amp sg F Y) + β₁ * markSum b κ l v Y ω (amp sg F Y))) +
          ε ^ 2 * ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hQ : ∑ Y : Finset (T2 L), torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * amp sg F Y x) ≤
      (1 + K * δ) * ∑ Y, (freeE l v ω (amp sg F Y) - (1 - δ) * kap0 * dipE b l v Y ω (amp sg F Y) +
          alpha0 * jumpSum κ l v Y ω (amp sg F Y) (N Y)) +
        K * δ * ((∑ Y, (w * weakSum κ l v Y ω (amp sg F Y) + β₁ * markSum b κ l v Y ω (amp sg F Y))) +
          ε ^ 2 * ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2) +
        D₁ * ∑ Y, (rawSize l v Y ω (N Y) / ((s₀ : ℝ) * l) + rawFree l v Y ω (N Y) +
          rawWeak κ l v Y ω (N Y) / l) := by
    refine (Finset.sum_le_sum fun Y _ => (hY Y).2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hR_split]
  have hsplit : ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 =
      ∑ Y, ∑ x ∈ Ω, ‖amp sg F Y x‖ ^ 2 + ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg F Y x‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun Y _ => (Finset.sum_add_sum_compl Ω _).symm
  have hG : 0 ≤ L12 * μ ^ 2 * Ω.card * ∑ X, ‖F X‖ ^ 2 := by
    unfold L12
    positivity
  have hα0 : 0 ≤ alpha0 := by norm_num [alpha0]
  have hB : 0 ≤ ∑ Y, (freeE l v ω (amp sg F Y) - (1 - δ) * kap0 * dipE b l v Y ω (amp sg F Y) +
      alpha0 * jumpSum κ l v Y ω (amp sg F Y) (N Y)) := by
    refine Finset.sum_nonneg fun Y _ => add_nonneg ?_ (mul_nonneg hα0 (jumpSum_nonneg _ _ _ _ _ _ _))
    have h1 := (hY Y).1
    have h2 := freeE_nonneg l v ω (amp sg F Y)
    have h3 : 0 ≤ δ / 4 * freeE l v ω (amp sg F Y) := mul_nonneg (by positivity) h2
    linarith
  have hR : 0 ≤ ∑ Y, (w * weakSum κ l v Y ω (amp sg F Y) + β₁ * markSum b κ l v Y ω (amp sg F Y)) :=
    Finset.sum_nonneg fun Y _ => add_nonneg
      (mul_nonneg hw.le (weakSum_nonneg _ _ _ _ _ _))
      (mul_nonneg hβ₁.le (markSum_nonneg _ _ _ _ _ _ _))
  have hNs : 0 ≤ ∑ Y, (rawSize l v Y ω (N Y) / ((s₀ : ℝ) * l) + rawFree l v Y ω (N Y) +
      rawWeak κ l v Y ω (N Y) / l) :=
    Finset.sum_nonneg fun Y _ => add_nonneg
      (add_nonneg (div_nonneg (rawSize_nonneg _ _ _ _ _) (by positivity)) (rawFree_nonneg _ _ _ _ _))
      (div_nonneg (rawWeak_nonneg _ _ _ _ _ _) (by positivity))
  have hS : 0 ≤ ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 :=
    Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hTc : 0 ≤ ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg F Y x‖ ^ 2 :=
    Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hD₁_mul : (1 + δ) * D₁ ≤ 2 * D₁ + CT + 8 * η / Real.sqrt δ := by
    have h1 : (1 + δ) * D₁ ≤ 2 * D₁ := mul_le_mul_of_nonneg_right (by linarith) hD₁0.le
    have h2 : 0 < 8 * η / Real.sqrt δ := by positivity
    linarith
  have h1 : μ * ∑ Y, ∑ x ∈ Ω, ‖amp sg F Y x‖ ^ 2 - (1 + 3 * δ) * (L12 * μ ^ 2 * Ω.card * ∑ X, ‖F X‖ ^ 2) ≤
      (∑ Y, torQbar δ n₀ s₀ (cbar l v ω) (fun x => if x ∈ Ω then fun i => cbar l v ω x i * amp sg F Y x else 0)) +
        3 * δ * ε ^ 2 * ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 := by
    have e : (1 + 3 * δ) * (L12 * μ ^ 2 * Ω.card * ∑ X, ‖F X‖ ^ 2) =
        (1 + 3 * δ) * L12 * μ ^ 2 * Ω.card * ∑ X, ‖F X‖ ^ 2 := by ring
    linarith [hT]
  have hDT : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) ≤ 8 * (1 + 1 / δ) * A * ε ^ 2 := by
    have h1 : 8 / (s₀ : ℝ) ^ 2 ≤ 8 * (A * ε ^ 2) := by
      rw [show 8 / (s₀ : ℝ) ^ 2 = 8 * (1 / (s₀ : ℝ) ^ 2) by ring]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + 1 / δ)
    have h3 : (1 + 1 / δ) * (8 * (A * ε ^ 2)) = 8 * (1 + 1 / δ) * A * ε ^ 2 := by ring
    linarith
  have hfin := final_arith (C := 100 * K) (A := A) (M₀ := M₀) (D₁ := D₁)
    (D := 2 * D₁ + CT + 8 * η / Real.sqrt δ)
    hK rfl hδ hδ1 hμ0 hμM hB hR hNs hS hTc hG hD₁_mul hsplit h1 hQ' hQ hDT rfl
  have eG : (1 + 100 * K * δ) * (L12 * μ ^ 2 * Ω.card * ∑ X, ‖F X‖ ^ 2) =
      (1 + 100 * K * δ) * L12 * μ ^ 2 * Ω.card * ∑ X, ‖F X‖ ^ 2 := by ring
  linarith [hfin]

end HubbardPlane
