-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Body.OneBody
public import HubbardTexture.Body.Window

/-! # The energy for one label (Appendix A, Steps 1 to 4) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body

private lemma torQbar_add_le {L : ℕ} [NeZero L] (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ F R : T3 L → Fin 2 → ℂ)
    (hχ : ∀ x, ip (χ x) (χ x) = 1) {δ : ℝ} (hδ : 0 < δ) :
    torQbar n₀ s₀ χ (fun x => F x + R x) ≤
      (1 + δ) * torQbar n₀ s₀ χ F + 3 * ((1 + 1 / δ) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x)) := by
  unfold torQbar
  refine (Finset.sum_le_sum fun a _ => avg_add_le n₀ s₀ hn hs χ F R hχ a hδ).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma sq2_cbar {L : ℕ} [NeZero L] (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (x : T3 L) :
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

private lemma final_arith {K C δ ε μ M₀ A B N NΩ Tc G Q Q' Q₀ D : ℝ} (hK : 1 ≤ K) (hC : C = 8 * K) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hμ : 0 < μ) (hμM : μ ≤ M₀ * ε ^ 2) (hB : 0 ≤ B) (hN : 0 ≤ N) (hT : 0 ≤ Tc) (hG : 0 ≤ G) (hsplit : N = NΩ + Tc)
    (h1 : μ * NΩ - (1 + 3 * δ) * G ≤ Q' + 3 * δ * ε ^ 2 * N) (h2 : Q' ≤ (1 + δ) * Q + D * Tc)
    (h3 : Q ≤ (1 + K * δ) * B + K * δ * ε ^ 2 * N) (hD : D ≤ 12 * (1 + 1 / δ) * A * ε ^ 2)
    (hQ₀ : Q₀ = 12 * (1 + 1 / δ) * A + M₀) :
    μ * (1 - C * δ) * N - C * δ * ε ^ 2 * N - Q₀ * ε ^ 2 * Tc - (1 + C * δ) * G ≤ (1 + C * δ) * B := by
  have hKδ : 0 ≤ K * δ := by positivity
  have a1 : μ * Tc ≤ M₀ * ε ^ 2 * Tc := mul_le_mul_of_nonneg_right hμM hT
  have a2 : D * Tc ≤ 12 * (1 + 1 / δ) * A * ε ^ 2 * Tc := mul_le_mul_of_nonneg_right hD hT
  have a3 : (1 + δ) * Q ≤ (1 + δ) * ((1 + K * δ) * B + K * δ * ε ^ 2 * N) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have a4 : 0 ≤ μ * (C * δ) * N := by rw [hC]; positivity
  have a5 : (1 + δ) * (1 + K * δ) ≤ 1 + C * δ := by rw [hC]; nlinarith
  have a6 : (1 + δ) * (1 + K * δ) * B ≤ (1 + C * δ) * B := mul_le_mul_of_nonneg_right a5 hB
  have a7 : (1 + 3 * δ) * G ≤ (1 + C * δ) * G := mul_le_mul_of_nonneg_right (by rw [hC]; nlinarith) hG
  have a8 : ((1 + δ) * (K * δ) + 3 * δ) * (ε ^ 2 * N) ≤ C * δ * (ε ^ 2 * N) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; nlinarith) (by positivity)
  have e : Q₀ * ε ^ 2 * Tc = 12 * (1 + 1 / δ) * A * ε ^ 2 * Tc + M₀ * ε ^ 2 * Tc := by rw [hQ₀]; ring
  rw [e]
  have e2 : μ * N = μ * NΩ + μ * Tc := by rw [hsplit]; ring
  nlinarith

open Classical in
/-- The lower bound for one label `ω`. `F` is the amplitude for this label, as an antisymmetric function of the positions of
the holes, and `β_Y(x) = amp sg F Y x`. The bracket on the right is that of equation (A.8), before the replacement of `β` by
`M β`. The constant `Cw` for the weak bonds does not depend on `κ`. The bracket: the free energy without the energy of the dipoles, the weak bonds, the marked sites and the potential. -/
theorem label_bound : ∃ C : ℝ, 0 < C ∧ ∀ δ M₀ : ℝ, 0 < δ → δ < 1 / C → 1 ≤ M₀ → ∃ (b : ℕ) (Cw : ℝ), 1 ≤ b ∧ 0 < Cw ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε₀ C₁ C₂ Q₀ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < Q₀ ∧
    ∀ (ε μ w β₁ : ℝ) (l L : ℕ) [NeZero L] (v : T3 L) (Ω : Finset (T3 L)) (sg : T3 L → T3 L → ℝ)
      (F : Finset (T3 L) → ℂ) (ω : T3 L → Label (T3 L)),
      0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → C₂ ≤ l → C₂ * l ≤ L → δ * ε ^ 2 ≤ μ → μ ≤ M₀ * ε ^ 2 → 0 < w → w ≤ 1 → Cw ≤ w * l →
      C₂ * ε * l ≤ 1 → C₂ * ε ≤ β₁ → IsSignRule sg →
      (∀ Y x, Flipped l v ω x → amp sg F Y x = 0) →
      μ * (1 - C * δ) * ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 - C * δ * ε ^ 2 * ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 -
          Q₀ * ε ^ 2 * ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg F Y x‖ ^ 2 -
          (1 + C * δ) * L13 * μ ^ (5 / 2 : ℝ) * Ω.card * ∑ X, ‖F X‖ ^ 2 ≤
        (1 + C * δ) * ∑ Y, (freeE l v ω (amp sg F Y) - (1 - δ) * kap0 * dipE b l v Y ω (amp sg F Y) +
          w * (∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖amp sg F Y (x + ee a) - bondPhase l v ω a x * amp sg F Y x‖ ^ 2 else 0) +
          β₁ * (∑ x, if Marked b κ l v Y ω x then ‖amp sg F Y x‖ ^ 2 else 0) +
          alpha3 * ∑ a, ∑ x, potV κ l v Y ω a x * ‖amp sg F Y x‖ ^ 2) := by
  obtain ⟨K, hK, hone⟩ := one_body
  refine ⟨8 * K, by linarith, ?_⟩
  intro δ M₀ hδ hδC hM₀
  have hK0 : 0 < K := by linarith
  have hδK : δ < 1 / K := hδC.trans_le (one_div_le_one_div_of_le hK0 (by linarith))
  have hδ1 : δ ≤ 1 := by
    have : 1 / K ≤ 1 := (div_le_one hK0).2 hK
    linarith
  obtain ⟨n₀, hn₀, hone⟩ := hone δ hδ hδK
  obtain ⟨η₀, hη₀, htr⟩ := trace_step n₀ hn₀ δ M₀ hδ hδ1 hM₀
  obtain ⟨η, hη, hηη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ 1 :=
    ⟨min η₀ 1, lt_min hη₀ one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨εT, CT, hεT, hCT, htr⟩ := htr η hη hηη
  have hp1 : (1 : ℝ) ≤ (2 ^ n₀) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * (2 ^ n₀) ^ 2 * M₀ / η ^ 2 := ⟨_, rfl⟩
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
  have hA1 : 1 ≤ A := by
    rw [hA, le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨b, Cw, hb, hCw, κ₀, hκ₀, hone⟩ := hone A hA1
  refine ⟨b, Cw, hb, hCw, κ₀, hκ₀, ?_⟩
  intro κ hκ hκκ
  obtain ⟨ε₁, C₂, hε₁, hC₂, hone⟩ := hone κ hκ hκκ
  have hM0 : 0 < M₀ := by linarith
  have hsM : 0 < Real.sqrt M₀ := Real.sqrt_pos.2 hM0
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hq : 0 < η / (Real.sqrt M₀ * 2 ^ n₀) := by positivity
  refine ⟨min (min εT ε₁) (η / (Real.sqrt M₀ * 2 ^ n₀)), CT + 4 * η / Real.sqrt δ, C₂, 12 * (1 + 1 / δ) * A + M₀,
    lt_min (lt_min hεT hε₁) hq, by positivity, hC₂, by positivity, ?_⟩
  intro ε μ w β₁ l L _ v Ω sg F ω hε hεε hL hl hlL hμ hμM hw hw1 hwl hεl hεβ hsg hflip
  have hε1 : ε ≤ εT := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε * (Real.sqrt M₀ * 2 ^ n₀) ≤ η := (le_div_iff₀ (by positivity)).1 (hεε.trans (min_le_right _ _))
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
  have hLε : (CT + 4 * η / Real.sqrt δ) / ε = CT / ε + 4 * η / (Real.sqrt δ * ε) := by
    field_simp
  have hL1 : CT / ε ≤ L := by
    refine le_trans ?_ hL
    rw [hLε]
    have : 0 ≤ 4 * η / (Real.sqrt δ * ε) := by positivity
    linarith
  have hL2 : 2 ^ (n₀ + 2) * s₀ ≤ L := by
    have h1 : (2 : ℝ) ^ (n₀ + 2) * s₀ ≤ 4 * η / (Real.sqrt δ * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : Real.sqrt δ * ε * (2 ^ n₀ * s₀) ≤ Real.sqrt μ * (2 ^ n₀ * s₀) :=
        mul_le_mul_of_nonneg_right hsμ2 (by positivity)
      have h3 : (2 : ℝ) ^ (n₀ + 2) = 4 * 2 ^ n₀ := by rw [pow_add]; ring
      rw [h3]
      linarith
    have h4 : (2 : ℝ) ^ (n₀ + 2) * s₀ ≤ L := by
      refine h1.trans (le_trans ?_ hL)
      rw [hLε]
      have : 0 ≤ CT / ε := by positivity
      linarith
    exact_mod_cast h4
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
  have hY := fun Y : Finset (T3 L) => hone ε w β₁ s₀ l L v Y ω (amp sg F Y) hε hε2 hs₀ hsA hL2 hl hlL hw hw1 hwl hεl hεβ (hflip Y)
  have hT := htr ε μ s₀ L Ω sg F (cbar l v ω) hε hε1 hL1 hμ0 hμM hs₀ hs1 hs2 hL2 hsg (cbar_unit l v ω)
  have hcut : ∀ Y : Finset (T3 L), torQbar n₀ s₀ (cbar l v ω)
        (fun x => if x ∈ Ω then fun i => cbar l v ω x i * amp sg F Y x else 0) ≤
      (1 + δ) * torQbar n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * amp sg F Y x) +
        3 * ((1 + 1 / δ) * (4 / (s₀ : ℝ) ^ 2)) * ∑ x ∈ Ωᶜ, ‖amp sg F Y x‖ ^ 2 := by
    intro Y
    have h1 := torQbar_add_le n₀ s₀ hn₀ hs₀ (cbar l v ω) (fun x i => cbar l v ω x i * amp sg F Y x)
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
      rw [ite_eq_right hx', sq2_smul, sq2_cbar, norm_neg, one_mul]
    rw [h2, h3] at h1
    linarith
  have hQ' := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (T3 L)))) fun Y _ => hcut Y
  have hQ := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (T3 L)))) fun Y _ => (hY Y).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hQ' hQ
  have hsplit : ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 =
      ∑ Y, ∑ x ∈ Ω, ‖amp sg F Y x‖ ^ 2 + ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg F Y x‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun Y _ => (Finset.sum_add_sum_compl Ω _).symm
  have hG : 0 ≤ L13 * μ ^ (5 / 2 : ℝ) * Ω.card * ∑ X, ‖F X‖ ^ 2 := by
    unfold L13
    positivity
  have hfin := final_arith (C := 8 * K) (A := A) (M₀ := M₀) hK rfl hδ hδ1 hμ0 hμM (Finset.sum_nonneg fun Y _ => (hY Y).1)
    (Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun x _ => sq_nonneg _)
    (Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun x _ => sq_nonneg _) hG hsplit (by linarith [hT]) hQ' hQ (by
      have h1 : 4 / (s₀ : ℝ) ^ 2 ≤ 4 * (A * ε ^ 2) := by
        rw [show 4 / (s₀ : ℝ) ^ 2 = 4 * (1 / (s₀ : ℝ) ^ 2) by ring]
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * (1 + 1 / δ))
      linarith) rfl
  simp only [bracket] at hfin
  linarith [hfin]

end HubbardTexture
