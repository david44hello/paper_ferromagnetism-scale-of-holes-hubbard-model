-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.Lines
public import HubbardPlane.Body.NoiseStep
public import HubbardPlane.Body.JumpStep
public import HubbardPlane.Body.TorForm

/-! # The estimate for one label (Appendix A.7, Step 2) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body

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

private lemma sq2_cbar_mul {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (x : T2 L) (c : ℂ) :
    sq2 (fun i => cbar l v ω x i * c) = ‖c‖ ^ 2 := by
  unfold sq2
  calc
    ∑ i : Fin 2, ‖cbar l v ω x i * c‖ ^ 2
        = ∑ i : Fin 2, ‖dirVec (ω (cellIdx l v x)).1 i‖ ^ 2 * ‖c‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, mul_pow]
          unfold cbar
          rw [norm_conj_sq]
    _ = (∑ i : Fin 2, ‖dirVec (ω (cellIdx l v x)).1 i‖ ^ 2) * ‖c‖ ^ 2 := by rw [← Finset.sum_mul]
    _ = ‖c‖ ^ 2 := by rw [dirVec_sq2, one_mul]

private lemma freeStarE_nonneg {L : ℕ} [NeZero L] (b l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) : 0 ≤ freeStarE b l v Y ω g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma jumpSum_nonneg {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) (N : T2 L → T2 L → ℂ) : 0 ≤ jumpSum κ l v Y ω g N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma weakSum_nonneg {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) : 0 ≤ weakSum κ l v Y ω g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma markSum_nonneg {L : ℕ} [NeZero L] (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) : 0 ≤ markSum b κ l v Y ω g :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma rawSize_nonneg {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) : 0 ≤ rawSize l v Y ω N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma rawFree_nonneg {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) : 0 ≤ rawFree l v Y ω N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma rawWeak_nonneg {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) : 0 ≤ rawWeak κ l v Y ω N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private lemma weakSum_eq {L : ℕ} [NeZero L] (b : ℕ) (hb : 1 ≤ b) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (β g : T2 L → ℂ) (hg : NearFlips b l v Y ω β g) :
    weakSum κ l v Y ω g = weakSum κ l v Y ω β := by
  unfold weakSum
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hW : WeakB κ l v Y ω a x
  · simp only [if_pos hW]
    obtain ⟨h1, h2⟩ := weak_end b hb κ l v Y ω β g hg a x hW
    rw [h1, h2]
  · simp only [if_neg hW]

private lemma markSum_le {L : ℕ} [NeZero L] (b : ℕ) (hb : 1 ≤ b) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (β g : T2 L → ℂ) (hβ : ∀ y, Flipped l v ω y → β y = 0)
    (hg : NearFlips b l v Y ω β g) :
    markSum b κ l v Y ω g ≤ markSum b κ l v Y ω β := by
  unfold markSum
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hMk : Marked b κ l v Y ω x
  · simp only [if_pos hMk]
    by_cases hg0 : g x = 0
    · rw [hg0, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rcases hMk with ⟨hxf, a, ⟨hD, hI⟩ | ⟨hD, hI⟩⟩
      · have hds : DropS b κ l v Y ω a x := ⟨hD, fun h => hxf h.1, hI⟩
        rw [(drop_end b hb κ l v Y ω β g hβ hg a x (Or.inl hds) hg0).2]
      · have hds : DropS b κ l v Y ω a (x - ee a) :=
          ⟨hD, hI, by rw [sub_add_cancel]; exact fun h => hxf h.1⟩
        rw [(drop_end b hb κ l v Y ω β g hβ hg a x (Or.inr hds) hg0).2]
  · simp only [if_neg hMk, le_rfl]

open Classical in
/-- Total `ℓ²` difference `∑ ‖M β - β‖²` summed over the disjoint cubes around isolated flipped sites. -/
private lemma diff_sum_le {L : ℕ} [NeZero L] (δ : ℝ) (hδ : 0 ≤ δ) (b : ℕ) (Cb : ℝ) (hCb : 0 ≤ Cb)
    (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)) (hFM : FlipMap δ b Cb l v Y ω M)
    (β : T2 L → ℂ) (hβ : ∀ y, Flipped l v ω y → β y = 0) :
    ∑ x, ‖M β x - β x‖ ^ 2 ≤ δ / b * ∑ x, ‖β x‖ ^ 2 + Cb * freeE l v ω β := by
  have hnear : ∀ x, M β x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near b y x := fun x hx => by
    obtain ⟨y, h1, h2, h3⟩ := hFM.near β x hx
    exact ⟨y, h1, h2, near_mono' (Nat.sub_le b 1) h3⟩
  have hEy : ∑ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) ∧
      freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) ≤ freeE l v ω β := by
    have h1 : ∀ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) ∧
        freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) =
        ∑ a, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ x, (if Near b y x ∧ Near b y (x + ee a) then
          (if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) else 0) := by
      intro y
      by_cases h : Flipped l v ω y ∧ Isolated b l v Y ω y
      · simp only [if_pos h, ite_and]
      · simp only [if_neg h, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
    unfold freeE
    refine Finset.sum_le_sum fun a _ => ?_
    exact cubes_sum_le b l v Y ω (fun x => if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0)
      (fun x => by split_ifs <;> positivity) (fun y x => Near b y x ∧ Near b y (x + ee a)) fun y x h => h.1
  exact cubes_total b l v Y ω (fun x => ‖M β x - β x‖ ^ 2) (fun x => ‖β x‖ ^ 2)
    (fun y => ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0)
    (div_nonneg hδ (Nat.cast_nonneg b)) hCb (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun x hx => hnear x fun h => hx (by simp [h])) (hFM.cube β hβ) hEy

set_option maxHeartbeats 2000000 in
/-- Final collection of inequalities for `one_body` in purely real variables. -/
private lemma one_body_arith {c C δ α X E E₁ J J' R B S F W Q Q' N' K₁ K₂ D : ℝ}
    (hc : 1 ≤ c) (hC : C = 100 * c) (hδ : 0 < δ) (hδC : δ < 1 / C)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hX : 0 ≤ X) (hE : 0 ≤ E) (hJ : 0 ≤ J) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hS : 0 ≤ S) (hF : 0 ≤ F) (hW : 0 ≤ W) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hD1 : 24 * c / δ ^ 2 ≤ D) (hD2 : 2 * c / δ ^ 2 * K₂ + 2 * K₁ ≤ D)
    (h1 : (1 - δ) * X + δ / 4 * E ≤ E₁)
    (h2 : Q' ≤ (1 + c * δ) * (X + α * J') + c * δ * R + c / δ ^ 2 * N')
    (h3 : J' ≤ (1 + 33 * δ) * J + δ ^ 2 / 16 * E + K₁ * F)
    (h4 : N' ≤ 12 * S + K₂ * F + W)
    (h5 : Q ≤ (1 + δ) * Q' + δ * B + δ ^ 2 / 16 * E) :
    δ / 4 * E ≤ E₁ ∧ Q ≤ (1 + C * δ) * (E₁ + α * J) + C * δ * (R + B) + D * (S + F + W) := by
  have hC0 : 0 < C := by linarith
  have hcδ : c * δ < 1 / 100 := by
    have h := (lt_div_iff₀ hC0).1 hδC
    rw [hC] at h
    linarith
  have hcd : δ ≤ c * δ := le_mul_of_one_le_left hδ.le hc
  have hδ100 : δ < 1 / 100 := lt_of_le_of_lt hcd hcδ
  have hδ2' : δ ^ 2 ≤ δ / 100 := by nlinarith
  have hδ3' : δ ^ 3 ≤ δ / 100 := by nlinarith [sq_nonneg δ]
  have h1δ : 1 + δ ≤ 2 := by linarith
  have h12 : (1 + δ) * (1 + c * δ) ≤ 2 := by nlinarith
  have h12α : (1 + δ) * (1 + c * δ) * α ≤ 2 :=
    (mul_le_mul_of_nonneg_left hα1 (by positivity : 0 ≤ (1 + δ) * (1 + c * δ))).trans (by linarith)
  have hδE : δ / 4 * E ≤ E₁ := by
    have h1X : 0 ≤ (1 - δ) * X := mul_nonneg (by linarith) hX
    linarith
  have hE₁ : 0 ≤ E₁ := by
    have : 0 ≤ δ / 4 * E := by positivity
    linarith
  refine ⟨hδE, ?_⟩
  have hX_le : X ≤ (1 + 2 * δ) * E₁ := by
    have ha : (1 + 2 * δ) * ((1 - δ) * X + δ / 4 * E) ≤ (1 + 2 * δ) * E₁ :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hb : X ≤ (1 + 2 * δ) * (1 - δ) * X := le_mul_of_one_le_left hX (by nlinarith)
    have hc' : 0 ≤ (1 + 2 * δ) * (δ / 4 * E) := by positivity
    linarith
  have hE_le : δ ^ 2 / 4 * E ≤ δ * E₁ := by
    have ha := mul_le_mul_of_nonneg_left hδE hδ.le
    have hb : δ ^ 2 / 4 * E = δ * (δ / 4 * E) := by ring
    linarith
  have hQ' : (1 + δ) * Q' ≤ (1 + δ) * (1 + c * δ) * X + (1 + δ) * (1 + c * δ) * α * J' +
      (1 + δ) * c * δ * R + (1 + δ) * (c / δ ^ 2) * N' :=
    (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + δ)).trans (le_of_eq (by ring))
  have hTX : (1 + δ) * (1 + c * δ) * X ≤ (1 + δ) * (1 + c * δ) * (1 + 2 * δ) * E₁ := by
    have ha := mul_le_mul_of_nonneg_left hX_le (by positivity : 0 ≤ (1 + δ) * (1 + c * δ))
    rw [← mul_assoc] at ha
    exact ha
  have hTJ : (1 + δ) * (1 + c * δ) * α * J' ≤
      (1 + δ) * (1 + c * δ) * (1 + 33 * δ) * (α * J) + 2 * (δ ^ 2 / 16 * E) + 2 * (K₁ * F) := by
    have ha := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (1 + δ) * (1 + c * δ) * α)
    have hring : (1 + δ) * (1 + c * δ) * α * ((1 + 33 * δ) * J + δ ^ 2 / 16 * E + K₁ * F) =
        (1 + δ) * (1 + c * δ) * (1 + 33 * δ) * (α * J) +
          (1 + δ) * (1 + c * δ) * α * (δ ^ 2 / 16 * E) +
          (1 + δ) * (1 + c * δ) * α * (K₁ * F) := by ring
    have hb := mul_le_mul_of_nonneg_right h12α (by positivity : 0 ≤ δ ^ 2 / 16 * E)
    have hc' := mul_le_mul_of_nonneg_right h12α (by positivity : 0 ≤ K₁ * F)
    linarith
  have hTN : (1 + δ) * (c / δ ^ 2) * N' ≤
      2 * c / δ ^ 2 * (12 * S) + 2 * c / δ ^ 2 * (K₂ * F) + 2 * c / δ ^ 2 * W := by
    have ha := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 + δ) * (c / δ ^ 2))
    have hb : (1 + δ) * (c / δ ^ 2) ≤ 2 * c / δ ^ 2 := by
      have h' : (1 + δ) * (c / δ ^ 2) ≤ 2 * (c / δ ^ 2) := mul_le_mul_of_nonneg_right h1δ (by positivity)
      have hr : 2 * (c / δ ^ 2) = 2 * c / δ ^ 2 := by ring
      linarith
    have hc' := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 12 * S + K₂ * F + W)
    exact (ha.trans hc').trans (le_of_eq (by ring))
  have hcE₁ : (1 + δ) * (1 + c * δ) * (1 + 2 * δ) + δ ≤ 1 + C * δ := by
    have h2' : (3 * c + 2) * δ ^ 2 ≤ (3 * c + 2) * (δ / 100) := mul_le_mul_of_nonneg_left hδ2' (by linarith)
    have h3' : 2 * c * δ ^ 3 ≤ 2 * c * (δ / 100) := mul_le_mul_of_nonneg_left hδ3' (by linarith)
    have hexp : (1 + δ) * (1 + c * δ) * (1 + 2 * δ) + δ =
        1 + c * δ + 4 * δ + (3 * c + 2) * δ ^ 2 + 2 * c * δ ^ 3 := by ring
    rw [hC]
    linarith
  have hcJ : (1 + δ) * (1 + c * δ) * (1 + 33 * δ) ≤ 1 + C * δ := by
    have h2' : (34 * c + 33) * δ ^ 2 ≤ (34 * c + 33) * (δ / 100) := mul_le_mul_of_nonneg_left hδ2' (by linarith)
    have h3' : 33 * c * δ ^ 3 ≤ 33 * c * (δ / 100) := mul_le_mul_of_nonneg_left hδ3' (by linarith)
    have hexp : (1 + δ) * (1 + c * δ) * (1 + 33 * δ) =
        1 + c * δ + 34 * δ + (34 * c + 33) * δ ^ 2 + 33 * c * δ ^ 3 := by ring
    rw [hC]
    linarith
  have hE₁_part : (1 + δ) * (1 + c * δ) * (1 + 2 * δ) * E₁ + δ * E₁ ≤ (1 + C * δ) * E₁ := by
    have ha := mul_le_mul_of_nonneg_right hcE₁ hE₁
    linarith
  have hJ_part : (1 + δ) * (1 + c * δ) * (1 + 33 * δ) * (α * J) ≤ (1 + C * δ) * (α * J) :=
    mul_le_mul_of_nonneg_right hcJ (mul_nonneg hα0 hJ)
  have hR_part : (1 + δ) * c * δ * R ≤ C * δ * R := by
    have ha : (1 + δ) * (c * δ) ≤ C * δ := by
      have h' : (1 + δ) * (c * δ) ≤ 2 * (c * δ) := mul_le_mul_of_nonneg_right h1δ (by positivity)
      have h0 : 0 ≤ c * δ := by positivity
      rw [hC]
      linarith
    have hb := mul_le_mul_of_nonneg_right ha hR
    have hr : (1 + δ) * c * δ * R = (1 + δ) * (c * δ) * R := by ring
    linarith
  have hB_part : δ * B ≤ C * δ * B := by
    have ha : δ ≤ C * δ := le_mul_of_one_le_left hδ.le (by linarith)
    exact mul_le_mul_of_nonneg_right ha hB
  have hE_extra : 2 * (δ ^ 2 / 16 * E) + δ ^ 2 / 16 * E ≤ δ * E₁ := by
    have h0 : 0 ≤ δ ^ 2 / 16 * E := by positivity
    linarith
  have hS_part : 2 * c / δ ^ 2 * (12 * S) ≤ D * S := by
    have ha := mul_le_mul_of_nonneg_right hD1 hS
    have hr : 2 * c / δ ^ 2 * (12 * S) = 24 * c / δ ^ 2 * S := by ring
    linarith
  have hF_part : 2 * c / δ ^ 2 * (K₂ * F) + 2 * (K₁ * F) ≤ D * F := by
    have ha := mul_le_mul_of_nonneg_right hD2 hF
    have hr : 2 * c / δ ^ 2 * (K₂ * F) + 2 * (K₁ * F) = (2 * c / δ ^ 2 * K₂ + 2 * K₁) * F := by ring
    linarith
  have hW_part : 2 * c / δ ^ 2 * W ≤ D * W := by
    have ha : 2 * c / δ ^ 2 ≤ D := by
      have h0 : 0 ≤ c / δ ^ 2 := by positivity
      have hr1 : 24 * c / δ ^ 2 = 24 * (c / δ ^ 2) := by ring
      have hr2 : 2 * c / δ ^ 2 = 2 * (c / δ ^ 2) := by ring
      linarith
    exact mul_le_mul_of_nonneg_right ha hW
  linarith

/-- The estimate for one label and one `Y`, for arbitrary functions `β` and `N_D` that vanish on the flipped sites. The first part says that the free
energy without the dipoles is at least a multiple of the free energy. -/
theorem one_body : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (D : ℝ), 1 ≤ b ∧ 1 ≤ D ∧
    ∀ (ε κ w β₁ : ℝ) (s₀ l L : ℕ) [NeZero L] (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (β : T2 L → ℂ)
      (N : T2 L → T2 L → ℂ),
      0 < ε → D * ε ^ 2 ≤ 1 → 1 ≤ s₀ → 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 → 2 ^ (n₀ + 3) * s₀ ≤ L → 0 < κ → κ ≤ δ ^ 2 → D ≤ l → D * l ≤ L →
      (l : ℝ) / δ ^ 4 ≤ s₀ → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
      (∀ x, Flipped l v ω x → β x = 0) → (∀ I x, Flipped l v ω x → N I x = 0) →
      δ / 4 * freeE l v ω β ≤ freeE l v ω β - (1 - δ) * kap0 * dipE b l v Y ω β ∧
      torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * β x) ≤
        (1 + C * δ) * (freeE l v ω β - (1 - δ) * kap0 * dipE b l v Y ω β + alpha0 * jumpSum κ l v Y ω β N) +
          C * δ * (w * weakSum κ l v Y ω β + β₁ * markSum b κ l v Y ω β + ε ^ 2 * ∑ x, ‖β x‖ ^ 2) +
          D * (rawSize l v Y ω N / ((s₀ : ℝ) * l) + rawFree l v Y ω N + rawWeak κ l v Y ω N / l) := by
  obtain ⟨c, hc1, h93⟩ := prop_A_3
  have hc0 : 0 < c := by linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 100 * c := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by linarith
  refine ⟨C, hC1, ?_⟩
  intro δ hδ hδC
  have hδc : δ < 1 / c := hδC.trans_le (one_div_le_one_div_of_le hc0 (by linarith))
  have hδ100 : δ < 1 / 100 := hδC.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hδ8 : δ < 1 / 8 := by linarith
  have hδ2_8 : δ ^ 2 < 1 / 8 := by nlinarith
  have hδ2_half : δ ^ 2 ≤ 1 / 2 := by nlinarith
  obtain ⟨b₀, hb₀⟩ := lemma_4_2 (δ ^ 2) (by positivity) hδ2_8
  let n₀ : ℕ := max 1 ⌈1 / δ ^ 3⌉₊
  have hn₀ : 1 ≤ n₀ := le_max_left _ _
  have hn₀' : 1 / δ ^ 3 ≤ (n₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  refine ⟨n₀, hn₀, ?_⟩
  intro A hA
  have hA0 : 0 < A := by linarith
  obtain ⟨b, hb₀', hb1, hbA⟩ : ∃ b : ℕ, b₀ ≤ b ∧ 1 ≤ b ∧ 8 * (1 + 1 / δ) * A * δ ≤ (b : ℝ) := by
    refine ⟨max b₀ (max 1 ⌈8 * (1 + 1 / δ) * A * δ⌉₊), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_right 1 ⌈8 * (1 + 1 / δ) * A * δ⌉₊).trans (le_max_right b₀ _)
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  obtain ⟨Cb, hCb, h52⟩ := hb₀ b hb₀'
  obtain ⟨P, hP, hjump⟩ := jump_step b hb1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 5 + (8 * (b : ℝ) + 4) + 128 * (1 + 1 / δ) * A * Cb / δ ^ 2 +
      16 * (P * (1 + 1 / δ) * (1 + Cb)) / δ ^ 2 + 24 * c / δ ^ 2 +
      (2 * c / δ ^ 2 * (8 * Cb + 4) + 2 * (P * (1 + 1 / δ) * (1 + Cb))) := ⟨_, rfl⟩
  have t1 : (0 : ℝ) < 8 * (b : ℝ) + 4 := by positivity
  have t2 : (0 : ℝ) < 128 * (1 + 1 / δ) * A * Cb / δ ^ 2 := by positivity
  have t3 : (0 : ℝ) < 16 * (P * (1 + 1 / δ) * (1 + Cb)) / δ ^ 2 := by positivity
  have t4 : (0 : ℝ) < 24 * c / δ ^ 2 := by positivity
  have t5 : (0 : ℝ) < 2 * c / δ ^ 2 * (8 * Cb + 4) + 2 * (P * (1 + 1 / δ) * (1 + Cb)) := by positivity
  have hD5 : 5 ≤ D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hDb : 8 * (b : ℝ) + 4 ≤ D := by linarith
  have hDε : 128 * (1 + 1 / δ) * A * Cb / δ ^ 2 ≤ D := by linarith
  have hDE : 16 * (P * (1 + 1 / δ) * (1 + Cb)) / δ ^ 2 ≤ D := by linarith
  have hDS : 24 * c / δ ^ 2 ≤ D := by linarith
  have hDF : 2 * c / δ ^ 2 * (8 * Cb + 4) + 2 * (P * (1 + 1 / δ) * (1 + Cb)) ≤ D := by linarith
  clear hD t1 t2 t3 t4 t5
  refine ⟨b, D, hb1, hD1, ?_⟩
  intro ε κ w β₁ s₀ l L _ v Y ω β N hε hDε2 hs₀ hsA hL hκ hκδ hDl hDlL hls₀ hwl hw hβ₁ hβs hβ hN
  have hl5_real : (5 : ℝ) ≤ (l : ℝ) := by linarith
  have hl5 : 5 ≤ l := by exact_mod_cast hl5_real
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by linarith
  have h2lL : 2 * l ≤ L := by
    have h1 : ((2 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      have : 2 * (l : ℝ) ≤ D * (l : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg l)
      linarith
    exact_mod_cast h1
  have h8bL : 8 * b + 4 ≤ L := by
    have h1 : ((8 * b + 4 : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      have : D ≤ D * (l : ℝ) := le_mul_of_one_le_right (by linarith) hl1
      linarith
    exact_mod_cast h1
  have hκ8 : κ ≤ 1 / 8 := by linarith
  -- Step 1: linear map M from Lemma 4.2
  obtain ⟨M, hMnear, hMest⟩ := h52 L l v Y ω h8bL
  have hFM : FlipMap (δ ^ 2) b Cb l v Y ω M :=
    ⟨hMnear, fun β' hβ' => (hMest β' hβ').1, fun β' hβ' => (hMest β' hβ').2⟩
  let g : T2 L → ℂ := M β
  let N' : T2 L → T2 L → ℂ := fun I => M (N I)
  have hEn := freeE_nonneg l v ω β
  have hfree := free_arith hδ hδ8 hEn (hFM.energy β hβ)
  -- Step 2: Proposition A.3 applied to g and N'
  have hdrop : ∀ a x, DropB κ l v Y ω a x → ¬StarB b l v Y ω a x →
      (g x = 0 ∨ Marked b κ l v Y ω x) ∧ (g (x + ee a) = 0 ∨ Marked b κ l v Y ω (x + ee a)) := by
    intro a x hd hns
    have hds : DropS b κ l v Y ω a x :=
      ⟨hd, fun h => hns (Or.inr (Or.inl h)), fun h => hns (Or.inr (Or.inr h))⟩
    constructor
    · by_cases hx0 : g x = 0
      · exact Or.inl hx0
      · exact Or.inr (drop_end b hb1 κ l v Y ω β g hβ (hFM.near β) a x (Or.inl hds) hx0).1
    · by_cases hx1 : g (x + ee a) = 0
      · exact Or.inl hx1
      · have hds' : DropS b κ l v Y ω a (x + ee a - ee a) := by rwa [add_sub_cancel_right]
        exact Or.inr (drop_end b hb1 κ l v Y ω β g hβ (hFM.near β) a (x + ee a) (Or.inr hds') hx1).1
  have hlines := h93 δ hδ hδc L n₀ s₀ b l κ w β₁ v Y ω g N' hb1 hn₀' hl5 hκ hκδ hls₀ hL hwl hw hβ₁ hβs hdrop
  -- Step 3: weakSum and markSum for g vs β
  have hQ' : torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * g x) ≤
      (1 + c * δ) * (freeStarE b l v Y ω g + alpha0 * jumpSum κ l v Y ω g N') +
        c * δ * (w * weakSum κ l v Y ω β + β₁ * markSum b κ l v Y ω β) + c / δ ^ 2 * noiseSum b κ l s₀ v Y ω N' := by
    have hweak := weakSum_eq b hb1 κ l v Y ω β g (hFM.near β)
    have hmark := markSum_le b hb1 κ l v Y ω β g hβ (hFM.near β)
    have hRle : w * weakSum κ l v Y ω g + β₁ * markSum b κ l v Y ω g ≤
        w * weakSum κ l v Y ω β + β₁ * markSum b κ l v Y ω β := by
      rw [hweak]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmark hβ₁.le)
    have hRle' := mul_le_mul_of_nonneg_left hRle (by positivity : 0 ≤ c * δ)
    linarith
  -- Step 4: jump_step and noise_step
  have hJ' : jumpSum κ l v Y ω g N' ≤ (1 + 33 * δ) * jumpSum κ l v Y ω β N +
      δ ^ 2 / 16 * freeE l v ω β + P * (1 + 1 / δ) * (1 + Cb) * rawFree l v Y ω N := by
    have hJstep := hjump δ Cb κ L l v Y ω M β N hδ hδ8.le hCb.le hFM hκ hκ8 hl5 h2lL h8bL hβ hN
    have hl2_ge_l : (l : ℝ) ≤ (l : ℝ) ^ 2 := le_self_pow₀ hl1 two_ne_zero
    have hl2_ge_1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
    have hl2_pos : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
    have hK1_E : P * (1 + 1 / δ) * (1 + Cb) / (l : ℝ) ^ 2 ≤ δ ^ 2 / 16 := by
      rw [div_le_div_iff₀ hl2_pos (by norm_num)]
      have h1 : 16 * (P * (1 + 1 / δ) * (1 + Cb)) / δ ^ 2 ≤ (l : ℝ) ^ 2 := hDE.trans (hDl.trans hl2_ge_l)
      have h2 : 16 * (P * (1 + 1 / δ) * (1 + Cb)) ≤ (l : ℝ) ^ 2 * δ ^ 2 := (div_le_iff₀ (by positivity)).1 h1
      linarith
    have hK1_F : P * (1 + 1 / δ) * (1 + Cb) / (l : ℝ) ^ 2 ≤ P * (1 + 1 / δ) * (1 + Cb) :=
      div_le_self (by positivity) hl2_ge_1
    have hEpart := mul_le_mul_of_nonneg_right hK1_E hEn
    have hFpart := mul_le_mul_of_nonneg_right hK1_F (rawFree_nonneg l v Y ω N)
    linarith
  have hN' : noiseSum b κ l s₀ v Y ω N' ≤
      12 * (rawSize l v Y ω N / ((s₀ : ℝ) * l)) + (8 * Cb + 4) * rawFree l v Y ω N + rawWeak κ l v Y ω N / l := by
    have hNstep := noise_step (δ ^ 2) b Cb κ l s₀ v Y ω M hFM (by positivity) hδ2_half hb1 hCb.le hκ hκ8 hl5 h2lL N hN
    have hs₀1 : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀
    have hsl1 : (1 : ℝ) ≤ (s₀ : ℝ) * (l : ℝ) := one_le_mul_of_one_le_of_one_le hs₀1 hl1
    have hsl_inv : 1 / ((s₀ : ℝ) * (l : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hsl1
    have h1 : 1 / ((s₀ : ℝ) * (l : ℝ)) * (12 * rawSize l v Y ω N) =
        12 * (rawSize l v Y ω N / ((s₀ : ℝ) * (l : ℝ))) := by ring
    have h2 : 1 / ((s₀ : ℝ) * (l : ℝ)) * (8 * Cb * rawFree l v Y ω N) ≤ 8 * Cb * rawFree l v Y ω N :=
      (mul_le_mul_of_nonneg_right hsl_inv (mul_nonneg (by positivity) (rawFree_nonneg l v Y ω N))).trans (one_mul _).le
    have h3 : 1 / (l : ℝ) * rawWeak κ l v Y ω N = rawWeak κ l v Y ω N / (l : ℝ) := by ring
    linarith
  -- Step 5: from g back to β via torQbar_add_le and diff_sum_le
  have hQ : torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * β x) ≤
      (1 + δ) * torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * g x) +
        δ * (ε ^ 2 * ∑ x, ‖β x‖ ^ 2) + δ ^ 2 / 16 * freeE l v ω β := by
    let F : T2 L → Fin 2 → ℂ := fun x i => cbar l v ω x i * g x
    let R : T2 L → Fin 2 → ℂ := fun x i => cbar l v ω x i * (β x - g x)
    have hadd := torQbar_add_le δ n₀ s₀ hn₀ hs₀ (cbar l v ω) F R (cbar_unit l v ω) hδ
    have hFR : (fun x => F x + R x) = (fun x i => cbar l v ω x i * β x) := by
      funext x i
      change cbar l v ω x i * g x + cbar l v ω x i * (β x - g x) = cbar l v ω x i * β x
      ring
    have hsqR : ∑ x, sq2 (R x) = ∑ x, ‖g x - β x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change sq2 (fun i => cbar l v ω x i * (β x - g x)) = ‖g x - β x‖ ^ 2
      rw [sq2_cbar_mul, norm_sub_rev]
    rw [hFR, hsqR] at hadd
    have hdiff := diff_sum_le (δ ^ 2) (by positivity) b Cb hCb.le l v Y ω M hFM β hβ
    have hBsum : 0 ≤ ∑ x, ‖β x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hGsum : 0 ≤ ∑ x, ‖g x - β x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcoef1 : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) ≤ 8 * (1 + 1 / δ) * (A * ε ^ 2) := by
      have ha := mul_le_mul_of_nonneg_left hsA (by positivity : 0 ≤ 8 * (1 + 1 / δ))
      have hr : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) = 8 * (1 + 1 / δ) * (1 / (s₀ : ℝ) ^ 2) := by ring
      linarith
    have hstep1 : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) * ∑ x, ‖g x - β x‖ ^ 2 ≤
        (8 * (1 + 1 / δ) * (A * ε ^ 2)) * (δ ^ 2 / (b : ℝ) * ∑ x, ‖β x‖ ^ 2 + Cb * freeE l v ω β) :=
      (mul_le_mul_of_nonneg_right hcoef1 hGsum).trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
    have hb_coeff : 8 * (1 + 1 / δ) * A * (δ ^ 2 / (b : ℝ)) ≤ δ := by
      have hr : 8 * (1 + 1 / δ) * A * (δ ^ 2 / (b : ℝ)) = (8 * (1 + 1 / δ) * A * δ) * δ / (b : ℝ) := by ring
      rw [hr, div_le_iff₀ hb0]
      have ha := mul_le_mul_of_nonneg_right hbA hδ.le
      linarith
    have hε_coeff : 8 * (1 + 1 / δ) * A * Cb * ε ^ 2 ≤ δ ^ 2 / 16 := by
      have h1 : 128 * (1 + 1 / δ) * A * Cb / δ ^ 2 * ε ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hDε (sq_nonneg ε)).trans hDε2
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ ^ 2 / 16)
      have h3 : δ ^ 2 / 16 * (128 * (1 + 1 / δ) * A * Cb / δ ^ 2 * ε ^ 2) =
          8 * (1 + 1 / δ) * A * Cb * ε ^ 2 := by
        have hδ2ne : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
        calc
          δ ^ 2 / 16 * (128 * (1 + 1 / δ) * A * Cb / δ ^ 2 * ε ^ 2)
              = (δ ^ 2 / δ ^ 2) * (8 * (1 + 1 / δ) * A * Cb * ε ^ 2) := by ring
          _ = 8 * (1 + 1 / δ) * A * Cb * ε ^ 2 := by rw [div_self hδ2ne, one_mul]
      linarith
    have hterm1 : (8 * (1 + 1 / δ) * A * (δ ^ 2 / (b : ℝ))) * (ε ^ 2 * ∑ x, ‖β x‖ ^ 2) ≤
        δ * (ε ^ 2 * ∑ x, ‖β x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hb_coeff (mul_nonneg (sq_nonneg ε) hBsum)
    have hterm2 : (8 * (1 + 1 / δ) * A * Cb * ε ^ 2) * freeE l v ω β ≤ δ ^ 2 / 16 * freeE l v ω β :=
      mul_le_mul_of_nonneg_right hε_coeff hEn
    have hring2 : (8 * (1 + 1 / δ) * (A * ε ^ 2)) * (δ ^ 2 / (b : ℝ) * ∑ x, ‖β x‖ ^ 2 + Cb * freeE l v ω β) =
        (8 * (1 + 1 / δ) * A * (δ ^ 2 / (b : ℝ))) * (ε ^ 2 * ∑ x, ‖β x‖ ^ 2) +
          (8 * (1 + 1 / δ) * A * Cb * ε ^ 2) * freeE l v ω β := by ring
    linarith
  -- Step 6: collect all terms
  have hα0 : (0 : ℝ) ≤ alpha0 := by unfold alpha0; norm_num
  have hα1 : alpha0 ≤ 1 := by unfold alpha0; norm_num
  exact one_body_arith hc1 hC hδ hδC hα0 hα1 (freeStarE_nonneg b l v Y ω g) hEn
    (jumpSum_nonneg κ l v Y ω β N)
    (add_nonneg (mul_nonneg hw.le (weakSum_nonneg κ l v Y ω β)) (mul_nonneg hβ₁.le (markSum_nonneg b κ l v Y ω β)))
    (mul_nonneg (sq_nonneg ε) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (div_nonneg (rawSize_nonneg l v Y ω N) (by positivity))
    (rawFree_nonneg l v Y ω N)
    (div_nonneg (rawWeak_nonneg κ l v Y ω N) (Nat.cast_nonneg l))
    (by positivity) (by positivity) hDS hDF hfree hQ' hJ' hN' hQ

end HubbardPlane
