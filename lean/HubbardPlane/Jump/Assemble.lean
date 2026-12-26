-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.Errors
public import HubbardPlane.Jump.Mean
public import HubbardPlane.Jump.SingletSum
public import HubbardPlane.Jump.Cross
public import HubbardPlane.Jump.Weight
public import HubbardPlane.Jump.NoiseSum

/-! # The sum of all error terms -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

lemma sqn_nonneg' {V : Type*} [Fintype V] [DecidableEq V] (Ψ : Cfg V → ℂ) : 0 ≤ sqn Ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma kinSum_nonneg {L : ℕ} [NeZero L] (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) : 0 ≤ kinSum sg f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sqn_nonneg' _

lemma holeSum_nonneg {L : ℕ} [NeZero L] (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) : 0 ≤ holeSum sg f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sqn_nonneg' _

/-- The amplitudes of one hole are a hole family. -/
lemma amp_hole {L : ℕ} (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (hf : ∀ X, Dummy X (f X))
    (Y : Finset (T2 L)) : IsHoleFamily Y (amp sg f Y) := by
  refine ⟨fun x hx => by simp [amp, hx], fun x σ hσ => ?_⟩
  by_cases hx : x ∈ Y
  · simp [amp, hx]
  · simp [amp, hx, hf (insert x Y) σ hσ]

open Classical in
/-- The energy on one weak bond. -/
def errWeak {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (x : T2 L)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  if WeakB κ l v Y ω a x then ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0

lemma errWeak_nonneg {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2)
    (x : T2 L) (ω : T2 L → Label (T2 L)) : 0 ≤ errWeak κ l v Y g a x ω := by
  unfold errWeak
  split_ifs
  · positivity
  · exact le_rfl

/-- The integral of all errors for fixed positions of the other holes. -/
private lemma integral_errAll {L : ℕ} [NeZero L] {δ κ : ℝ} {l M : ℕ} {v : T2 L} {Y : Finset (T2 L)}
    {g : T2 L → Cfg (T2 L) → ℂ}
    (h1 : Integrable (fun ω => errPair (2 * l) l v Y g ω) (allMeasure _ _))
    (h0 : ∀ a, Integrable (fun ω => errNoise (2 * l) l v Y g a ω) (allMeasure _ _))
    (h2 : ∀ a, Integrable (fun ω => errSing κ l v Y g a M ω) (allMeasure _ _))
    (h3 : ∀ a, Integrable (fun ω => errDip l v Y g a ω) (allMeasure _ _))
    (h4 : ∀ a, Integrable (fun ω => errCross κ l v Y g a M ω) (allMeasure _ _))
    (h5 : ∀ a, Integrable (fun ω => errMean κ l v Y g a ω) (allMeasure _ _))
    (h6 : ∀ a, Integrable (fun ω => errSelf l v Y g a ω) (allMeasure _ _))
    (h7 : Integrable (fun ω => errWeight κ l v Y g ω) (allMeasure _ _)) :
    Integrable (fun ω => errAll δ κ l M v Y g ω) (allMeasure _ _) ∧
    ∫ ω, errAll δ κ l M v Y g ω ∂allMeasure _ _ =
      κ ^ 2 / ((l : ℝ) ^ 3 * M) * ∫ ω, errPair (2 * l) l v Y g ω ∂allMeasure _ _ +
      ∑ a, (1 / ((l : ℝ) ^ 3 * M) * ∫ ω, errNoise (2 * l) l v Y g a ω ∂allMeasure _ _ +
        1 / ((l : ℝ) * M) * (∫ ω, errSing κ l v Y g a M ω ∂allMeasure _ _ + ∫ ω, errDip l v Y g a ω ∂allMeasure _ _ +
          ∫ ω, errCross κ l v Y g a M ω ∂allMeasure _ _) +
        1 / (l : ℝ) ^ 4 * ∫ ω, errMean κ l v Y g a ω ∂allMeasure _ _ +
        1 / (l : ℝ) ^ 6 * ∫ ω, errSelf l v Y g a ω ∂allMeasure _ _) +
      δ ^ 2 / (l : ℝ) ^ 4 * ∫ ω, errWeight κ l v Y g ω ∂allMeasure _ _ := by
  have i1 := h1.const_mul (κ ^ 2 / ((l : ℝ) ^ 3 * M))
  have j0 := fun a => (h0 a).const_mul (1 / ((l : ℝ) ^ 3 * M))
  have i23 : ∀ a, Integrable (fun ω => errSing κ l v Y g a M ω + errDip l v Y g a ω) (allMeasure _ _) :=
    fun a => (h2 a).add (h3 a)
  have i234 : ∀ a, Integrable (fun ω => errSing κ l v Y g a M ω + errDip l v Y g a ω + errCross κ l v Y g a M ω)
      (allMeasure _ _) := fun a => (i23 a).add (h4 a)
  have j1 := fun a => (i234 a).const_mul (1 / ((l : ℝ) * M))
  have j2 := fun a => (h5 a).const_mul (1 / (l : ℝ) ^ 4)
  have j3 := fun a => (h6 a).const_mul (1 / (l : ℝ) ^ 6)
  have j01 := fun a => (j0 a).add (j1 a)
  have j12 := fun a => (j01 a).add (j2 a)
  have j123 := fun a => (j12 a).add (j3 a)
  have js := integrable_finsetSum Finset.univ fun a (_ : a ∈ (Finset.univ : Finset (Fin 2))) => j123 a
  have i7 := h7.const_mul (δ ^ 2 / (l : ℝ) ^ 4)
  have hall := (i1.add js).add i7
  have hfun : (fun ω => errAll δ κ l M v Y g ω) = fun ω => (κ ^ 2 / ((l : ℝ) ^ 3 * M) * errPair (2 * l) l v Y g ω +
      ∑ a, (1 / ((l : ℝ) ^ 3 * M) * errNoise (2 * l) l v Y g a ω +
        1 / ((l : ℝ) * M) * (errSing κ l v Y g a M ω + errDip l v Y g a ω + errCross κ l v Y g a M ω) +
        1 / (l : ℝ) ^ 4 * errMean κ l v Y g a ω + 1 / (l : ℝ) ^ 6 * errSelf l v Y g a ω)) +
      δ ^ 2 / (l : ℝ) ^ 4 * errWeight κ l v Y g ω := rfl
  refine ⟨hall, ?_⟩
  rw [hfun]
  have e1 := integral_add (i1.add js) i7
  have e2 := integral_add i1 js
  have e3 := integral_finsetSum Finset.univ fun a (_ : a ∈ (Finset.univ : Finset (Fin 2))) => j123 a
  simp only [Pi.add_apply] at e1 e2 e3
  refine e1.trans ?_
  rw [integral_const_mul]
  congr 1
  refine e2.trans ?_
  rw [integral_const_mul]
  congr 1
  refine e3.trans (Finset.sum_congr rfl fun a _ => ?_)
  have e4 := integral_add (j12 a) (j3 a)
  have e5 := integral_add (j01 a) (j2 a)
  have e6 := integral_add (j0 a) (j1 a)
  simp only [Pi.add_apply] at e4 e5 e6
  refine e4.trans ?_
  rw [integral_const_mul]
  congr 1
  refine e5.trans ?_
  rw [integral_const_mul]
  congr 1
  refine e6.trans ?_
  rw [integral_const_mul, integral_const_mul, integral_add (i23 a) (h4 a), integral_add (h2 a) (h3 a)]

set_option maxHeartbeats 1600000 in
/-- The arithmetic of the error terms. -/
private lemma err_arith {K δ κ l M ρ k h W : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hκ : 0 < κ) (hκδ : κ ≤ δ ^ 3)
    (hl : 1 ≤ δ ^ 3 * l) (hM : δ ^ 3 * l ≤ M) (hM' : M ≤ 2 * δ ^ 3 * l) (hρ : δ * l ≤ ρ) (hρ' : ρ ≤ 2 * δ * l) (hk : 0 ≤ k)
    (hh : 0 ≤ h) (hW : W ≤ κ * l * k + h / l ^ 4) :
    κ ^ 2 / (l ^ 3 * M) * (K * (2 * l) ^ 4 * k) +
      (2 * (1 / (l ^ 3 * M) * (K * l ^ 2 * k) +
        1 / (l * M) * (K * (M ^ 2 * k + (κ ^ 2 + 1 / l ^ 2) * l ^ 2 * k + h / l ^ 4) + K * k + K * M ^ 2 * k) +
        1 / l ^ 4 * (K * (ρ ^ 2 * l ^ 2 + κ ^ 2 * l ^ 5 / ρ ^ 2) * k) + 1 / l ^ 6 * h) + 1 / (l * M) * (K * M * W)) +
      δ ^ 2 / l ^ 4 * (K * l ^ 4 * k) ≤ (60 * K + 3) * δ ^ 2 * k + (4 * K + 3) / δ ^ 3 * (h / l ^ 5) := by
  have hd3 : 0 < δ ^ 3 := by positivity
  have hd3' : δ ^ 3 ≤ 1 := by nlinarith [pow_le_one₀ hδ.le (show δ ≤ 1 by linarith) (n := 3)]
  have hl1 : 1 ≤ l := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hl0 : 0 < l := by linarith
  have hM0 : 0 < M := by nlinarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hd23 : δ ^ 3 ≤ δ ^ 2 / 2 := by nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hδ1)]
  have hinv : 1 / l ≤ δ ^ 3 := by rw [div_le_iff₀ hl0]; exact hl
  have hML : M / l ≤ 2 * δ ^ 3 := by rw [div_le_iff₀ hl0]; exact hM'
  have hLM : l / M ≤ 1 / δ ^ 3 := by rw [div_le_div_iff₀ hM0 hd3]; nlinarith
  have hκ2 : κ ^ 2 ≤ δ ^ 6 := by
    calc κ ^ 2 ≤ (δ ^ 3) ^ 2 := by gcongr
      _ = δ ^ 6 := by ring
  have hκLM : κ ^ 2 * (l / M) ≤ δ ^ 3 := by
    calc κ ^ 2 * (l / M) ≤ δ ^ 6 * (1 / δ ^ 3) := by gcongr
      _ = δ ^ 3 := by field_simp
  have hiLM : (1 / l) ^ 2 * (l / M) ≤ δ ^ 3 := by
    calc (1 / l) ^ 2 * (l / M) ≤ (δ ^ 3) ^ 2 * (1 / δ ^ 3) := by gcongr
      _ = δ ^ 3 := by field_simp
  -- the terms one by one
  have t1 : κ ^ 2 / (l ^ 3 * M) * (K * (2 * l) ^ 4 * k) ≤ 16 * K * δ ^ 3 * k := by
    have e : κ ^ 2 / (l ^ 3 * M) * (K * (2 * l) ^ 4 * k) = 16 * K * (κ ^ 2 * (l / M)) * k := by field_simp; ring
    rw [e]; gcongr
  have t0 : 1 / (l ^ 3 * M) * (K * l ^ 2 * k) ≤ K * δ ^ 3 * k := by
    have e : 1 / (l ^ 3 * M) * (K * l ^ 2 * k) = K * ((1 / l) ^ 2 * (l / M)) * k := by field_simp
    rw [e]; gcongr
  have hhl : 0 ≤ h / l ^ 5 := by positivity
  have hh6 : h / l ^ 6 ≤ h / l ^ 5 := by
    refine div_le_div_of_nonneg_left hh (by positivity) (pow_le_pow_right₀ hl1 (by norm_num))
  have t2 : 1 / (l * M) * (K * (M ^ 2 * k + (κ ^ 2 + 1 / l ^ 2) * l ^ 2 * k + h / l ^ 4)) ≤
      K * (4 * δ ^ 3 * k + 1 / δ ^ 3 * (h / l ^ 5)) := by
    have e : 1 / (l * M) * (K * (M ^ 2 * k + (κ ^ 2 + 1 / l ^ 2) * l ^ 2 * k + h / l ^ 4)) =
        K * ((M / l) * k + (κ ^ 2 * (l / M) + (1 / l) ^ 2 * (l / M)) * k + (l / M) * (h / l ^ 6)) := by
      field_simp
    rw [e]
    have a1 : (M / l) * k ≤ 2 * δ ^ 3 * k := by gcongr
    have a2 : (κ ^ 2 * (l / M) + (1 / l) ^ 2 * (l / M)) * k ≤ (δ ^ 3 + δ ^ 3) * k := by gcongr
    have a3 : (l / M) * (h / l ^ 6) ≤ 1 / δ ^ 3 * (h / l ^ 5) := by gcongr
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    linarith
  have t3 : 1 / (l * M) * (K * k) ≤ K * δ ^ 3 * k := by
    have e : 1 / (l * M) * (K * k) = K * ((1 / l) ^ 2 * (l / M)) * k := by field_simp
    rw [e]
    gcongr
  have t4 : 1 / (l * M) * (K * M ^ 2 * k) ≤ 2 * K * δ ^ 3 * k := by
    have e : 1 / (l * M) * (K * M ^ 2 * k) = K * (M / l) * k := by field_simp
    rw [e]
    calc K * (M / l) * k ≤ K * (2 * δ ^ 3) * k := by gcongr
      _ = _ := by ring
  have t5 : 1 / (l * M) * (K * M * W) ≤ K * δ ^ 3 * k + K * (h / l ^ 5) := by
    have e : 1 / (l * M) * (K * M * W) = K * (W / l) := by field_simp
    rw [e]
    have a1 : W / l ≤ κ * k + h / l ^ 5 := by
      rw [div_le_iff₀ hl0]
      refine hW.trans (le_of_eq ?_)
      field_simp
    have a3 : κ * k ≤ δ ^ 3 * k := by gcongr
    calc K * (W / l) ≤ K * (δ ^ 3 * k + h / l ^ 5) := by
          refine mul_le_mul_of_nonneg_left ?_ hK.le
          linarith
      _ = _ := by ring
  have t6 : 1 / l ^ 4 * (K * (ρ ^ 2 * l ^ 2 + κ ^ 2 * l ^ 5 / ρ ^ 2) * k) ≤ K * (4 * δ ^ 2 + δ ^ 3) * k := by
    have e : 1 / l ^ 4 * (K * (ρ ^ 2 * l ^ 2 + κ ^ 2 * l ^ 5 / ρ ^ 2) * k) =
        K * ((ρ / l) ^ 2 + κ ^ 2 * (1 / l) * (l / ρ) ^ 2) * k := by field_simp
    rw [e]
    have a1 : ρ / l ≤ 2 * δ := by rw [div_le_iff₀ hl0]; exact hρ'
    have a2 : l / ρ ≤ 1 / δ := by rw [div_le_div_iff₀ hρ0 hδ]; linarith
    have a3 : (ρ / l) ^ 2 ≤ 4 * δ ^ 2 := by
      calc (ρ / l) ^ 2 ≤ (2 * δ) ^ 2 := by gcongr
        _ = _ := by ring
    have a4 : κ ^ 2 * (1 / l) * (l / ρ) ^ 2 ≤ δ ^ 3 := by
      have hd7 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
      calc κ ^ 2 * (1 / l) * (l / ρ) ^ 2 ≤ δ ^ 6 * δ ^ 3 * (1 / δ) ^ 2 := by gcongr
        _ = δ ^ 3 * δ ^ 4 := by field_simp
        _ ≤ δ ^ 3 * 1 := by gcongr
        _ = _ := mul_one _
    have a5 := add_le_add a3 a4
    gcongr
  have t7 : 1 / l ^ 6 * h ≤ h / l ^ 5 := by
    rw [one_div_mul_eq_div]
    exact hh6
  have t8 : δ ^ 2 / l ^ 4 * (K * l ^ 4 * k) = K * δ ^ 2 * k := by field_simp
  have hkd : δ ^ 3 * k ≤ δ ^ 2 / 2 * k := by gcongr
  have hKkd : K * (δ ^ 3 * k) ≤ K * (δ ^ 2 / 2 * k) := by gcongr
  have hKk : 0 ≤ K * (δ ^ 2 * k) := by positivity
  have hdk : 0 ≤ δ ^ 2 * k := by positivity
  have hone : h / l ^ 5 ≤ 1 / δ ^ 3 * (h / l ^ 5) := by
    have : 1 ≤ 1 / δ ^ 3 := by rw [le_div_iff₀ hd3]; linarith
    nlinarith
  have hKone : K * (h / l ^ 5) ≤ K * (1 / δ ^ 3 * (h / l ^ 5)) := by gcongr
  have ering : (4 * K + 3) / δ ^ 3 * (h / l ^ 5) = 4 * (K * (1 / δ ^ 3 * (h / l ^ 5))) + 3 * (1 / δ ^ 3 * (h / l ^ 5)) := by ring
  rw [t8, ering]
  have hsplit : 1 / (l * M) * (K * (M ^ 2 * k + (κ ^ 2 + 1 / l ^ 2) * l ^ 2 * k + h / l ^ 4) + K * k + K * M ^ 2 * k) =
      1 / (l * M) * (K * (M ^ 2 * k + (κ ^ 2 + 1 / l ^ 2) * l ^ 2 * k + h / l ^ 4)) + 1 / (l * M) * (K * k) +
        1 / (l * M) * (K * M ^ 2 * k) := by ring
  rw [hsplit]
  have hX0 : 0 ≤ 1 / δ ^ 3 * (h / l ^ 5) := by positivity
  have hKX0 : 0 ≤ K * (1 / δ ^ 3 * (h / l ^ 5)) := by positivity
  linarith [t0, t1, t2, t3, t4, t5, t6, t7, hkd, hKkd, hKk, hdk, hone, hKone, hX0, hKX0]

set_option maxHeartbeats 3200000 in
/-- **The errors.** For the sum over the positions of the other holes, all errors together are small. -/
theorem errAll_sum (hloop : LoopBound 2) (htwo : TwoHoleBound 2) : ∃ C : ℝ, 0 < C ∧ ∀ (δ κ : ℝ) (L : ℕ) [NeZero L] (l M : ℕ)
    (v : T2 L) (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ), 0 < δ → δ ≤ 1 / 2 → 0 < κ → κ ≤ δ ^ 3 →
    5 ≤ l → C * l ≤ L → 1 ≤ δ ^ 3 * l → 1 ≤ κ ^ 2 * l → δ ^ 3 * l ≤ M → (M : ℝ) ≤ 2 * δ ^ 3 * l → IsSignRule sg →
    (∀ X, Dummy X (f X)) →
    ∑ Y : Finset (T2 L), ∑ a, ∑ x, (∫ ω, errWeak (2 * κ) l v Y (amp sg f Y) a x ω ∂allMeasure _ _) ≤
      κ * l * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4 →
    (∀ Y, Integrable (fun ω => errAll δ κ l M v Y (amp sg f Y) ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, errAll δ κ l M v Y (amp sg f Y) ω ∂allMeasure _ _ ≤
      C * δ ^ 2 * kinSum sg f + C / δ ^ 3 * (holeSum sg f / (l : ℝ) ^ 5) := by
  obtain ⟨C1, hC1, k1⟩ := pair_sum hloop htwo
  obtain ⟨C2, hC2, k2⟩ := singlet_sum hloop
  obtain ⟨C3, hC3, k3⟩ := dip_sum hloop htwo
  obtain ⟨C4, hC4, k4⟩ := cross_sum
  obtain ⟨C5, hC5, k5⟩ := mean_sum hloop htwo
  obtain ⟨C7, hC7, k7⟩ := weight_sum hloop
  obtain ⟨C8, hC8, k8⟩ := noise_sum hloop htwo
  set K : ℝ := 16 + 2 * C1 + C2 + C3 + C4 + C5 + C7 + C8 with hKdef
  have hK : 0 < K := by positivity
  refine ⟨60 * K + 3, by positivity, ?_⟩
  intro δ κ L _ l M v sg f hδ hδ1 hκ hκδ hl hL hl1 hκl hM hM' hsg hf hW
  have hk := kinSum_nonneg sg f
  have hh := holeSum_nonneg sg f
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hKL : K * l ≤ L := by nlinarith
  have hle : ∀ c : ℝ, c ≤ K → c * l ≤ L := fun c hc => (mul_le_mul_of_nonneg_right hc (by linarith)).trans hKL
  have hδ3 : δ ^ 3 ≤ 1 / 8 := by
    calc δ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ = 1 / 8 := by norm_num
  have hκ4 : κ ≤ 1 / 4 := by linarith
  have hMl : M ≤ l := by
    have : (M : ℝ) ≤ l := by nlinarith
    exact_mod_cast this
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hL16 : 16 * l ≤ L := by
    have := hle 16 (by linarith)
    exact_mod_cast this
  -- the radius of the boxes
  set ρ : ℕ := ⌈δ * l⌉₊ with hρdef
  have hδl : 1 ≤ δ * l := by
    have h0 : δ ^ 3 ≤ δ := by nlinarith [sq_nonneg δ, mul_pos hδ hδ]
    nlinarith
  have hρ : δ * l ≤ ρ := Nat.le_ceil _
  have hρ' : (ρ : ℝ) ≤ 2 * δ * l := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ δ * (l : ℝ) by positivity)).le
    linarith
  have hρl : ρ ≤ l := by
    have : (ρ : ℝ) ≤ l := by nlinarith
    exact_mod_cast this
  have hρ1 : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ ρ := by linarith
    exact_mod_cast this
  have hbox : 8 * κ ^ 2 * (l : ℝ) ≤ (ρ : ℝ) ^ 2 := by
    have h1 : κ ^ 2 ≤ (δ ^ 3) ^ 2 := by gcongr
    have h2 : (δ * l) ^ 2 ≤ (ρ : ℝ) ^ 2 := by gcongr
    have h3 : 8 * (δ ^ 3) ^ 2 * (l : ℝ) ≤ (δ * l) ^ 2 := by
      have h4 : 8 * δ ^ 4 ≤ l := by
        have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
        have : δ ^ 4 = δ * δ ^ 3 := by ring
        nlinarith
      calc 8 * (δ ^ 3) ^ 2 * (l : ℝ) = (8 * δ ^ 4) * (δ ^ 2 * (l : ℝ)) := by ring
        _ ≤ l * (δ ^ 2 * (l : ℝ)) := by gcongr
        _ = (δ * l) ^ 2 := by ring
    calc 8 * κ ^ 2 * (l : ℝ) ≤ 8 * (δ ^ 3) ^ 2 * (l : ℝ) := by gcongr
      _ ≤ _ := h3.trans h2
  have hg := amp_hole sg f hf
  -- the single errors
  obtain ⟨i1, b1⟩ := k1 L l (2 * l) v sg f (by omega) (by push_cast; have := hle (2 * C1) (by linarith); linarith) hsg hf
  have s2 := fun a => k2 L l M v κ sg f a hl (hle C2 (by linarith)) hκ hκ4 hM1 hMl hsg hf
  have s3 := fun a => k3 L l v sg f a (by have := hle C3 (by linarith); nlinarith) hsg hf
  have s4 := fun Y a => k4 L l M v κ Y (amp sg f Y) a hl hL16 hκ hκ4 hκl hM1 hMl (hg Y)
  have s5 := fun a => k5 L l ρ v κ sg f a hl (hle C5 (by linarith)) hκ hκ4 hκl hρ1 hρl hbox hsg hf
  have s6 := fun Y a => self_sum l v Y (amp sg f Y) a (hg Y)
  obtain ⟨i7, b7⟩ := k7 L l v κ sg f hl (hle C7 (by linarith)) hκ hκ4 hsg hf
  have s8 := fun a => k8 L l v sg f a hl (hle C8 (by linarith)) hsg hf
  have hI := fun Y => integral_errAll (δ := δ) (κ := κ) (l := l) (M := M) (v := v) (Y := Y) (g := amp sg f Y) (i1 Y)
    (fun a => (s8 a).1 Y) (fun a => (s2 a).1 Y) (fun a => (s3 a).1 Y) (fun a => (s4 Y a).1) (fun a => (s5 a).1 Y) (fun a => (s6 Y a).1) (i7 Y)
  refine ⟨fun Y => (hI Y).1, ?_⟩
  -- the bounds with the common constant
  have hMr : (0 : ℝ) < M := by positivity
  have hρr : (0 : ℝ) < ρ := by positivity
  have hl0 : (0 : ℝ) < l := by linarith
  set k := kinSum sg f with hkdef
  set h := holeSum sg f with hhdef
  set W : Fin 2 → ℝ := fun a => ∑ Y : Finset (T2 L), ∑ x, (∫ ω, errWeak (2 * κ) l v Y (amp sg f Y) a x ω ∂allMeasure _ _)
    with hWdef
  have hWsum : ∑ a, W a ≤ κ * l * k + h / (l : ℝ) ^ 4 := by
    rw [hWdef]
    rw [Finset.sum_comm]
    exact hW
  have c1 : ∑ Y : Finset (T2 L), ∫ ω, errPair (2 * l) l v Y (amp sg f Y) ω ∂allMeasure _ _ ≤ K * (2 * (l : ℝ)) ^ 4 * k := by
    refine b1.trans ?_
    push_cast
    gcongr
    linarith
  have c2 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errSing κ l v Y (amp sg f Y) a M ω ∂allMeasure _ _ ≤
      K * ((M : ℝ) ^ 2 * k + (κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * k + h / (l : ℝ) ^ 4) := fun a =>
    (s2 a).2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have c3 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errDip l v Y (amp sg f Y) a ω ∂allMeasure _ _ ≤ K * k := fun a =>
    (s3 a).2.trans (mul_le_mul_of_nonneg_right (by linarith) hk)
  have hWn : ∀ a, 0 ≤ W a := fun a => Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun x _ =>
    integral_nonneg fun ω => errWeak_nonneg _ _ _ _ _ _ _ _
  have c4 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errCross κ l v Y (amp sg f Y) a M ω ∂allMeasure _ _ ≤
      K * (M : ℝ) ^ 2 * k + K * M * W a := by
    intro a
    refine (Finset.sum_le_sum fun Y _ => (s4 Y a).2).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : C4 * (M : ℝ) ^ 2 * k ≤ K * (M : ℝ) ^ 2 * k := by gcongr; linarith
    have h2 : C4 * M * W a ≤ K * M * W a := by
      have := hWn a
      gcongr; linarith
    exact add_le_add h1 h2
  have c5 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errMean κ l v Y (amp sg f Y) a ω ∂allMeasure _ _ ≤
      K * ((ρ : ℝ) ^ 2 * (l : ℝ) ^ 2 + κ ^ 2 * (l : ℝ) ^ 5 / (ρ : ℝ) ^ 2) * k := fun a =>
    (s5 a).2.trans (by gcongr; linarith)
  have c6 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errSelf l v Y (amp sg f Y) a ω ∂allMeasure _ _ ≤ h := fun a =>
    Finset.sum_le_sum fun Y _ => (s6 Y a).2
  have c7 : ∑ Y : Finset (T2 L), ∫ ω, errWeight κ l v Y (amp sg f Y) ω ∂allMeasure _ _ ≤ K * (l : ℝ) ^ 4 * k :=
    b7.trans (by gcongr; linarith)
  have c8 : ∀ a, ∑ Y : Finset (T2 L), ∫ ω, errNoise (2 * l) l v Y (amp sg f Y) a ω ∂allMeasure _ _ ≤ K * (l : ℝ) ^ 2 * k := fun a =>
    (s8 a).2.trans (by gcongr; linarith)
  have hsum : ∑ Y : Finset (T2 L), ∫ ω, errAll δ κ l M v Y (amp sg f Y) ω ∂allMeasure _ _ =
      κ ^ 2 / ((l : ℝ) ^ 3 * M) * ∑ Y : Finset (T2 L), ∫ ω, errPair (2 * l) l v Y (amp sg f Y) ω ∂allMeasure _ _ +
      ∑ a, (1 / ((l : ℝ) ^ 3 * M) * ∑ Y : Finset (T2 L), ∫ ω, errNoise (2 * l) l v Y (amp sg f Y) a ω ∂allMeasure _ _ +
        1 / ((l : ℝ) * M) * (∑ Y : Finset (T2 L), ∫ ω, errSing κ l v Y (amp sg f Y) a M ω ∂allMeasure _ _ +
          ∑ Y : Finset (T2 L), ∫ ω, errDip l v Y (amp sg f Y) a ω ∂allMeasure _ _ +
          ∑ Y : Finset (T2 L), ∫ ω, errCross κ l v Y (amp sg f Y) a M ω ∂allMeasure _ _) +
        1 / (l : ℝ) ^ 4 * ∑ Y : Finset (T2 L), ∫ ω, errMean κ l v Y (amp sg f Y) a ω ∂allMeasure _ _ +
        1 / (l : ℝ) ^ 6 * ∑ Y : Finset (T2 L), ∫ ω, errSelf l v Y (amp sg f Y) a ω ∂allMeasure _ _) +
      δ ^ 2 / (l : ℝ) ^ 4 * ∑ Y : Finset (T2 L), ∫ ω, errWeight κ l v Y (amp sg f Y) ω ∂allMeasure _ _ := by
    rw [Finset.sum_congr rfl fun Y _ => (hI Y).2]
    simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Finset (T2 L)))) (t := (Finset.univ : Finset (Fin 2)))]
  rw [hsum]
  have hstep : ∀ a, (1 / ((l : ℝ) ^ 3 * M) * ∑ Y : Finset (T2 L), ∫ ω, errNoise (2 * l) l v Y (amp sg f Y) a ω ∂allMeasure _ _ +
        1 / ((l : ℝ) * M) * (∑ Y : Finset (T2 L), ∫ ω, errSing κ l v Y (amp sg f Y) a M ω ∂allMeasure _ _ +
          ∑ Y : Finset (T2 L), ∫ ω, errDip l v Y (amp sg f Y) a ω ∂allMeasure _ _ +
          ∑ Y : Finset (T2 L), ∫ ω, errCross κ l v Y (amp sg f Y) a M ω ∂allMeasure _ _) +
        1 / (l : ℝ) ^ 4 * ∑ Y : Finset (T2 L), ∫ ω, errMean κ l v Y (amp sg f Y) a ω ∂allMeasure _ _ +
        1 / (l : ℝ) ^ 6 * ∑ Y : Finset (T2 L), ∫ ω, errSelf l v Y (amp sg f Y) a ω ∂allMeasure _ _) ≤
      (1 / ((l : ℝ) ^ 3 * M) * (K * (l : ℝ) ^ 2 * k) + 1 / ((l : ℝ) * M) * (K * ((M : ℝ) ^ 2 * k + (κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * k + h / (l : ℝ) ^ 4) + K * k +
          K * (M : ℝ) ^ 2 * k) +
        1 / (l : ℝ) ^ 4 * (K * ((ρ : ℝ) ^ 2 * (l : ℝ) ^ 2 + κ ^ 2 * (l : ℝ) ^ 5 / (ρ : ℝ) ^ 2) * k) + 1 / (l : ℝ) ^ 6 * h) +
        1 / ((l : ℝ) * M) * (K * M * W a) := by
    intro a
    have d1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (c2 a) (c3 a)) (c4 a))
      (show (0 : ℝ) ≤ 1 / ((l : ℝ) * M) by positivity)
    have d2 := mul_le_mul_of_nonneg_left (c5 a) (show (0 : ℝ) ≤ 1 / (l : ℝ) ^ 4 by positivity)
    have d3 := mul_le_mul_of_nonneg_left (c6 a) (show (0 : ℝ) ≤ 1 / (l : ℝ) ^ 6 by positivity)
    have d0 := mul_le_mul_of_nonneg_left (c8 a) (show (0 : ℝ) ≤ 1 / ((l : ℝ) ^ 3 * M) by positivity)
    refine (add_le_add (add_le_add (add_le_add d0 d1) d2) d3).trans (le_of_eq ?_)
    ring
  have hsumW : ∑ a : Fin 2, 1 / ((l : ℝ) * M) * (K * M * W a) = 1 / ((l : ℝ) * M) * (K * M * ∑ a, W a) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  have hA := err_arith hK hδ hδ1 hκ hκδ hl1 hM hM' hρ hρ' hk hh hWsum
  refine le_trans ?_ (hA.trans ?_)
  · refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left c1 (by positivity)) ?_) (mul_le_mul_of_nonneg_left c7 (by positivity))
    refine (Finset.sum_le_sum fun a _ => hstep a).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, hsumW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · have hd : 0 < δ ^ 3 := by positivity
    have : (4 * K + 3) / δ ^ 3 ≤ (60 * K + 3) / δ ^ 3 := by gcongr; linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ h / (l : ℝ) ^ 5 by positivity)
    linarith

end HubbardPlane
