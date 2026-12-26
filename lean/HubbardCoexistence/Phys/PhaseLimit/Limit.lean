-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseLimit.Torus
import Mathlib

/-! # Limits of approximate spin states -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseLimit

open scoped BigOperators ComplexOrder Topology
open Filter

variable {d : ℕ}

/-- Families that become translation-invariant spin states of total weight `q k` in the limit. -/
structure IsApproxState (F : ℕ → LocalFamily d) (q : ℕ → ℝ) : Prop where
  bdd : ∀ W, ∀ᶠ k in atTop, ∀ σ τ, ‖F k W σ τ‖ ≤ 1
  psd : ∀ W, ∀ᶠ k in atTop, (F k W).PosSemidef
  trace : ∀ W, Tendsto (fun k => (F k W).trace - (q k : ℂ)) atTop (𝓝 0)
  cons : ∀ {W W' : Window d} (hW : W ⊆ W') (σ τ : W → Fin 2),
    Tendsto (fun k => F k W σ τ - redMat hW σ τ (F k W')) atTop (𝓝 0)
  shift : ∀ (v : Fin d → ℤ) (W : Window d) (σ τ : shiftWindow v W → Fin 2),
    Tendsto (fun k => F k (shiftWindow v W) σ τ - F k W
      (fun i => σ ⟨i.1 + v, Finset.mem_image_of_mem _ i.2⟩)
      fun i => τ ⟨i.1 + v, Finset.mem_image_of_mem _ i.2⟩) atTop (𝓝 0)

lemma IsApproxState.comp {F : ℕ → LocalFamily d} {q : ℕ → ℝ} (h : IsApproxState F q) {f : ℕ → ℕ}
    (hf : StrictMono f) : IsApproxState (fun k => F (f k)) fun k => q (f k) where
  bdd W := hf.tendsto_atTop.eventually (h.bdd W)
  psd W := hf.tendsto_atTop.eventually (h.psd W)
  trace W := (h.trace W).comp hf.tendsto_atTop
  cons hW σ τ := (h.cons hW σ τ).comp hf.tendsto_atTop
  shift v W σ τ := (h.shift v W σ τ).comp hf.tendsto_atTop

section Limits

variable {F : ℕ → LocalFamily d} {G : LocalFamily d}

lemma tendsto_matrix (hF : LocalTendsto F G) (W : Window d) :
    Tendsto (fun k => F k W) atTop (𝓝 (G W)) :=
  tendsto_pi_nhds.mpr fun σ => tendsto_pi_nhds.mpr fun τ => hF W σ τ

lemma tendsto_functional (hF : LocalTendsto F G) {W : Window d}
    (Λ : Matrix (W → Fin 2) (W → Fin 2) ℂ →ₗ[ℂ] ℂ) :
    Tendsto (fun k => Λ (F k W)) atTop (𝓝 (Λ (G W))) :=
  ((LinearMap.continuous_of_finiteDimensional Λ).tendsto _).comp (tendsto_matrix hF W)

lemma tendsto_bondNum (hF : LocalTendsto F G) (j : Fin d) :
    Tendsto (fun k => bondNum (F k) j) atTop (𝓝 (bondNum G j)) := by
  unfold bondNum
  refine Tendsto.div_const (Complex.continuous_re.continuousAt.tendsto.comp (Tendsto.sub ?_ ?_)) 2
  · exact tendsto_functional hF (Matrix.traceLinearMap (unitBond j → Fin 2) ℂ ℂ)
  · exact tendsto_functional hF (flipTr j)

variable {q : ℕ → ℝ}

/-- The weights converge as well, and all traces of the limit are equal to the limit weight. -/
lemma IsApproxState.exists_weight (h : IsApproxState F q) (hF : LocalTendsto F G) :
    ∃ p : ℝ, Tendsto q atTop (𝓝 p) ∧ ∀ W, (G W).trace = (p : ℂ) := by
  have h1 : ∀ W, Tendsto (fun k => (q k : ℂ)) atTop (𝓝 (G W).trace) := by
    intro W
    have h2 := (tendsto_functional hF (Matrix.traceLinearMap (W → Fin 2) ℂ ℂ)).sub (h.trace W)
    simpa using h2
  have h3 : Tendsto q atTop (𝓝 (G ∅).trace.re) := by
    have := (Complex.continuous_re.tendsto _).comp (h1 ∅)
    simpa [Function.comp_def] using this
  refine ⟨_, h3, fun W => tendsto_nhds_unique (h1 W) ?_⟩
  exact (Complex.continuous_ofReal.tendsto _).comp h3

variable {p : ℝ}

/-- The normalized limit is a spin state. -/
lemma IsApproxState.isSpinState (h : IsApproxState F q) (hF : LocalTendsto F G) (hp : 0 < p)
    (ht : ∀ W, (G W).trace = (p : ℂ)) : IsSpinState fun W => (p : ℂ)⁻¹ • G W := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨fun W => ⟨?_, ?_⟩, fun W W' hW σ τ => ?_⟩
  · have h1 : (G W).PosSemidef :=
      Matrix.posSemidef_is_closed.mem_of_tendsto (tendsto_matrix hF W) (h.psd W)
    refine h1.smul ?_
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hp.le)
  · rw [Matrix.trace_smul, ht W, smul_eq_mul, inv_mul_cancel₀ hp']
  · have h1 : G W σ τ = redMat hW σ τ (G W') := sub_eq_zero.mp (tendsto_nhds_unique
      ((hF W σ τ).sub (tendsto_functional hF (redMat hW σ τ))) (h.cons hW σ τ))
    have h2 : ((p : ℂ)⁻¹ • G W) σ τ = redMat hW σ τ ((p : ℂ)⁻¹ • G W') := by
      rw [map_smul, Matrix.smul_apply, h1]
    exact h2

/-- The normalized limit is translation invariant. -/
lemma IsApproxState.isTranslationInvariant (h : IsApproxState F q) (hF : LocalTendsto F G) (c : ℂ) :
    IsTranslationInvariant fun W => c • G W := by
  intro v W σ τ
  have h1 := sub_eq_zero.mp (tendsto_nhds_unique ((hF _ σ τ).sub (hF W _ _)) (h.shift v W σ τ))
  simp only [Matrix.smul_apply]
  rw [h1]

omit F q in
lemma bondSinglet_normalized (hp : 0 < p) (ht : ∀ W, (G W).trace = (p : ℂ)) (j : Fin d) :
    bondSinglet (fun W => (p : ℂ)⁻¹ • G W) j = p⁻¹ * bondNum G j := by
  rw [bondSinglet_eq, map_smul, ← Complex.ofReal_inv, smul_eq_mul, Complex.re_ofReal_mul]
  unfold bondNum
  rw [Complex.sub_re, ht, Complex.ofReal_re]
  field_simp

end Limits

/-! ### Averages with cell weights -/

/-- Indicator of the sites whose cell belongs to `S ω`. -/
def cellWeight {L n : ℕ} [NeZero L] (l : ℕ) (S : Fin n → Finset (Fin d → Fin (L + 1))) (ω : Fin n)
    (x : Site d L) : ℝ := if torCell l x ∈ S ω then 1 else 0

section Weights

variable {L n l : ℕ} [NeZero L] {S : Fin n → Finset (Fin d → Fin (L + 1))}
variable {Ψ : Fin n → TJConf (Site d L) → ℂ}

lemma cellWeight_mem (ω : Fin n) (x : Site d L) : 0 ≤ cellWeight l S ω x ∧ cellWeight l S ω x ≤ 1 := by
  unfold cellWeight; split_ifs <;> norm_num

lemma cellWeight_shift_le {v : Fin d → ℤ} {B : ℝ}
    (hB : ((Finset.univ.filter fun x : Site d L => torCell l (x + toTorus L v) ≠ torCell l x).card : ℝ) ≤
      B) (hn : ∑ ω, nsq (Ψ ω) = 1) :
    ∑ ω, ∑ x, |cellWeight l S ω x - cellWeight l S ω (x + toTorus L v)| * nsq (Ψ ω) ≤ B := by
  have h1 : ∀ ω, ∑ x, |cellWeight l S ω x - cellWeight l S ω (x + toTorus L v)| * nsq (Ψ ω) ≤
      B * nsq (Ψ ω) := by
    intro ω
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hB) (nsq_nonneg _)
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold cellWeight
    by_cases hc : torCell l (x + toTorus L v) = torCell l x
    · simp [hc]
    · simp only [ne_eq, hc, not_false_eq_true, ite_true, Nat.cast_one]
      split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun ω _ => h1 ω).trans_eq ?_
  rw [← Finset.mul_sum, hn, mul_one]

/-- Weighted singlets of an average, compared with the singlets inside the cells. -/
lemma abs_sum_bondNum_sub_le (hL : 3 ≤ L) {B : ℝ}
    (hinj : ∀ j : Fin d, Function.Injective fun i : unitBond j => toTorus L i.1)
    (hB : ∀ j : Fin d, ((Finset.univ.filter fun x : Site d L =>
      torCell l (x + toTorus L (Pi.single j 1)) ≠ torCell l x).card : ℝ) ≤ B * (L : ℝ) ^ d)
    (hn : ∑ ω, nsq (Ψ ω) = 1) :
    |∑ j, bondNum (avgFam Ψ (cellWeight l S)) j -
      ((L : ℝ) ^ d)⁻¹ * ∑ ω, ∑ i ∈ S ω, cellSinglets l i (Ψ ω)| ≤ d * B := by
  have hV : (0 : ℝ) < (L : ℝ) ^ d := vol_pos
  have h1 : ∑ j, bondNum (avgFam Ψ (cellWeight l S)) j = ((L : ℝ) ^ d)⁻¹ * ∑ ω, ∑ j, ∑ x,
      cellWeight l S ω x * Crossover.sngl x (x + Pi.single j 1) (Ψ ω) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => bondNum_avgFam j (hinj j)
  have h2 : ∀ ω, |∑ j, ∑ x, cellWeight l S ω x * Crossover.sngl x (x + Pi.single j 1) (Ψ ω) -
      ∑ i ∈ S ω, cellSinglets l i (Ψ ω)| ≤ d * (B * (L : ℝ) ^ d) * nsq (Ψ ω) := by
    intro ω
    refine (sum_cells_singlets hL l (S ω) (Ψ ω)).trans
      (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _))
    exact (Finset.sum_le_sum fun j _ => hB j).trans_eq (by simp)
  rw [h1, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hV.le)]
  have h3 := (Finset.abs_sum_le_sum_abs (fun ω => ∑ j, ∑ x, cellWeight l S ω x *
    Crossover.sngl x (x + Pi.single j 1) (Ψ ω) - ∑ i ∈ S ω, cellSinglets l i (Ψ ω)) Finset.univ).trans
    (Finset.sum_le_sum fun ω _ => h2 ω)
  rw [← Finset.mul_sum, hn, mul_one] at h3
  calc _ ≤ ((L : ℝ) ^ d)⁻¹ * (d * (B * (L : ℝ) ^ d)) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hV.le)
    _ = d * B := by field_simp

end Weights

/-- Different points of a window stay different on a large torus. -/
lemma exists_toTorus_injective (W : Window d) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → Function.Injective fun i : W => toTorus L i.1 := by
  refine ⟨(∑ x ∈ W, ∑ y ∈ W, ∑ j, (x j - y j).natAbs) + 1, fun L hL i k h => Subtype.ext ?_⟩
  funext j
  have h1 : ((i.1 j : ℤ) : ZMod L) = (k.1 j : ℤ) := congrFun h j
  have h2 : (L : ℤ) ∣ i.1 j - k.1 j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h1, sub_self]
  have h3 : (i.1 j - k.1 j).natAbs ≤ ∑ x ∈ W, ∑ y ∈ W, ∑ j, (x j - y j).natAbs :=
    calc (i.1 j - k.1 j).natAbs ≤ ∑ j, (i.1 j - k.1 j).natAbs :=
          Finset.single_le_sum (f := fun j => (i.1 j - k.1 j).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
      _ ≤ ∑ y ∈ W, ∑ j, (i.1 j - y j).natAbs :=
          Finset.single_le_sum (f := fun y => ∑ j, (i.1 j - y j).natAbs) (fun _ _ => Nat.zero_le _) k.2
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y ∈ W, ∑ j, (x j - y j).natAbs)
          (fun _ _ => Nat.zero_le _) i.2
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h2 (by rw [Int.abs_eq_natAbs]; omega))

lemma eventually_injective {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (W : Window d) :
    ∀ᶠ k in atTop, Function.Injective fun i : W => toTorus (L k) i.1 := by
  obtain ⟨L₀, h⟩ := exists_toTorus_injective W
  exact (hL.eventually_ge_atTop L₀).mono fun k hk => h _ hk

/-- The cell averages of a sequence of ensembles with few vacancies form an approximate state. -/
lemma isApproxState_avgFam {L l n : ℕ → ℕ} [ne : ∀ k, NeZero (L k)]
    {Ψ : ∀ k, Fin (n k) → TJConf (Site d (L k)) → ℂ}
    {S : ∀ k, Fin (n k) → Finset (Fin d → Fin (L k + 1))} {η q : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop) (hl : ∀ k, 1 ≤ l k)
    (hlL : ∀ k, l k ≤ L k) (hlη : ∀ k, 1 / (l k : ℝ) ≤ η k)
    (hn : ∀ k, ∑ ω, nsq (Ψ k ω) = 1)
    (hvac : ∀ k, ∑ ω, ∑ x, vacProb x (Ψ k ω) ≤ η k * (L k : ℝ) ^ d)
    (hq : ∀ k, ∑ ω, ∑ x, cellWeight (l k) (S k) ω x * nsq (Ψ k ω) = q k * (L k : ℝ) ^ d) :
    IsApproxState (fun k => avgFam (Ψ k) (cellWeight (l k) (S k))) q := by
  have hzero : ∀ c : ℝ, Tendsto (fun k => c * η k) atTop (𝓝 0) := fun c => by
    simpa using hη.const_mul c
  refine ⟨fun W => ?_, fun W => ?_, fun W => ?_, fun {W W'} hW σ τ => ?_, fun v W σ τ => ?_⟩
  · exact (eventually_injective hL W).mono fun k hk σ τ =>
      norm_avgFam_le hk (fun ω x => cellWeight_mem ω x) (hn k) σ τ
  · exact (eventually_injective hL W).mono fun k hk =>
      avgFam_posSemidef hk fun ω x => (cellWeight_mem ω x).1
  · exact squeeze_zero_norm' ((eventually_injective hL W).mono fun k hk =>
      norm_trace_avgFam_sub_le hk (fun ω x => cellWeight_mem ω x) (hvac k) (hq k)) (hzero _)
  · exact squeeze_zero_norm' ((eventually_injective hL W').mono fun k hk =>
      norm_avgFam_sub_redMat_le hW hk (fun ω x => cellWeight_mem ω x) (hvac k) σ τ) (hzero _)
  · obtain ⟨C, hC, hleave⟩ := card_leave_cell d
    refine squeeze_zero_norm' ?_ (hzero (C * ∑ j, |(v j : ℝ)|))
    filter_upwards [eventually_injective hL W, eventually_injective hL (shiftWindow v W)] with k h1 h2
    have h3 := hleave (L k) (l k) v (hl k) (hlL k)
    have h4 : (0 : ℝ) < (L k : ℝ) ^ d := vol_pos
    refine norm_avgFam_shift_sub_le h2 h1 (cellWeight_shift_le (h3.trans ?_) (hn k)) σ τ
    have h5 : 0 ≤ C * ∑ j, |(v j : ℝ)| := mul_nonneg hC.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc C * (∑ j, |(v j : ℝ)|) * (L k : ℝ) ^ d / l k =
          C * (∑ j, |(v j : ℝ)|) * (1 / (l k : ℝ)) * (L k : ℝ) ^ d := by ring
      _ ≤ C * (∑ j, |(v j : ℝ)|) * η k * (L k : ℝ) ^ d := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlη k) h5) h4.le

/-- The singlets of the cell averages of a sequence of ensembles. -/
lemma tendsto_sum_bondNum {L l n : ℕ → ℕ} [ne : ∀ k, NeZero (L k)]
    {Ψ : ∀ k, Fin (n k) → TJConf (Site d (L k)) → ℂ}
    {S : ∀ k, Fin (n k) → Finset (Fin d → Fin (L k + 1))} {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop) (hl : ∀ k, 1 ≤ l k)
    (hlL : ∀ k, l k ≤ L k) (hlη : ∀ k, 1 / (l k : ℝ) ≤ η k)
    (hn : ∀ k, ∑ ω, nsq (Ψ k ω) = 1) :
    Tendsto (fun k => ∑ j, bondNum (avgFam (Ψ k) (cellWeight (l k) (S k))) j -
      ((L k : ℝ) ^ d)⁻¹ * ∑ ω, ∑ i ∈ S k ω, cellSinglets (l k) i (Ψ k ω)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hleave⟩ := card_leave_cell d
  have hzero : Tendsto (fun k => (d * C) * η k) atTop (𝓝 0) := by simpa using hη.const_mul (d * C)
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [hL.eventually_ge_atTop 3,
    eventually_all.mpr fun j : Fin d => eventually_injective hL (unitBond j)] with k h1 h2
  rw [Real.norm_eq_abs, mul_assoc]
  refine abs_sum_bondNum_sub_le h1 h2 (fun j => ?_) (hn k)
  have h3 := hleave (L k) (l k) (Pi.single j 1) (hl k) (hlL k)
  have h4 : (0 : ℝ) < (L k : ℝ) ^ d := vol_pos
  have h5 : ∑ i, |((Pi.single j 1 : Fin d → ℤ) i : ℝ)| = 1 := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [h5, mul_one] at h3
  refine h3.trans ?_
  calc C * (L k : ℝ) ^ d / l k = C * (1 / (l k : ℝ)) * (L k : ℝ) ^ d := by ring
    _ ≤ C * η k * (L k : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlη k) hC.le) h4.le

end HubbardCoexistence.Phys.PhaseLimit
