-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.LineLoc

/-! # Good pairs (Lemma F.1) -/

@[expose] public section

noncomputable section

namespace HubbardPlane.Ln

open HubbardDoping.Spin HubbardDoping.Body Finset
open scoped ComplexConjugate

lemma chiP_smul {z : ℂ} (hz : ‖z‖ = 1) (χ : Fin 2 → ℂ) : chiP (z • χ) = chiP χ := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  ext i j
  simp only [chiP, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, RCLike.star_def, map_mul]
  linear_combination (χ i * conj (χ j)) * h

namespace Dat

variable {L : ℕ} [NeZero L] {d : Dat L}

/-- The complex conjugate directions and `F = χ̄ g`. -/
def cb (d : Dat L) (x : T2 L) : Fin 2 → ℂ := cbar d.l d.v d.ω x
def Fg (d : Dat L) (x : T2 L) (i : Fin 2) : ℂ := cbar d.l d.v d.ω x i * d.g x

omit [NeZero L] in
lemma cb_eq (x : T2 L) : d.cb x = cj (dirc d.ω (cellIdx d.l d.v x)) := rfl

lemma cb_unit (x : T2 L) : ip (d.cb x) (d.cb x) = 1 := by rw [cb_eq]; exact cj_unit (dirc_unit _ _)

omit [NeZero L] in
/-- The direction of the cell of a site, with the phase of the window. -/
lemma V_own (z : T2 L) (i : ℕ) (e : Bool) (h1 : d.wc (stp d.a z i) e = cellIdx d.l d.v (stp d.a z i))
    (h2 : fph d.l d.v d.ω d.a (stp d.a z i) e = 1) :
    chiP (cj (d.V z i e)) = chiP (d.cb (stp d.a z i)) ∧ ∀ j, cj (d.V z i e) j * d.gh z i = d.Fg (stp d.a z i) j := by
  have hu : conj (d.U z i) * d.U z i = 1 := by rw [Complex.conj_mul', d.U_unit]; norm_num
  have e : cj (d.V z i e) = conj (d.U z i) • d.cb (stp d.a z i) := by
    funext j
    unfold V q
    rw [h1, h2, cb_eq]
    simp [cj]
  refine ⟨by rw [e, chiP_smul (by rw [RCLike.norm_conj, d.U_unit])], fun j => ?_⟩
  rw [e]
  simp only [Pi.smul_apply, smul_eq_mul, gh, Fg, cb]
  linear_combination (cbar d.l d.v d.ω (stp d.a z i) j * d.g (stp d.a z i)) * hu

/-- **The estimate for one pair.** -/
theorem good_point (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : T2 L) (s : ℕ)
    (hclose : ∀ i ≤ s, ∀ j ≤ s, ∀ e e', ‖d.V x i e - d.V x j e'‖ ≤ δ / 2) :
    formXY δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤
      (1 + 2 * δ) * ((∑ i ∈ range s, d.dg (stp d.a x i) +
          (δ * (∑ i ∈ range s, d.dg (stp d.a x i) + ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i)) +
            2 * ∑ i ∈ range s, d.er (stp d.a x i) + 6 * (d.jn x + d.nn x) + 6 * (d.jn (stp d.a x s) + d.nn (stp d.a x s)))) ^ 2 +
        alpha0 * (∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i) +
          (δ * (∑ i ∈ range s, d.dg (stp d.a x i) + ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i)) +
            2 * ∑ i ∈ range s, d.er (stp d.a x i) + 6 * (d.jn x + d.nn x) + 6 * (d.jn (stp d.a x s) + d.nn (stp d.a x s)))) ^ 2) := by
  have hl1 : 1 ≤ d.l := by omega
  obtain ⟨e0, h01, h02⟩ := own_cell hl1 hL d.v d.ω d.a (stp d.a x 0)
  obtain ⟨es, hs1, hs2⟩ := own_cell hl1 hL d.v d.ω d.a (stp d.a x s)
  choose E hE1 hE2 using fun i => Th_step hl hL x i
  set S1 := ∑ i ∈ range s, d.dg (stp d.a x i) with hS1
  set S2 := ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i) with hS2
  set S3 := ∑ i ∈ range s, d.er (stp d.a x i) with hS3
  have hS10 : 0 ≤ S1 := sum_nonneg fun _ _ => d.dg_nonneg _
  have hS20 : 0 ≤ S2 := sum_nonneg fun _ _ => div_nonneg (d.jn_nonneg _) (d.el_nonneg _)
  have hS30 : 0 ≤ S3 := sum_nonneg fun _ _ => er_nonneg d _
  set χ' := d.V x s es with hχ'
  set c : ℕ → ℂ := fun i => ((1 / d.el (stp d.a x i) : ℝ) : ℂ) * (d.U x i ^ 3 * d.jl (stp d.a x i)) with hc
  have hcn : ∀ i, ‖c i‖ = d.jn (stp d.a x i) / d.el (stp d.a x i) := by
    intro i
    have := d.el_nonneg (stp d.a x i)
    simp only [hc]
    rw [norm_mul, norm_mul, norm_pow, d.U_unit, jl_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  set R : ℕ → Fin 2 → ℂ := fun i => (d.gh x (i + 1) - d.gh x i) • (d.U x i • d.av (stp d.a x i) - χ') +
    c i • perp (d.V x i true - χ') + E i with hR
  -- the size of the errors of the steps
  have hRn : ∀ i ∈ range s, ‖R i‖ ≤ δ / 2 * d.dg (stp d.a x i) + δ / 2 * (d.jn (stp d.a x i) / d.el (stp d.a x i)) + d.er (stp d.a x i) := by
    intro i hi
    have hi' : i ≤ s := (mem_range.1 hi).le
    have hth := th_mem hl hL (stp d.a x i)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (hE1 i))
    · rw [norm_smul, gh_step, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (d.dg_nonneg _)
      have e : d.U x i • d.av (stp d.a x i) - χ' = ((d.th (stp d.a x i) : ℝ) : ℂ) • (d.V x i false - χ') +
          ((1 - d.th (stp d.a x i) : ℝ) : ℂ) • (d.V x i true - χ') := by
        unfold av V; push_cast; module
      rw [e]
      exact convex_norm hth.1 hth.2 (hclose i hi' s le_rfl false es) (hclose i hi' s le_rfl true es)
    · rw [norm_smul, hcn, norm_perp, mul_comm]
      exact mul_le_mul_of_nonneg_right (hclose i hi' s le_rfl true es) (div_nonneg (d.jn_nonneg _) (d.el_nonneg _))
  -- the sum of the steps
  have hsum : d.Th x s - d.Th x 0 = (d.gh x s - d.gh x 0) • χ' + (∑ i ∈ range s, c i) • perp χ' + ∑ i ∈ range s, R i := by
    rw [← sum_range_sub (d.Th x) s, ← sum_range_sub (d.gh x) s, sum_smul, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hE2 i]
    simp only [hR, hc]
    rw [← perp_sub]
    module
  have hP0 := Th_sub_Ph hl hL x 0 e0
  have hPs := Th_sub_Ph hl hL x s es
  rw [stp_zero] at hP0
  set Et : Fin 2 → ℂ := ∑ i ∈ range s, R i - (d.Th x s - d.Ph x s es) + (d.Th x 0 - d.Ph x 0 e0) with hEt
  have hrel : d.Ph x s es - d.Ph x 0 e0 = (d.gh x s - d.gh x 0) • χ' + (∑ i ∈ range s, c i) • perp χ' + Et := by
    have : d.Ph x s es - d.Ph x 0 e0 = (d.Th x s - d.Th x 0) - (d.Th x s - d.Ph x s es) + (d.Th x 0 - d.Ph x 0 e0) := by abel
    rw [this, hsum, hEt]; abel
  have hEn : ‖Et‖ ≤ δ / 2 * (S1 + S2) + S3 + (2 * d.jn x + 2 * d.nn x) + (2 * d.jn (stp d.a x s) + 2 * d.nn (stp d.a x s)) := by
    have h1 : ‖∑ i ∈ range s, R i‖ ≤ δ / 2 * (S1 + S2) + S3 := by
      refine (norm_sum_le _ _).trans ((sum_le_sum hRn).trans (le_of_eq ?_))
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    have h2 := norm_add_le (∑ i ∈ range s, R i - (d.Th x s - d.Ph x s es)) (d.Th x 0 - d.Ph x 0 e0)
    have h3 := norm_sub_le (∑ i ∈ range s, R i) (d.Th x s - d.Ph x s es)
    linarith
  have hj : ‖∑ i ∈ range s, c i‖ ≤ S2 := (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => hcn i))
  have hgd : ‖d.gh x s - d.gh x 0‖ ≤ S1 := by
    have := gh_path (d := d) x (Nat.zero_le s)
    rwa [← range_eq_Ico] at this
  have hn0 : ‖d.U x 0 ^ 3 * d.nl (stp d.a x 0) e0 (stp d.a x 0)‖ ≤ d.nn x := by
    rw [norm_mul, norm_pow, d.U_unit, one_pow, one_mul, stp_zero]; exact d.nl_le x e0
  have hns : ‖d.U x s ^ 3 * d.nl (stp d.a x s) es (stp d.a x s)‖ ≤ d.nn (stp d.a x s) := by
    rw [norm_mul, norm_pow, d.U_unit, one_pow, one_mul]; exact d.nl_le _ es
  have main := good_form hδ hδ1 (d.V_unit x 0 e0) (d.V_unit x s es) (hclose 0 (Nat.zero_le _) s le_rfl e0 es)
    (d.gh x 0) (d.gh x s) _ _ (∑ i ∈ range s, c i) Et hrel
  obtain ⟨a1, a2⟩ := V_own x 0 e0 h01 h02
  obtain ⟨b1, b2⟩ := V_own x s es hs1 hs2
  rw [stp_zero] at a1 a2
  have hv : (fun i => cj (d.V x s es) i * d.gh x s - cj (d.V x 0 e0) i * d.gh x 0) = d.Fg (stp d.a x s) - d.Fg x := by
    funext i; rw [a2, b2]; rfl
  rw [a1, b1, hv] at main
  refine main.trans ?_
  have ha : (0 : ℝ) ≤ alpha0 := by unfold alpha0; norm_num
  have p1 := d.jn_nonneg x
  have p2 := d.nn_nonneg x
  have p3 := d.jn_nonneg (stp d.a x s)
  have p4 := d.nn_nonneg (stp d.a x s)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ha)) (by linarith)
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith

/-- The errors go into the constants. -/
lemma absorb {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {p r p' R e : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hR0 : 0 ≤ R) (hpp : 0 ≤ p') (he : 0 ≤ e)
    (h : p' + R ≤ 3 * δ * (p + r) + e) :
    (1 + 2 * δ) * ((p + p' + R) ^ 2 + alpha0 * (r + R) ^ 2) ≤ (1 + 1000 * δ) * (p ^ 2 + alpha0 * r ^ 2) + 100 / δ * e ^ 2 := by
  have h0 : ∀ w : ℝ, 0 ≤ w → ∀ y, 0 ≤ y → y ≤ 3 * δ * (p + r) + e →
      (w + y) ^ 2 ≤ (1 + δ) * w ^ 2 + 72 * δ * (p ^ 2 + r ^ 2) + 4 / δ * e ^ 2 := by
    intro w hw y hy hy2
    have h1 : 2 * w * y ≤ δ * w ^ 2 + y ^ 2 / δ := by
      have : 0 ≤ (δ * w - y) ^ 2 / δ := by positivity
      have e1 : (δ * w - y) ^ 2 / δ = δ * w ^ 2 - 2 * w * y + y ^ 2 / δ := by field_simp; ring
      linarith
    have h2 : y ^ 2 ≤ 36 * δ ^ 2 * (p ^ 2 + r ^ 2) + 2 * e ^ 2 := by
      have : y ^ 2 ≤ (3 * δ * (p + r) + e) ^ 2 := by gcongr
      nlinarith [sq_nonneg (3 * δ * (p + r) - e), mul_nonneg (sq_nonneg δ) (sq_nonneg (p - r))]
    have h3 : y ^ 2 ≤ y ^ 2 / δ := by rw [le_div_iff₀ hδ]; nlinarith [sq_nonneg y]
    have h4 : y ^ 2 / δ ≤ 36 * δ * (p ^ 2 + r ^ 2) + 2 / δ * e ^ 2 := by
      rw [div_le_iff₀ hδ]
      have : (36 * δ * (p ^ 2 + r ^ 2) + 2 / δ * e ^ 2) * δ = 36 * δ ^ 2 * (p ^ 2 + r ^ 2) + 2 * e ^ 2 := by field_simp
      rw [this]; exact h2
    have e2 : (4 : ℝ) / δ * e ^ 2 = 2 * (2 / δ * e ^ 2) := by ring
    rw [e2]
    nlinarith
  have h1 := h0 p hp (p' + R) (by linarith) h
  have h2 := h0 r hr R hR0 (by linarith)
  rw [← add_assoc] at h1
  have hed : 0 ≤ e ^ 2 / δ := by positivity
  have e3 : (4 : ℝ) / δ * e ^ 2 = 4 * (e ^ 2 / δ) := by ring
  have e4 : (100 : ℝ) / δ * e ^ 2 = 100 * (e ^ 2 / δ) := by ring
  rw [e3] at h1 h2
  rw [e4]
  unfold alpha0
  have hP := sq_nonneg p
  have hQ := sq_nonneg r
  have key : (p + p' + R) ^ 2 + 0.466 * (r + R) ^ 2 ≤ (1 + δ) * (p ^ 2 + 0.466 * r ^ 2) + 106 * δ * (p ^ 2 + r ^ 2) + 6 * (e ^ 2 / δ) := by
    nlinarith [mul_nonneg hδ.le (add_nonneg hP hQ)]
  have key2 : (1 + δ) * (p ^ 2 + 0.466 * r ^ 2) + 106 * δ * (p ^ 2 + r ^ 2) + 6 * (e ^ 2 / δ) ≤
      (1 + 229 * δ) * (p ^ 2 + 0.466 * r ^ 2) + 6 * (e ^ 2 / δ) := by
    nlinarith [mul_nonneg hδ.le hP, mul_nonneg hδ.le hQ]
  have h5 : 0 ≤ p ^ 2 + 0.466 * r ^ 2 := by positivity
  calc _ ≤ (1 + 2 * δ) * ((1 + 229 * δ) * (p ^ 2 + 0.466 * r ^ 2) + 6 * (e ^ 2 / δ)) :=
        mul_le_mul_of_nonneg_left (key.trans key2) (by linarith)
    _ ≤ _ := by
        have h6 : (1 + 2 * δ) * (1 + 229 * δ) ≤ 1 + 1000 * δ := by nlinarith
        have h7 := mul_le_mul_of_nonneg_right h6 h5
        have h8 : (1 + 2 * δ) * (6 * (e ^ 2 / δ)) ≤ 100 * (e ^ 2 / δ) := by nlinarith
        nlinarith

/-- The local energy at the ends of a pair. -/
def hW (d : Dat L) (x : T2 L) : ℝ := (d.l : ℝ) ^ 2 * d.jW x ^ 2 + d.nW x ^ 2

omit [NeZero L] in
lemma hW_nonneg (x : T2 L) : 0 ≤ d.hW x := by unfold hW; positivity

lemma jn_nn_sq (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) {x : T2 L} (hw : d.WW x) : (d.jn x + d.nn x) ^ 2 ≤ 8 * d.hW x := by
  have h := jn_nn_le hl hL hw
  have h0 := add_nonneg (d.jn_nonneg x) (d.nn_nonneg x)
  calc _ ≤ (2 * d.l * d.jW x + d.nW x) ^ 2 := by gcongr
    _ ≤ _ := by unfold hW; nlinarith [sq_nonneg (2 * d.l * d.jW x - d.nW x), sq_nonneg (d.nW x)]

private lemma six_sq (p t n k : ℝ) {e f h h' : ℝ} (h1 : e ^ 2 ≤ 8 * h) (h2 : f ^ 2 ≤ 8 * h') :
    (2 * p + 4 * t + 2 * n + 2 * k + 6 * e + 6 * f) ^ 2 ≤ 2000 * (p ^ 2 + t ^ 2 + n ^ 2 + k ^ 2 + h + h') := by
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 6))) (f := ![2 * p, 4 * t, 2 * n, 2 * k, 6 * e, 6 * f])
  simp only [card_univ, Fintype.card_fin, Fin.sum_univ_six, Matrix.cons_val, Nat.cast_ofNat] at cs
  have e1 : 6 * ((2 * p) ^ 2 + (4 * t) ^ 2 + (2 * n) ^ 2 + (2 * k) ^ 2 + (6 * e) ^ 2 + (6 * f) ^ 2) =
      24 * p ^ 2 + 96 * t ^ 2 + 24 * n ^ 2 + 24 * k ^ 2 + 216 * e ^ 2 + 216 * f ^ 2 := by ring
  rw [e1] at cs
  linarith [sq_nonneg p, sq_nonneg t, sq_nonneg n, sq_nonneg k, sq_nonneg e, sq_nonneg f]

/-- The estimate for one pair in a good window, with the local energies. -/
theorem good_point_two (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκδ : d.κ ≤ δ) (x : T2 L) (s : ℕ) (hgood : d.Good δ x s) :
    formXY δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤
      (1 + 1000 * δ) * ((∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 + alpha0 * (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
        200000 / δ * ((∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.tn (stp d.a x i)) ^ 2 +
          (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 + d.hW x + d.hW (stp d.a x s)) := by
  obtain ⟨g1, g2, g3⟩ := hgood
  have hdr : ∀ i < s, ¬d.Dr (stp d.a x i) := by
    intro i hi
    have := g1 (4 * d.l + i) (by omega)
    rwa [stp_bk_add] at this
  have hww : ∀ i ≤ s, d.WW (stp d.a x i) := by
    intro i hi
    have := ww_of_window hl hL hb (bk d.a x (4 * d.l)) (s + 8 * d.l) g1 (4 * d.l + i) (by omega) (by omega)
    rwa [stp_bk_add] at this
  have hw0 : d.WW x := by have := hww 0 (Nat.zero_le _); rwa [stp_zero] at this
  refine (good_point hl hL hδ hδ1 x s g3).trans ?_
  have a1 : ∑ i ∈ range s, d.dg (stp d.a x i) ≤ ∑ i ∈ range s, d.gS (stp d.a x i) + ∑ i ∈ range s, d.gW (stp d.a x i) := by
    rw [← sum_add_distrib]; exact sum_le_sum fun i hi => dg_le (hdr i (mem_range.1 hi))
  have a2 : ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i) = ∑ i ∈ range s, d.jW (stp d.a x i) := by
    refine sum_congr rfl fun i hi => ?_
    unfold jW; rw [ite_eq_left (hww i (mem_range.1 hi).le)]
  have a3 : ∑ i ∈ range s, d.er (stp d.a x i) ≤ δ * ∑ i ∈ range s, d.jW (stp d.a x i) + 2 * ∑ i ∈ range s, d.tn (stp d.a x i) +
      ∑ i ∈ range s, d.nS (stp d.a x i) + ∑ i ∈ range s, d.nK (stp d.a x i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i hi => er_le hl hL hκ hκδ (hdr i (mem_range.1 hi)) (hww i (mem_range.1 hi).le)
  have b1 := jn_nn_sq hl hL hw0
  have b2 := jn_nn_sq hl hL (hww s le_rfl)
  have c1 := add_nonneg (d.jn_nonneg x) (d.nn_nonneg x)
  have c2 := add_nonneg (d.jn_nonneg (stp d.a x s)) (d.nn_nonneg (stp d.a x s))
  have c3 : 0 ≤ ∑ i ∈ range s, d.er (stp d.a x i) := sum_nonneg fun _ _ => er_nonneg d _
  have c4 : 0 ≤ ∑ i ∈ range s, d.dg (stp d.a x i) := sum_nonneg fun _ _ => d.dg_nonneg _
  have c5 : 0 ≤ ∑ i ∈ range s, d.gS (stp d.a x i) := sum_nonneg fun _ _ => d.gS_nonneg _
  have c6 : 0 ≤ ∑ i ∈ range s, d.gW (stp d.a x i) := sum_nonneg fun _ _ => d.gW_nonneg _
  have c7 : 0 ≤ ∑ i ∈ range s, d.jW (stp d.a x i) := sum_nonneg fun _ _ => d.jW_nonneg _
  have c8 : 0 ≤ ∑ i ∈ range s, d.tn (stp d.a x i) := sum_nonneg fun _ _ => d.tn_nonneg _
  have c9 : 0 ≤ ∑ i ∈ range s, d.nS (stp d.a x i) := sum_nonneg fun _ _ => d.nS_nonneg _
  have c10 : 0 ≤ ∑ i ∈ range s, d.nK (stp d.a x i) := sum_nonneg fun _ _ => d.nK_nonneg _
  rw [a2]
  generalize ∑ i ∈ range s, d.dg (stp d.a x i) = D at *
  generalize ∑ i ∈ range s, d.er (stp d.a x i) = Er at *
  generalize ∑ i ∈ range s, d.gS (stp d.a x i) = P at *
  generalize ∑ i ∈ range s, d.gW (stp d.a x i) = P' at *
  generalize ∑ i ∈ range s, d.jW (stp d.a x i) = J at *
  generalize ∑ i ∈ range s, d.tn (stp d.a x i) = T at *
  generalize ∑ i ∈ range s, d.nS (stp d.a x i) = NS at *
  generalize ∑ i ∈ range s, d.nK (stp d.a x i) = NK at *
  generalize d.jn x + d.nn x = e0 at *
  generalize d.jn (stp d.a x s) + d.nn (stp d.a x s) = e1 at *
  have hD : δ * (D + J) ≤ δ * (P + J) + P' := by nlinarith
  have habs := absorb hδ hδ1 (p := P) (r := J) (p' := P') (R := δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)
    (e := 2 * P' + 4 * T + 2 * NS + 2 * NK + 6 * e0 + 6 * e1) c5 c7 (by positivity) c6 (by positivity)
    (by nlinarith [mul_nonneg hδ.le c5, mul_nonneg hδ.le c7])
  have ha : (0 : ℝ) ≤ alpha0 := by unfold alpha0; norm_num
  have hstep : (1 + 2 * δ) * ((D + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2 + alpha0 * (J + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2) ≤
      (1 + 2 * δ) * ((P + P' + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2 +
        alpha0 * (J + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2) := by
    gcongr
  refine hstep.trans (habs.trans (add_le_add le_rfl ?_))
  have hsq := six_sq P' T NS NK b1 b2
  calc 100 / δ * _ ≤ 100 / δ * (2000 * (P' ^ 2 + T ^ 2 + NS ^ 2 + NK ^ 2 + d.hW x + d.hW (stp d.a x s))) := by gcongr
    _ = _ := by ring

end Dat

end HubbardPlane.Ln
