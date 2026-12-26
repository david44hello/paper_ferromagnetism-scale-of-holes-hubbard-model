-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.LineVec
public import HubbardPlane.Body.LineGeo

/-! # The vector that telescopes along a line (Appendix F)

All quantities at a site are formed with the phases `fph`, which do not depend on a window. Along a window that begins at `z` the
phase of the cell of the site with the number `i` is `U z i`. The vector `tl` is the interpolation `Ψ̃` of the paper, and
`U² tl` telescopes. -/

@[expose] public section

noncomputable section

namespace HubbardPlane.Ln

open HubbardDoping.Spin HubbardDoping.Body
open scoped ComplexConjugate

/-- All data for one label and one direction. -/
structure Dat (L : ℕ) where
  l : ℕ
  b : ℕ
  κ : ℝ
  v : T2 L
  Y : Finset (T2 L)
  ω : T2 L → Label (T2 L)
  a : Fin 2
  g : T2 L → ℂ
  N : T2 L → T2 L → ℂ

namespace Dat

variable {L : ℕ} [NeZero L] (d : Dat L)

/-- The phase of the bond from `x` to `x + e_a`. -/
def bp (x : T2 L) : ℂ := bondPhase d.l d.v d.ω d.a x
/-- The cell on the left or on the right side of the wall of `x`. -/
def wc (x : T2 L) (e : Bool) : T2 L := wallCell d.l d.v d.a x e
def q (x : T2 L) (e : Bool) : Fin 2 → ℂ := fph d.l d.v d.ω d.a x e • dirc d.ω (d.wc x e)
def nl (x : T2 L) (e : Bool) (y : T2 L) : ℂ := fph d.l d.v d.ω d.a x e ^ 2 * d.N (d.wc x e) y
def psi (x : T2 L) (e : Bool) : Fin 2 → ℂ := psiV (d.q x e) (d.g x) (d.nl x e x)
/-- The length of the interval of `x`, and the weight of the left cell at the end of the bond. -/
def el (x : T2 L) : ℝ := (ellv d.l d.v d.a x : ℝ)
def eta (x : T2 L) : ℝ := 1 - (idx d.l d.v d.a x : ℝ) / d.el x
def th (x : T2 L) : ℝ := 1 - ((idx d.l d.v d.a x : ℝ) + 1) / d.el x
def tl (x : T2 L) : Fin 2 → ℂ := ((d.eta x : ℝ) : ℂ) • d.psi x false + ((1 - d.eta x : ℝ) : ℂ) • d.psi x true
def jl (x : T2 L) : ℂ := jmp (d.q x false) (d.q x true) (d.g x) (d.nl x false x) (d.nl x true x)
def av (x : T2 L) : Fin 2 → ℂ := ((d.th x : ℝ) : ℂ) • d.q x false + ((1 - d.th x : ℝ) : ℂ) • d.q x true

/-- The sizes of the jump, of `N`, of the changes of `N` and `g` on the bond, and `t^{1/2}` at the wall of `x`. -/
def jn (x : T2 L) : ℝ := ‖jumpOf d.ω d.g d.N (d.wc x false) (d.wc x true) x‖
def nn (x : T2 L) : ℝ := ‖d.N (d.wc x false) x‖ + ‖d.N (d.wc x true) x‖
def dn (x : T2 L) : ℝ := ‖d.N (d.wc x false) (x + ee d.a) - d.bp x * d.N (d.wc x false) x‖ +
  ‖d.N (d.wc x true) (x + ee d.a) - d.bp x * d.N (d.wc x true) x‖
def dg (x : T2 L) : ℝ := ‖d.g (x + ee d.a) - d.bp x * d.g x‖
def tq (x : T2 L) : ℝ := ‖det2 (dirc d.ω (d.wc x false)) (dirc d.ω (d.wc x true))‖

/-- The phase of the cell of the site with the number `i` in the window that begins at `z`. -/
def U (z : T2 L) : ℕ → ℂ
  | 0 => 1
  | i + 1 => U z i * conj (d.bp (stp d.a z i))

def gh (z : T2 L) (i : ℕ) : ℂ := d.U z i * d.g (stp d.a z i)
def Th (z : T2 L) (i : ℕ) : Fin 2 → ℂ := d.U z i ^ 2 • d.tl (stp d.a z i)
def V (z : T2 L) (i : ℕ) (e : Bool) : Fin 2 → ℂ := d.U z i • d.q (stp d.a z i) e

omit [NeZero L] in
lemma jn_nonneg (x : T2 L) : 0 ≤ d.jn x := norm_nonneg _
omit [NeZero L] in
lemma nn_nonneg (x : T2 L) : 0 ≤ d.nn x := add_nonneg (norm_nonneg _) (norm_nonneg _)
omit [NeZero L] in
lemma dn_nonneg (x : T2 L) : 0 ≤ d.dn x := add_nonneg (norm_nonneg _) (norm_nonneg _)
omit [NeZero L] in
lemma dg_nonneg (x : T2 L) : 0 ≤ d.dg x := norm_nonneg _
omit [NeZero L] in
lemma tq_nonneg (x : T2 L) : 0 ≤ d.tq x := norm_nonneg _
omit [NeZero L] in
lemma el_nonneg (x : T2 L) : 0 ≤ d.el x := Nat.cast_nonneg _

omit [NeZero L] in
lemma U_unit (z : T2 L) (i : ℕ) : ‖d.U z i‖ = 1 := by
  induction i with
  | zero => simp [U]
  | succ i ih => rw [U, norm_mul, ih, RCLike.norm_conj]; simp [bp, bondPhase_unit]

omit [NeZero L] in
lemma U_add (z : T2 L) (k i : ℕ) : d.U z (k + i) = d.U z k * d.U (stp d.a z k) i := by
  induction i with
  | zero => simp [U]
  | succ i ih => rw [← add_assoc, U, ih, U, stp_add]; ring

lemma dirc_unit (ω : T2 L → Label (T2 L)) (I : T2 L) : ip (dirc ω I) (dirc ω I) = 1 := by
  unfold dirc dirVec
  split_ifs with h
  · simp [ip_two]
  · have hz : ‖(ω I).1‖ ≠ 0 := norm_ne_zero_iff.2 h
    have h2 : ‖(ω I).1‖ ^ 2 = ‖(ω I).1 0‖ ^ 2 + ‖(ω I).1 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
    have h3 : conj ((ω I).1 0) * (ω I).1 0 + conj ((ω I).1 1) * (ω I).1 1 = ((‖(ω I).1‖ ^ 2 : ℝ) : ℂ) := by
      rw [h2, Complex.conj_mul', Complex.conj_mul']; push_cast; ring
    have h4 : ((‖(ω I).1‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
    simp only [ip_two, map_mul, Complex.conj_ofReal]
    push_cast at h3 ⊢
    field_simp
    linear_combination h3

lemma q_unit (x : T2 L) (e : Bool) : ip (d.q x e) (d.q x e) = 1 := by
  unfold q
  rw [ip_unit_smul (fph_unit _ _ _ _ _ _), dirc_unit]

lemma V_unit (z : T2 L) (i : ℕ) (e : Bool) : ip (d.V z i e) (d.V z i e) = 1 := by
  unfold V
  rw [ip_unit_smul (d.U_unit z i), q_unit]

lemma ip_smul_smul (z w : ℂ) (A B : Fin 2 → ℂ) : ip (z • A) (w • B) = conj z * w * ip A B := by
  simp only [ip_two, Pi.smul_apply, smul_eq_mul, map_mul]; ring

lemma det2_smul_smul (z w : ℂ) (A B : Fin 2 → ℂ) : det2 (z • A) (w • B) = z * w * det2 A B := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]; ring

omit [NeZero L] in
lemma q_ip (x : T2 L) :
    ip (d.q x false) (d.q x true) = ((‖ip (dirc d.ω (d.wc x false)) (dirc d.ω (d.wc x true))‖ : ℝ) : ℂ) := by
  have h : conj (fph d.l d.v d.ω d.a x false) * fph d.l d.v d.ω d.a x true = conj (wph d.l d.v d.ω d.a x) := by
    unfold fph; split_ifs <;> simp_all
  unfold q
  rw [ip_smul_smul, h]
  unfold wph wallPhase wc
  split_ifs with h0
  · rw [h0]; simp
  · have h1 : ((‖ip (dirc d.ω (wallCell d.l d.v d.a x false)) (dirc d.ω (wallCell d.l d.v d.a x true))‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 h0
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
    field_simp

omit [NeZero L] in
lemma q_det (x : T2 L) : ‖det2 (d.q x false) (d.q x true)‖ = d.tq x := by
  unfold q tq
  rw [det2_smul_smul, norm_mul, norm_mul, fph_unit, fph_unit, one_mul, one_mul]

lemma tq_sq (x : T2 L) : d.tq x ^ 2 = cellAngle d.ω (d.wc x false) (d.wc x true) := by
  have := det2_sq (dirc_unit d.ω (d.wc x false)) (dirc_unit d.ω (d.wc x true))
  unfold tq cellAngle angle dirc at *
  linarith

lemma tq_le_one (x : T2 L) : d.tq x ≤ 1 := by
  have := det2_sq (dirc_unit d.ω (d.wc x false)) (dirc_unit d.ω (d.wc x true))
  unfold tq
  nlinarith [norm_nonneg (det2 (dirc d.ω (d.wc x false)) (dirc d.ω (d.wc x true))),
    sq_nonneg ‖ip (dirc d.ω (d.wc x false)) (dirc d.ω (d.wc x true))‖]

omit [NeZero L] in
lemma jl_norm (x : T2 L) : ‖d.jl x‖ = d.jn x := by
  have hu : ∀ z : ℂ, ‖z‖ = 1 → conj z * z = 1 := fun z hz => by rw [Complex.conj_mul', hz]; norm_num
  have h0 := hu _ (fph_unit d.l d.v d.ω d.a x false)
  have h1 := hu _ (fph_unit d.l d.v d.ω d.a x true)
  have e : d.jl x = fph d.l d.v d.ω d.a x false * fph d.l d.v d.ω d.a x true *
      jumpOf d.ω d.g d.N (d.wc x false) (d.wc x true) x := by
    unfold jl jmp jumpOf q nl
    rw [perp_smul, perp_smul, det2_smul_smul, det2_smul_smul, det2_smul_smul]
    unfold dirc
    linear_combination
      (fph d.l d.v d.ω d.a x false * fph d.l d.v d.ω d.a x true * det2 (perp (dirVec (d.ω (d.wc x false)).1))
        (dirVec (d.ω (d.wc x true)).1) * d.N (d.wc x false) x) * h0 +
      (fph d.l d.v d.ω d.a x false * fph d.l d.v d.ω d.a x true * det2 (dirVec (d.ω (d.wc x false)).1)
        (perp (dirVec (d.ω (d.wc x true)).1)) * d.N (d.wc x true) x) * h1
  rw [e, norm_mul, norm_mul, fph_unit, fph_unit, one_mul, one_mul]
  rfl

omit [NeZero L] in
lemma nl_norm (x : T2 L) (e : Bool) (y : T2 L) : ‖d.nl x e y‖ = ‖d.N (d.wc x e) y‖ := by
  unfold nl; rw [norm_mul, norm_pow, fph_unit]; simp

omit [NeZero L] in
lemma nl_le (x : T2 L) (e : Bool) : ‖d.nl x e x‖ ≤ d.nn x := by
  rw [nl_norm]
  unfold nn
  cases e
  · linarith [norm_nonneg (d.N (d.wc x true) x)]
  · linarith [norm_nonneg (d.N (d.wc x false) x)]

/-- The difference of the two vectors at the wall of `x`. -/
lemma psi_rest (x : T2 L) :
    ‖d.psi x true - d.psi x false - d.jl x • perp (d.q x true)‖ ≤ d.tq x * (d.jn x + 2 * d.nn x) := by
  have h := psi_diff_rest (d.q_unit x false) (d.q_unit x true) (norm_nonneg _) (d.q_ip x) (d.g x) (d.nl x false x) (d.nl x true x)
  rw [q_det, nl_norm, nl_norm] at h
  have e := d.jl_norm x
  unfold jl at e
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  unfold nn; ring

lemma psi_diff_le (x : T2 L) : ‖d.psi x true - d.psi x false‖ ≤ 2 * d.jn x + 2 * d.nn x := by
  have h1 := d.psi_rest x
  have h2 : ‖d.jl x • perp (d.q x true)‖ ≤ d.jn x := by
    rw [norm_smul, jl_norm, norm_perp]
    exact mul_le_of_le_one_right (d.jn_nonneg x) (norm_unit_le (d.q_unit x true))
  have h3 := norm_add_le (d.psi x true - d.psi x false - d.jl x • perp (d.q x true)) (d.jl x • perp (d.q x true))
  rw [sub_add_cancel] at h3
  nlinarith [d.tq_le_one x, d.jn_nonneg x, d.nn_nonneg x]

variable {d}

lemma el_pos (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (x : T2 L) : 0 < d.el x := by
  have := (ellv_bounds (l := d.l) (by omega) (by omega) d.v d.a x).1
  unfold el
  exact_mod_cast (by omega : 0 < ellv d.l d.v d.a x)

lemma eta_mem (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (x : T2 L) : 0 ≤ d.eta x ∧ d.eta x ≤ 1 := by
  have h := el_pos hl hL x
  have h1 := idx_lt hl hL d.v d.ω d.a x
  have h2 : (idx d.l d.v d.a x : ℝ) ≤ d.el x := by unfold el; exact_mod_cast h1.le
  unfold eta
  constructor
  · rw [sub_nonneg, div_le_one h]; exact h2
  · have : 0 ≤ (idx d.l d.v d.a x : ℝ) / d.el x := by positivity
    linarith

lemma th_mem (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (x : T2 L) : 0 ≤ d.th x ∧ d.th x ≤ 1 := by
  have h := el_pos hl hL x
  have h1 := idx_lt hl hL d.v d.ω d.a x
  have h2 : (idx d.l d.v d.a x : ℝ) + 1 ≤ d.el x := by unfold el; exact_mod_cast h1
  unfold th
  constructor
  · rw [sub_nonneg, div_le_one h]; exact h2
  · have : 0 ≤ ((idx d.l d.v d.a x : ℝ) + 1) / d.el x := by positivity
    linarith

lemma eta_th (x : T2 L) : d.eta x = d.th x + 1 / d.el x := by unfold eta th; ring

lemma convex_norm {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {A B : Fin 2 → ℂ} {c : ℝ} (hA : ‖A‖ ≤ c) (hB : ‖B‖ ≤ c) :
    ‖((θ : ℝ) : ℂ) • A + ((1 - θ : ℝ) : ℂ) • B‖ ≤ c := by
  calc _ ≤ ‖((θ : ℝ) : ℂ) • A‖ + ‖((1 - θ : ℝ) : ℂ) • B‖ := norm_add_le _ _
    _ = θ * ‖A‖ + (1 - θ) * ‖B‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith)]
    _ ≤ θ * c + (1 - θ) * c := by
        have : 0 ≤ 1 - θ := by linarith
        gcongr
    _ = c := by ring

lemma bp_unit (x : T2 L) : ‖conj (d.bp x)‖ = 1 := by rw [RCLike.norm_conj]; exact bondPhase_unit _ _ _ _ _

/-- The vector at the end of a bond, expressed with the cells at the wall of its first site. -/
lemma tl_next (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (x : T2 L) :
    conj (d.bp x) ^ 2 • d.tl (x + ee d.a) =
      ((d.th x : ℝ) : ℂ) • psiV (d.q x false) (conj (d.bp x) * d.g (x + ee d.a)) (conj (d.bp x) * d.nl x false (x + ee d.a)) +
      ((1 - d.th x : ℝ) : ℂ) • psiV (d.q x true) (conj (d.bp x) * d.g (x + ee d.a)) (conj (d.bp x) * d.nl x true (x + ee d.a)) := by
  have hp := bp_unit (d := d) x
  have hE := el_pos hl hL x
  -- the vector of one cell, after the change of the phase
  have key : ∀ e e' : Bool, d.wc (x + ee d.a) e' = d.wc x e →
      conj (d.bp x) * fph d.l d.v d.ω d.a (x + ee d.a) e' = fph d.l d.v d.ω d.a x e →
      conj (d.bp x) ^ 2 • d.psi (x + ee d.a) e' =
        psiV (d.q x e) (conj (d.bp x) * d.g (x + ee d.a)) (conj (d.bp x) * d.nl x e (x + ee d.a)) := by
    intro e e' hw hf
    unfold psi
    rw [← psiV_smul hp]
    congr 1
    · unfold q; rw [smul_smul, hf, hw]
    · unfold nl; rw [hw, ← hf]; ring
  rcases geo_step hl hL d.v d.ω d.a x with ⟨-, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have e1 : d.eta (x + ee d.a) = d.th x := by
      unfold eta th el; rw [h2, ellv_congr h3]; push_cast; ring
    unfold tl
    rw [smul_add, smul_comm _ (((d.eta (x + ee d.a) : ℝ)) : ℂ), smul_comm _ (((1 - d.eta (x + ee d.a) : ℝ)) : ℂ),
      key false false (wallCell_congr h3 _) (h4 _), key true true (wallCell_congr h3 _) (h4 _), e1]
  · have e1 : d.eta (x + ee d.a) = 1 := by unfold eta; rw [h2]; simp
    have e2 : d.th x = 0 := by
      have : (idx d.l d.v d.a x : ℝ) + 1 = d.el x := by unfold el; exact_mod_cast h1
      unfold th; rw [this, div_self hE.ne', sub_self]
    unfold tl
    rw [e1, e2]
    simp only [Complex.ofReal_one, sub_self, Complex.ofReal_zero, zero_smul, add_zero, sub_zero, one_smul, zero_add]
    exact key true false (by unfold wc; rw [wallCell_false]; exact h3) h4

lemma psiV_change (χ : Fin 2 → ℂ) (g g' n n' : ℂ) : psiV χ g' n' = psiV χ g n + (g' - g) • χ + (n' - n) • perp χ := by
  unfold psiV; module

/-- **One step**, equation (F.3). -/
lemma tl_step (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (x : T2 L) : ∃ E : Fin 2 → ℂ,
    ‖E‖ ≤ 1 / d.el x * (d.tq x * (d.jn x + 2 * d.nn x)) + d.dn x ∧
      conj (d.bp x) ^ 2 • d.tl (x + ee d.a) - d.tl x =
        (conj (d.bp x) * d.g (x + ee d.a) - d.g x) • d.av x +
          (((1 / d.el x : ℝ) : ℂ) * d.jl x) • perp (d.q x true) + E := by
  have hE := el_pos hl hL x
  have hth := th_mem hl hL x
  have hp := bp_unit (d := d) x
  have hpp : conj (d.bp x) * d.bp x = 1 := by
    rw [Complex.conj_mul']; rw [RCLike.norm_conj] at hp; rw [hp]; norm_num
  have hnd : ∀ e, ‖conj (d.bp x) * d.nl x e (x + ee d.a) - d.nl x e x‖ =
      ‖d.N (d.wc x e) (x + ee d.a) - d.bp x * d.N (d.wc x e) x‖ := by
    intro e
    have e1 : conj (d.bp x) * d.nl x e (x + ee d.a) - d.nl x e x = conj (d.bp x) * (fph d.l d.v d.ω d.a x e ^ 2 *
        (d.N (d.wc x e) (x + ee d.a) - d.bp x * d.N (d.wc x e) x)) := by
      unfold nl
      linear_combination (fph d.l d.v d.ω d.a x e ^ 2 * d.N (d.wc x e) x) * hpp
    rw [e1, norm_mul, norm_mul, norm_pow, fph_unit, hp]; ring
  refine ⟨((1 / d.el x : ℝ) : ℂ) • (d.psi x true - d.psi x false - d.jl x • perp (d.q x true)) +
    (((d.th x : ℝ) : ℂ) • ((conj (d.bp x) * d.nl x false (x + ee d.a) - d.nl x false x) • perp (d.q x false)) +
      ((1 - d.th x : ℝ) : ℂ) • ((conj (d.bp x) * d.nl x true (x + ee d.a) - d.nl x true x) • perp (d.q x true))), ?_, ?_⟩
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (d.psi_rest x) (by positivity)
    · have h1 : ∀ e, ‖(conj (d.bp x) * d.nl x e (x + ee d.a) - d.nl x e x) • perp (d.q x e)‖ ≤ d.dn x := by
        intro e
        rw [norm_smul, hnd, norm_perp]
        refine (mul_le_of_le_one_right (norm_nonneg _) (norm_unit_le (d.q_unit x e))).trans ?_
        unfold dn
        cases e
        · linarith [norm_nonneg (d.N (d.wc x true) (x + ee d.a) - d.bp x * d.N (d.wc x true) x)]
        · linarith [norm_nonneg (d.N (d.wc x false) (x + ee d.a) - d.bp x * d.N (d.wc x false) x)]
      exact convex_norm hth.1 hth.2 (h1 false) (h1 true)
  · rw [tl_next hl hL, psiV_change (d.q x false) (d.g x) _ (d.nl x false x), psiV_change (d.q x true) (d.g x) _ (d.nl x true x)]
    unfold tl av
    rw [eta_th]
    change _ - (((d.th x + 1 / d.el x : ℝ) : ℂ) • d.psi x false + ((1 - (d.th x + 1 / d.el x) : ℝ) : ℂ) • d.psi x true) = _
    change ((d.th x : ℝ) : ℂ) • (d.psi x false + _ + _) + ((1 - d.th x : ℝ) : ℂ) • (d.psi x true + _ + _) - _ = _
    push_cast
    module

/-- One step of `U² tl` along a window. -/
lemma Th_step (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (z : T2 L) (i : ℕ) : ∃ E : Fin 2 → ℂ,
    ‖E‖ ≤ 1 / d.el (stp d.a z i) * (d.tq (stp d.a z i) * (d.jn (stp d.a z i) + 2 * d.nn (stp d.a z i))) + d.dn (stp d.a z i) ∧
      d.Th z (i + 1) - d.Th z i =
        (d.gh z (i + 1) - d.gh z i) • (d.U z i • d.av (stp d.a z i)) +
          (((1 / d.el (stp d.a z i) : ℝ) : ℂ) * (d.U z i ^ 3 * d.jl (stp d.a z i))) • perp (d.V z i true) + E := by
  obtain ⟨E, h1, h2⟩ := tl_step hl hL (stp d.a z i)
  have hu : conj (d.U z i) * d.U z i = 1 := by rw [Complex.conj_mul', d.U_unit]; norm_num
  refine ⟨d.U z i ^ 2 • E, by rw [norm_smul, norm_pow, d.U_unit]; simpa using h1, ?_⟩
  have e : d.Th z (i + 1) - d.Th z i =
      d.U z i ^ 2 • (conj (d.bp (stp d.a z i)) ^ 2 • d.tl (stp d.a z i + ee d.a) - d.tl (stp d.a z i)) := by
    unfold Th
    rw [U, stp_succ, mul_pow, smul_sub, smul_smul]
  rw [e, h2]
  unfold gh V
  rw [U, stp_succ, perp_smul]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(((1 / d.el (stp d.a z i) : ℝ) : ℂ) * d.U z i ^ 2 * d.jl (stp d.a z i) * perp (d.q (stp d.a z i) true) j) * hu

lemma gh_step (z : T2 L) (i : ℕ) : ‖d.gh z (i + 1) - d.gh z i‖ = d.dg (stp d.a z i) := by
  have hp := bp_unit (d := d) (stp d.a z i)
  have hpp : conj (d.bp (stp d.a z i)) * d.bp (stp d.a z i) = 1 := by
    rw [Complex.conj_mul']; rw [RCLike.norm_conj] at hp; rw [hp]; norm_num
  have e : d.gh z (i + 1) - d.gh z i = d.U z i * (conj (d.bp (stp d.a z i)) *
      (d.g (stp d.a z i + ee d.a) - d.bp (stp d.a z i) * d.g (stp d.a z i))) := by
    unfold gh
    rw [U, stp_succ]
    linear_combination (d.U z i * d.g (stp d.a z i)) * hpp
  rw [e, norm_mul, norm_mul, d.U_unit, hp, one_mul, one_mul]
  rfl

/-- The vector of one of the two cells differs from the interpolation by a part of the difference of the two. -/
lemma tl_sub_psi (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (x : T2 L) (e : Bool) :
    ‖d.tl x - d.psi x e‖ ≤ 2 * d.jn x + 2 * d.nn x := by
  have h := eta_mem hl hL x
  refine le_trans ?_ (d.psi_diff_le x)
  cases e
  · have : d.tl x - d.psi x false = ((1 - d.eta x : ℝ) : ℂ) • (d.psi x true - d.psi x false) := by
      unfold tl; push_cast; module
    rw [this, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · have : d.tl x - d.psi x true = ((-d.eta x : ℝ) : ℂ) • (d.psi x true - d.psi x false) := by
      unfold tl; push_cast; module
    rw [this, norm_smul, Complex.norm_real, norm_neg, Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2

/-- The vector `Ψ` of one cell with the phases of a window. -/
def Ph (d : Dat L) (z : T2 L) (i : ℕ) (e : Bool) : Fin 2 → ℂ :=
  psiV (d.V z i e) (d.gh z i) (d.U z i ^ 3 * d.nl (stp d.a z i) e (stp d.a z i))

lemma Ph_eq (z : T2 L) (i : ℕ) (e : Bool) : d.Ph z i e = d.U z i ^ 2 • d.psi (stp d.a z i) e := by
  unfold Ph V gh psi
  rw [psiV_smul (d.U_unit z i)]

lemma Th_sub_Ph (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (z : T2 L) (i : ℕ) (e : Bool) :
    ‖d.Th z i - d.Ph z i e‖ ≤ 2 * d.jn (stp d.a z i) + 2 * d.nn (stp d.a z i) := by
  rw [Ph_eq]
  unfold Th
  rw [← smul_sub, norm_smul, norm_pow, d.U_unit, one_pow, one_mul]
  exact tl_sub_psi hl hL _ e

/-- The error of a step. -/
def er (d : Dat L) (x : T2 L) : ℝ := 1 / d.el x * (d.tq x * (d.jn x + 2 * d.nn x)) + d.dn x

lemma er_nonneg (d : Dat L) (x : T2 L) : 0 ≤ d.er x := by
  have := d.el_nonneg x; have := d.tq_nonneg x; have := d.jn_nonneg x; have := d.nn_nonneg x; have := d.dn_nonneg x
  unfold er; positivity

lemma gh_path (z : T2 L) {p r : ℕ} (h : p ≤ r) : ‖d.gh z r - d.gh z p‖ ≤ ∑ i ∈ Finset.Ico p r, d.dg (stp d.a z i) := by
  rw [← Finset.sum_Ico_sub (d.gh z) h]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (gh_step z i).le)

lemma Th_path (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (z : T2 L) {p r : ℕ} (h : p ≤ r) :
    ‖d.Th z r - d.Th z p‖ ≤
      ∑ i ∈ Finset.Ico p r, (d.dg (stp d.a z i) + 1 / d.el (stp d.a z i) * d.jn (stp d.a z i) + d.er (stp d.a z i)) := by
  rw [← Finset.sum_Ico_sub (d.Th z) h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨E, h1, h2⟩ := Th_step hl hL z i
  have hel := el_pos hl hL (stp d.a z i)
  have hth := th_mem hl hL (stp d.a z i)
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) h1)
  · rw [norm_smul, gh_step, norm_smul, d.U_unit, one_mul]
    exact mul_le_of_le_one_right (d.dg_nonneg _)
      (convex_norm hth.1 hth.2 (norm_unit_le (d.q_unit _ _)) (norm_unit_le (d.q_unit _ _)))
  · rw [norm_smul, norm_mul, norm_mul, norm_pow, d.U_unit, jl_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_perp,
      one_pow, one_mul]
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (d.jn_nonneg _)) (norm_unit_le (d.V_unit z i true))

end Dat

end HubbardPlane.Ln
