-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.LineStep
public import HubbardPlane.Body.LineSum

/-! # The energies at one site, and good windows (Appendix F)

A window that begins at `x` and has the length `m` is good if there is no dropped bond near it, if the sum of the angles of its
walls is at most `δ²`, and if all directions in it differ by at most `δ / 2`, with the phases of the window. -/

@[expose] public section

noncomputable section

namespace HubbardPlane.Ln

open HubbardDoping.Spin HubbardDoping.Body Finset
open scoped ComplexConjugate

namespace Dat

variable {L : ℕ} [NeZero L] (d : Dat L)

/-- The wall of `x` is of weak type. -/
def WW (x : T2 L) : Prop := WeakWall d.κ d.l d.v d.Y d.ω (d.wc x false) (d.wc x true)
/-- The bond at `x` belongs to `free*`, is weak, or is dropped. -/
def St (x : T2 L) : Prop := StarB d.b d.l d.v d.Y d.ω d.a x
def Wk (x : T2 L) : Prop := WeakB d.κ d.l d.v d.Y d.ω d.a x
def Dr (x : T2 L) : Prop := DropB d.κ d.l d.v d.Y d.ω d.a x ∧ ¬d.St x

open Classical in
/-- The changes of `g` on the bonds of `free*` and on the weak bonds. -/
def gS (x : T2 L) : ℝ := if d.St x then d.dg x else 0
open Classical in
def gW (x : T2 L) : ℝ := if d.Wk x then d.dg x else 0
open Classical in
/-- `ℓ⁻¹ |J|` and `|N|` at the walls of weak type. -/
def jW (x : T2 L) : ℝ := if d.WW x then d.jn x / d.el x else 0
open Classical in
def nW (x : T2 L) : ℝ := if d.WW x then d.nn x else 0
open Classical in
/-- The changes of `N`. -/
def nS (x : T2 L) : ℝ := if d.WW x ∧ d.St x then d.dn x else 0
open Classical in
def nK (x : T2 L) : ℝ := if d.Wk x then d.dn x else 0
open Classical in
/-- `t / ℓ` at the walls of weak type. -/
def ta (x : T2 L) : ℝ := if d.WW x then d.tq x ^ 2 / d.el x else 0
open Classical in
/-- `t^{1/2} |N| / ℓ` at the walls of weak type. -/
def tn (x : T2 L) : ℝ := if d.WW x then d.tq x * d.nn x / d.el x else 0
open Classical in
/-- The weight of a marked site. -/
def mrk (x : T2 L) : ℝ := if Marked d.b d.κ d.l d.v d.Y d.ω x then ‖d.g x‖ ^ 2 else 0

omit [NeZero L] in
lemma gS_nonneg (x : T2 L) : 0 ≤ d.gS x := by unfold gS; split_ifs; exacts [d.dg_nonneg x, le_rfl]
omit [NeZero L] in
lemma gW_nonneg (x : T2 L) : 0 ≤ d.gW x := by unfold gW; split_ifs; exacts [d.dg_nonneg x, le_rfl]
omit [NeZero L] in
lemma jW_nonneg (x : T2 L) : 0 ≤ d.jW x := by
  unfold jW; split_ifs; exacts [div_nonneg (d.jn_nonneg x) (d.el_nonneg x), le_rfl]
omit [NeZero L] in
lemma nW_nonneg (x : T2 L) : 0 ≤ d.nW x := by unfold nW; split_ifs; exacts [d.nn_nonneg x, le_rfl]
omit [NeZero L] in
lemma nS_nonneg (x : T2 L) : 0 ≤ d.nS x := by unfold nS; split_ifs; exacts [d.dn_nonneg x, le_rfl]
omit [NeZero L] in
lemma nK_nonneg (x : T2 L) : 0 ≤ d.nK x := by unfold nK; split_ifs; exacts [d.dn_nonneg x, le_rfl]
omit [NeZero L] in
lemma ta_nonneg (x : T2 L) : 0 ≤ d.ta x := by
  unfold ta; split_ifs; exacts [div_nonneg (sq_nonneg _) (d.el_nonneg x), le_rfl]
omit [NeZero L] in
lemma tn_nonneg (x : T2 L) : 0 ≤ d.tn x := by
  unfold tn; split_ifs; exacts [div_nonneg (mul_nonneg (d.tq_nonneg x) (d.nn_nonneg x)) (d.el_nonneg x), le_rfl]
omit [NeZero L] in
lemma mrk_nonneg (x : T2 L) : 0 ≤ d.mrk x := by unfold mrk; split_ifs; exacts [sq_nonneg _, le_rfl]

variable {d}

omit [NeZero L] in
lemma near_step {b : ℕ} (hb : 1 ≤ b) (a : Fin 2) (x : T2 L) : Near (2 * b) x (x + ee a) ∧ Near (2 * b) (x + ee a) x := by
  constructor
  · refine ⟨Pi.single a 1, fun j => ?_, ?_⟩
    · by_cases h : j = a
      · subst h; simp; omega
      · simp [Pi.single_eq_of_ne h]
    · congr 1; funext j
      by_cases h : j = a
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
  · refine ⟨Pi.single a (-1), fun j => ?_, ?_⟩
    · by_cases h : j = a
      · subst h; simp; omega
      · simp [Pi.single_eq_of_ne h]
    · rw [add_assoc, left_eq_add]; funext j
      by_cases h : j = a
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]

/-- A bond of `free*` lies inside a cell. Here `1 ≤ b` is used. -/
lemma St_cell (hb : 1 ≤ d.b) {x : T2 L} (h : d.St x) : cellIdx d.l d.v x = cellIdx d.l d.v (x + ee d.a) := by
  rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact h.1
  · exact ((h _ (near_step hb d.a x).1).1).symm
  · exact (h _ (near_step hb d.a x).2).1

omit [NeZero L] in
lemma bond_cases {x : T2 L} (h : ¬d.Dr x) : d.St x ∨ d.Wk x := by
  by_cases h1 : d.St x
  · exact Or.inl h1
  · right
    by_contra h2
    exact h ⟨⟨fun h3 => h1 (Or.inl h3), h2⟩, h1⟩

omit [NeZero L] in
lemma dg_le {x : T2 L} (h : ¬d.Dr x) : d.dg x ≤ d.gS x + d.gW x := by
  rcases bond_cases h with h1 | h1
  · have := d.gW_nonneg x
    have e : d.gS x = d.dg x := by unfold gS; rw [ite_eq_left h1]
    linarith
  · have := d.gS_nonneg x
    have e : d.gW x = d.dg x := by unfold gW; rw [ite_eq_left h1]
    linarith

omit [NeZero L] in
lemma dn_le {x : T2 L} (h : ¬d.Dr x) (hw : d.WW x) : d.dn x ≤ d.nS x + d.nK x := by
  rcases bond_cases h with h1 | h1
  · have := d.nK_nonneg x
    have e : d.nS x = d.dn x := by unfold nS; rw [ite_eq_left ⟨hw, h1⟩]
    linarith
  · have := d.nS_nonneg x
    have e : d.nK x = d.dn x := by unfold nK; rw [ite_eq_left h1]
    linarith

lemma tq_le (hκ : 0 ≤ d.κ) {x : T2 L} (hw : d.WW x) : d.tq x ≤ d.κ := by
  have h := hw.2.2.2
  rw [← tq_sq] at h
  exact le_of_sq_le_sq h hκ

/-- The size of the jump at a wall of weak type. -/
lemma jn_eq (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) {x : T2 L} (hw : d.WW x) : d.jn x = d.el x * d.jW x := by
  have := el_pos hl hL x
  unfold jW; rw [ite_eq_left hw]; field_simp

lemma el_le (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (x : T2 L) : (d.l : ℝ) ≤ d.el x ∧ d.el x ≤ 2 * d.l := by
  have := ellv_bounds (l := d.l) (by omega) (by omega) d.v d.a x
  unfold el; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-- The values at a wall of weak type: `|J| + |N|`. -/
lemma jn_nn_le (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) {x : T2 L} (hw : d.WW x) : d.jn x + d.nn x ≤ 2 * d.l * d.jW x + d.nW x := by
  have e : d.nW x = d.nn x := by unfold nW; rw [ite_eq_left hw]
  rw [jn_eq hl hL hw, e]
  have := mul_le_mul_of_nonneg_right (el_le hl hL x).2 (d.jW_nonneg x)
  linarith

/-- The error of a step at a wall of weak type. -/
lemma er_le (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hκ : 0 ≤ d.κ) {δ : ℝ} (hκδ : d.κ ≤ δ) {x : T2 L} (h : ¬d.Dr x) (hw : d.WW x) :
    d.er x ≤ δ * d.jW x + 2 * d.tn x + d.nS x + d.nK x := by
  have hE := el_pos hl hL x
  have h1 := dn_le h hw
  have h2 : d.tq x ≤ δ := (tq_le hκ hw).trans hκδ
  have e1 : d.jW x = d.jn x / d.el x := by unfold jW; rw [ite_eq_left hw]
  have e2 : d.tn x = d.tq x * d.nn x / d.el x := by unfold tn; rw [ite_eq_left hw]
  have e3 : 1 / d.el x * (d.tq x * (d.jn x + 2 * d.nn x)) = d.tq x * d.jW x + 2 * d.tn x := by rw [e1, e2]; ring
  have h3 := mul_le_mul_of_nonneg_right h2 (d.jW_nonneg x)
  unfold er
  rw [e3]; linarith

/-- `t^{1/2} |g| ≤ |J| + |N|`. -/
lemma tq_g_le (x : T2 L) : d.tq x * ‖d.g x‖ ≤ d.jn x + d.nn x := by
  have hd := det2_sq (dirc_unit d.ω (d.wc x false)) (dirc_unit d.ω (d.wc x true))
  have h1 : ‖ip (dirc d.ω (d.wc x false)) (dirc d.ω (d.wc x true))‖ ≤ 1 := by
    nlinarith [norm_nonneg (ip (dirc d.ω (d.wc x false)) (dirc d.ω (d.wc x true))),
      sq_nonneg ‖det2 (dirc d.ω (d.wc x false)) (dirc d.ω (d.wc x true))‖]
  have h := det_g_le (norm_nonneg _) h1 (d.q_ip x) (d.g x) (d.nl x false x) (d.nl x true x)
  rw [q_det, nl_norm, nl_norm] at h
  have e := d.jl_norm x
  unfold jl at e
  rw [e] at h
  unfold nn; linarith

/-- If there is no dropped bond in a window, the walls of its inner sites are of weak type. -/
lemma ww_of_window (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (z : T2 L) (M : ℕ) (h : ∀ i < M, ¬d.Dr (stp d.a z i))
    (i : ℕ) (h1 : 2 * d.l ≤ i) (h2 : i + 2 * d.l < M) : d.WW (stp d.a z i) := by
  obtain ⟨y, hy, hy1, hy2, k, hk, hk'⟩ := wall_near hl hL d.v d.a (stp d.a z i)
  have hyd : ¬d.Dr y := by
    rcases hk' with e | e
    · rw [e, stp_add]; exact h _ (by omega)
    · have e2 : y = stp d.a z (i - k) := by
        have h3 : stp d.a (stp d.a z (i - k)) k = stp d.a z i := by rw [stp_add]; congr 1; omega
        have h4 := e.trans h3.symm
        exact add_right_cancel h4
      rw [e2]; exact h _ (by omega)
  rcases bond_cases hyd with h3 | h3
  · exact absurd (St_cell hb h3) hy
  · have := h3.2.2.2
    unfold WW wc
    rw [← hy1, ← hy2]; exact this

variable (d)

/-- A good window. -/
def Good (δ : ℝ) (x : T2 L) (m : ℕ) : Prop :=
  (∀ i < m + 8 * d.l, ¬d.Dr (stp d.a (bk d.a x (4 * d.l)) i)) ∧
    ∑ i ∈ range (m + 8 * d.l + 1), d.ta (stp d.a (bk d.a x (4 * d.l)) i) ≤ δ ^ 2 ∧
    ∀ i ≤ m, ∀ j ≤ m, ∀ e e', ‖d.V x i e - d.V x j e'‖ ≤ δ / 2

variable {d}

omit [NeZero L] in
lemma V_shift (z : T2 L) (k i : ℕ) (e : Bool) : d.V z (k + i) e = d.U z k • d.V (stp d.a z k) i e := by
  unfold V; rw [U_add, stp_add, smul_smul]

omit [NeZero L] in
lemma V_shift_norm (z : T2 L) (k i j : ℕ) (e e' : Bool) :
    ‖d.V z (k + i) e - d.V z (k + j) e'‖ = ‖d.V (stp d.a z k) i e - d.V (stp d.a z k) j e'‖ := by
  rw [V_shift, V_shift, ← smul_sub, norm_smul, U_unit, one_mul]

omit [NeZero L] in
lemma bk_stp (a : Fin 2) (z : T2 L) (k r : ℕ) : bk a (stp a z k) r = stp a (bk a z r) k := by
  simp only [stp, bk]; abel

omit [NeZero L] in
/-- A part of a good window is good. -/
lemma Good.mono {δ : ℝ} {z : T2 L} {M : ℕ} (h : d.Good δ z M) (k m : ℕ) (hk : k + m ≤ M) : d.Good δ (stp d.a z k) m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => ?_, le_trans ?_ h2, fun i hi j hj e e' => ?_⟩
  · rw [bk_stp, stp_add]; exact h1 _ (by omega)
  · calc _ = ∑ i ∈ range (m + 8 * d.l + 1), d.ta (stp d.a (bk d.a z (4 * d.l)) (k + i)) :=
          sum_congr rfl fun i _ => by rw [bk_stp, stp_add]
      _ ≤ ∑ i ∈ range k, d.ta (stp d.a (bk d.a z (4 * d.l)) i) +
          ∑ i ∈ range (m + 8 * d.l + 1), d.ta (stp d.a (bk d.a z (4 * d.l)) (k + i)) :=
          le_add_of_nonneg_left (sum_nonneg fun _ _ => d.ta_nonneg _)
      _ = ∑ i ∈ range (k + (m + 8 * d.l + 1)), d.ta (stp d.a (bk d.a z (4 * d.l)) i) := (sum_range_add _ _ _).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => d.ta_nonneg _
  · rw [← V_shift_norm]; exact h3 _ (by omega) _ (by omega) e e'

/-- The sum of `t^{1/2} |N| / ℓ` over a window. -/
lemma tn_window (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (z : T2 L) (I : Finset ℕ) :
    (d.l : ℝ) * (∑ i ∈ I, d.tn (stp d.a z i)) ^ 2 ≤ (∑ i ∈ I, d.ta (stp d.a z i)) * ∑ i ∈ I, d.nW (stp d.a z i) ^ 2 := by
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have h : ∀ x : T2 L, d.tn x ≤ Real.sqrt (d.ta x) * (d.nW x / Real.sqrt d.l) := by
    intro x
    by_cases hw : d.WW x
    · have hE := el_pos hl hL x
      have e1 : d.tn x = d.tq x * d.nn x / d.el x := by unfold tn; rw [ite_eq_left hw]
      have e2 : d.ta x = d.tq x ^ 2 / d.el x := by unfold ta; rw [ite_eq_left hw]
      have e3 : d.nW x = d.nn x := by unfold nW; rw [ite_eq_left hw]
      rw [e1, e2, e3, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (d.tq_nonneg x)]
      have h1 : Real.sqrt d.l ≤ Real.sqrt (d.el x) := Real.sqrt_le_sqrt (el_le hl hL x).1
      have h2 : 0 < Real.sqrt d.l := Real.sqrt_pos.2 hl0
      have h3 : 0 < Real.sqrt (d.el x) := Real.sqrt_pos.2 hE
      have h4 : d.tq x * d.nn x / d.el x = d.tq x / Real.sqrt (d.el x) * (d.nn x / Real.sqrt (d.el x)) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hE.le]
      rw [h4]
      have := d.nn_nonneg x; have := d.tq_nonneg x
      gcongr
    · have e1 : d.tn x = 0 := by unfold tn; rw [ite_eq_right hw]
      rw [e1]
      have := d.nW_nonneg x
      positivity
  have h1 : (∑ i ∈ I, d.tn (stp d.a z i)) ^ 2 ≤
      (∑ i ∈ I, Real.sqrt (d.ta (stp d.a z i)) * (d.nW (stp d.a z i) / Real.sqrt d.l)) ^ 2 := by
    have h0 : 0 ≤ ∑ i ∈ I, d.tn (stp d.a z i) := sum_nonneg fun _ _ => d.tn_nonneg _
    have := sum_le_sum fun i (_ : i ∈ I) => h (stp d.a z i)
    gcongr
  have h2 := sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (d.ta (stp d.a z i))) (fun i => d.nW (stp d.a z i) / Real.sqrt d.l)
  have e1 : ∑ i ∈ I, Real.sqrt (d.ta (stp d.a z i)) ^ 2 = ∑ i ∈ I, d.ta (stp d.a z i) :=
    sum_congr rfl fun i _ => Real.sq_sqrt (d.ta_nonneg _)
  have e2 : ∑ i ∈ I, (d.nW (stp d.a z i) / Real.sqrt d.l) ^ 2 = (∑ i ∈ I, d.nW (stp d.a z i) ^ 2) / d.l := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [div_pow, Real.sq_sqrt hl0.le]
  rw [e1, e2] at h2
  calc _ ≤ (d.l : ℝ) * ((∑ i ∈ I, d.ta (stp d.a z i)) * ((∑ i ∈ I, d.nW (stp d.a z i) ^ 2) / d.l)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hl0.le
    _ = _ := by field_simp

end Dat

end HubbardPlane.Ln
