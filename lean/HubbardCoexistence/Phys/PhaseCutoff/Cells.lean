-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.PinnedLocal.Torus
public import HubbardCoexistence.Phys.Measurement.Cells
public import HubbardCoexistence.Phys.Crossover.Grid
import Mathlib

/-! # Cutoffs around large cells and spin states made of cell maximizers -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseCutoff

open scoped BigOperators
open Pinned (supN natAbs_le_supN supN_step_abs)
open Crossover (sngl)

variable {d L : ℕ} [NeZero L]

/-! ### Cells -/

lemma torCell_val (l : ℕ) (x : Site d L) (j : Fin d) :
    (torCell l x j : ℕ) = Crossover.cell l x j := by
  change min (min (((x j).val : ℤ).toNat / l) (L / l - 1)) L = min ((x j).val / l) (L / l - 1)
  rw [Int.toNat_natCast]
  have : L / l ≤ L := Nat.div_le_self _ _
  omega

lemma torCell_eq_iff (l : ℕ) (x y : Site d L) :
    torCell l x = torCell l y ↔ Crossover.cell l x = Crossover.cell l y := by
  rw [funext_iff, funext_iff]
  exact forall_congr' fun j => by rw [Fin.ext_iff, torCell_val, torCell_val]

/-- The large cell that contains the small cell `i`. -/
def mac (l q : ℕ) (i : Fin d → Fin (L + 1)) : Fin d → Fin (L + 1) := fun j =>
  ⟨min (min ((i j : ℕ) / q) (L / (l * q) - 1)) L, by omega⟩

lemma mac_torCell {l q : ℕ} (hq : 1 ≤ q) (x : Site d L) : mac l q (torCell l x) = torCell (l * q) x := by
  funext j
  apply Fin.ext
  rw [torCell_val]
  change min (min ((torCell l x j : ℕ) / q) (L / (l * q) - 1)) L =
    min ((x j).val / (l * q)) (L / (l * q) - 1)
  rw [torCell_val]
  change min (min (min ((x j).val / l) (L / l - 1) / q) (L / (l * q) - 1)) L = _
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have h1 : (x j).val / l ≤ L / l := Nat.div_le_div_right (ZMod.val_lt _).le
  have h2 : L / l / q ≤ L := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  generalize (x j).val / l = a at *
  generalize L / l = b at *
  rcases h1.lt_or_eq with h | h
  · rw [min_eq_left (a := a) (by omega)]; omega
  · subst h
    have h3 : a / q - 1 ≤ (a - 1) / q := by
      rw [Nat.le_div_iff_mul_le hq, Nat.sub_mul, one_mul]
      have := Nat.div_mul_le_self a q
      omega
    have h4 : (a - 1) / q ≤ a / q := Nat.div_le_div_right (by omega)
    rw [min_eq_right (a := a) (by omega)]
    omega

/-- Points at bounded distance from `c`. -/
lemma card_near (S : Finset (Site d L)) (c : Site d L) (r : ℕ)
    (h : ∀ x ∈ S, ∃ v : Fin d → ℤ, (∀ j, |v j| ≤ r) ∧ x = fun j => c j + (v j : ZMod L)) :
    S.card ≤ (2 * r + 1) ^ d := by
  classical
  have h1 : S ⊆ (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(r : ℤ)) r).image
      fun v => fun j => c j + (v j : ZMod L) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := h x hx
    exact Finset.mem_image.mpr ⟨v, Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr (abs_le.mp (hv j)), rfl⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

omit [NeZero L] in
lemma near_of_supN {n : ℕ} {x y : Site d L} (h : supN (x - y) ≤ n) :
    ∃ v : Fin d → ℤ, (∀ j, |v j| ≤ n) ∧ x = fun j => y j + (v j : ZMod L) := by
  refine ⟨fun j => ((x - y) j).valMinAbs, fun j => ?_, ?_⟩
  · have := (natAbs_le_supN (x - y) j).trans h
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  · funext j
    rw [ZMod.coe_valMinAbs]
    simp

/-! ### Cutoffs -/

/-- Cutoff around the cell `Q` of side `n`: `1` on the cell, `0` at distance `n`. -/
def gam (n : ℕ) (Q : Fin d → Fin (L + 1)) (x : Site d L) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun y : Site d L =>
    if torCell n y = Q then max 0 (1 - (supN (x - y) : ℝ) / n) else 0

lemma gam_term_le (n : ℕ) (Q : Fin d → Fin (L + 1)) (x y : Site d L) :
    (if torCell n y = Q then max 0 (1 - (supN (x - y) : ℝ) / n) else 0) ≤ gam n Q x :=
  Finset.le_sup' (fun y : Site d L => if torCell n y = Q then max 0 (1 - (supN (x - y) : ℝ) / n) else 0)
    (Finset.mem_univ y)

lemma gam_nonneg (n : ℕ) (Q : Fin d → Fin (L + 1)) (x : Site d L) : 0 ≤ gam n Q x := by
  refine le_trans ?_ (gam_term_le n Q x x)
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma gam_le_one (n : ℕ) (Q : Fin d → Fin (L + 1)) (x : Site d L) : gam n Q x ≤ 1 := by
  refine Finset.sup'_le _ _ fun y _ => ?_
  split_ifs
  · refine max_le zero_le_one ?_
    have : (0 : ℝ) ≤ (supN (x - y) : ℝ) / n := by positivity
    linarith
  · exact zero_le_one

lemma gam_self (n : ℕ) (x : Site d L) : gam n (torCell n x) x = 1 := by
  refine le_antisymm (gam_le_one _ _ _) (le_trans ?_ (gam_term_le n _ x x))
  have : supN (x - x) = 0 := by simp [supN]
  rw [ite_eq_left rfl, this]
  simp

lemma gam_step_le {n : ℕ} (Q : Fin d → Fin (L + 1)) {x y : Site d L} (h : (torusGraph d L).Adj x y) :
    gam n Q x ≤ gam n Q y + 1 / n := by
  refine Finset.sup'_le _ _ fun z _ => ?_
  refine le_trans ?_ (add_le_add (gam_term_le n Q y z) le_rfl)
  have h0 : (0 : ℝ) ≤ 1 / n := by positivity
  split_ifs
  · have hadj : (torusGraph d L).Adj (x - z) (y - z) := by
      obtain ⟨hne, j, hj | hj⟩ := h
      · exact ⟨fun e => hne (sub_left_injective e), j, Or.inl (by rw [hj]; abel)⟩
      · exact ⟨fun e => hne (sub_left_injective e), j, Or.inr (by rw [hj]; abel)⟩
    have h1 := (abs_le.mp (supN_step_abs hadj)).1
    have h2 : (supN (y - z) : ℝ) / n ≤ (supN (x - z) : ℝ) / n + 1 / n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    refine max_le (add_nonneg (le_max_left _ _) h0) ?_
    linarith [le_max_right 0 (1 - (supN (y - z) : ℝ) / n)]
  · linarith

lemma gam_step {n : ℕ} (Q : Fin d → Fin (L + 1)) {x y : Site d L} (h : (torusGraph d L).Adj x y) :
    |gam n Q x - gam n Q y| ≤ 1 / n := by
  rw [abs_le]
  constructor <;> linarith [gam_step_le (n := n) Q h, gam_step_le (n := n) Q h.symm]

lemma exists_near_of_gam {n : ℕ} (hn : 1 ≤ n) {Q : Fin d → Fin (L + 1)} {x : Site d L}
    (h : gam n Q x ≠ 0) : ∃ y, torCell n y = Q ∧ supN (x - y) ≤ n := by
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun y : Site d L =>
    if torCell n y = Q then max 0 (1 - (supN (x - y) : ℝ) / n) else 0
  change gam n Q x = _ at hy
  rw [hy] at h
  by_cases hQ : torCell n y = Q
  · refine ⟨y, hQ, ?_⟩
    rw [ite_eq_left hQ] at h
    by_contra hlt
    apply h
    refine max_eq_left ?_
    have h1 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : (n : ℝ) ≤ supN (x - y) := by exact_mod_cast (not_le.mp hlt).le
    rw [sub_nonpos, one_le_div h1]
    exact h2
  · exact absurd (ite_eq_right hQ) h

/-- The cutoff lives on a neighbourhood of comparable volume. -/
lemma card_gam_supp {n : ℕ} (hn : 1 ≤ n) (hnL : n ≤ L) (Q : Fin d → Fin (L + 1)) :
    (Finset.univ.filter fun x : Site d L => gam n Q x ≠ 0).card ≤ (7 * n) ^ d := by
  rcases (Finset.univ.filter fun x : Site d L => gam n Q x ≠ 0).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h]; exact Nat.zero_le _
  obtain ⟨y₀, hy₀, -⟩ := exists_near_of_gam hn (Finset.mem_filter.mp hx₀).2
  refine (card_near _ y₀ (3 * n) fun x hx => ?_).trans (Nat.pow_le_pow_left (by omega) d)
  obtain ⟨y, hy, hxy⟩ := exists_near_of_gam hn (Finset.mem_filter.mp hx).2
  obtain ⟨v, hv, hv'⟩ := near_of_supN hxy
  obtain ⟨w, hw, hw'⟩ := Crossover.near_of_cell hn hnL ((torCell_eq_iff n y₀ y).mp (hy₀.trans hy.symm))
  refine ⟨fun j => w j + v j, fun j => ?_, ?_⟩
  · have h1 := abs_add_le (w j) (v j)
    have h2 := hv j
    have h3 := hw j
    push_cast at *
    linarith
  · rw [hv', hw']
    funext j
    push_cast
    ring

/-- Boundedly many cutoffs meet at one site. -/
lemma card_gam_overlap {n : ℕ} (hn : 1 ≤ n) (hnL : n ≤ L) (x : Site d L) :
    (Finset.univ.filter fun Q : Fin d → Fin (L + 1) => gam n Q x ≠ 0).card ≤ 7 ^ d := by
  set T := Finset.univ.filter fun Q : Fin d → Fin (L + 1) => gam n Q x ≠ 0 with hT
  set S := Finset.univ.filter fun y : Site d L => gam n (torCell n y) x ≠ 0 with hS
  have h1 : S.card ≤ (7 * n) ^ d := by
    refine (card_near _ x (3 * n) fun y hy => ?_).trans (Nat.pow_le_pow_left (by omega) d)
    obtain ⟨z, hz, hxz⟩ := exists_near_of_gam hn (Finset.mem_filter.mp hy).2
    obtain ⟨v, hv, hv'⟩ := near_of_supN hxz
    obtain ⟨w, hw, hw'⟩ := Crossover.near_of_cell hn hnL ((torCell_eq_iff n z y).mp hz)
    refine ⟨fun j => w j - v j, fun j => ?_, ?_⟩
    · have h1 := abs_sub (w j) (v j)
      have h2 := hv j
      have h3 := hw j
      push_cast at *
      linarith
    · rw [hw', hv']
      funext j
      push_cast
      ring
  have h2 : S.card = ∑ Q ∈ T, (S.filter fun y => torCell n y = Q).card :=
    Finset.card_eq_sum_card_fiberwise fun y hy => by
      simpa [hT] using (Finset.mem_filter.mp hy).2
  have h3 : ∀ Q ∈ T, n ^ d ≤ (S.filter fun y => torCell n y = Q).card := by
    intro Q hQ
    have hQ' := (Finset.mem_filter.mp hQ).2
    obtain ⟨y, hy, -⟩ := exists_near_of_gam hn hQ'
    have h4 : (S.filter fun z => torCell n z = Q) =
        Finset.univ.filter fun z : Site d L => Crossover.cell n z = Crossover.cell n y := by
      ext z
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← torCell_eq_iff, hy]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hQ', h⟩⟩
    rw [h4]
    exact Crossover.card_cell hn (Crossover.cell_mem_cells hn hnL y)
  have h4 : T.card * n ^ d ≤ 7 ^ d * n ^ d := by
    rw [← mul_pow]
    refine le_trans ?_ h1
    rw [h2, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ h3
  exact Nat.le_of_mul_le_mul_right h4 (pow_pos hn d)

/-! ### Products of cell maximizers -/

/-- The bonds inside the union of the cells in `I`. -/
def cellsGraph (l : ℕ) (I : Finset (Fin d → Fin (L + 1))) : SimpleGraph (Site d L) where
  Adj x y := (torusGraph d L).Adj x y ∧ torCell l x ∈ I ∧ torCell l y ∈ I
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => (torusGraph d L).loopless.irrefl x h.1⟩

instance (l : ℕ) (I : Finset (Fin d → Fin (L + 1))) : DecidableRel (cellsGraph l I).Adj := fun x y => by
  unfold cellsGraph; infer_instance

lemma torCell_cubeEquiv (l : ℕ) (x : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => L}) :
    torCell l (ExDensity.cubeEquiv d L x) = cellOf l L x.1 := by
  have h : torCell l (ExDensity.cubeEquiv d L x) =
      cellOf l L ((ExDensity.cubeEquiv d L).symm (ExDensity.cubeEquiv d L x)).1 := rfl
  rw [h, Equiv.symm_apply_apply]

lemma cellSites_card_eq (l : ℕ) (i : Fin d → Fin (L + 1)) :
    (cellSites d l L i).card = cellCard d L l i := by
  unfold cellCard
  symm
  refine Finset.card_bij (fun x _ => ((ExDensity.cubeEquiv d L).symm x).1) (fun x hx => ?_)
    (fun x _ y _ h => (ExDensity.cubeEquiv d L).symm.injective (Subtype.ext h)) fun y hy => ?_
  · exact Finset.mem_filter.mpr ⟨((ExDensity.cubeEquiv d L).symm x).2, (Finset.mem_filter.mp hx).2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
    refine ⟨ExDensity.cubeEquiv d L ⟨y, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [torCell_cubeEquiv]; exact h2
    · rw [Equiv.symm_apply_apply]

/-- The exchange maximum of the lattice sites in the cells of `I` is reached on the torus. -/
lemma regMax_le_cellsGraph (l : ℕ) (I : Finset (Fin d → Fin (L + 1))) :
    ExDensity.regMax ((latBox (0 : Fin d → ℤ) fun _ => L).filter fun x => cellOf l L x ∈ I) ≤
      exMax (cellsGraph (L := L) l I) := by
  classical
  let P : Site d L → Prop := fun x => torCell l x ∈ I
  let U := (latBox (0 : Fin d → ℤ) fun _ => L).filter fun x => cellOf l L x ∈ I
  let e : {x // x ∈ U} ≃ {x : Site d L // P x} :=
    { toFun := fun x => ⟨ExDensity.cubeEquiv d L ⟨x.1, (Finset.mem_filter.mp x.2).1⟩, by
        change torCell l _ ∈ I
        rw [torCell_cubeEquiv]; exact (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y => ⟨((ExDensity.cubeEquiv d L).symm y.1).1,
        Finset.mem_filter.mpr ⟨((ExDensity.cubeEquiv d L).symm y.1).2, y.2⟩⟩
      left_inv := fun x => by apply Subtype.ext; simp
      right_inv := fun y => by apply Subtype.ext; simp }
  let K : SimpleGraph {x // x ∈ U} := (subGraph (cellsGraph (L := L) l I) P).comap e
  have hK : ∀ x y, K.Adj x y ↔ (subGraph (cellsGraph (L := L) l I) P).Adj (e x) (e y) :=
    fun x y => Iff.rfl
  have : DecidableRel K.Adj := fun x y => decidable_of_iff _ (hK x y).symm
  have h1 : exMax K = exMax (subGraph (cellsGraph (L := L) l I) P) := ExDensity.exMax_congr e hK
  have h2 : ExDensity.regMax U ≤ exMax K := by
    refine ExDensity.exMax_mono fun x y hxy => ?_
    refine ⟨⟨fun h => (regionGraph U).ne_of_adj hxy (e.injective (Subtype.ext h)), ?_⟩, (e x).2, (e y).2⟩
    obtain ⟨j, hj | hj⟩ := hxy
    · exact ⟨j, Or.inl (ExDensity.cubeEquiv_add d L _ _ j hj)⟩
    · exact ⟨j, Or.inr (ExDensity.cubeEquiv_add d L _ _ j hj)⟩
  have h3 := ExDensity.exMax_sub_add_le (cellsGraph (L := L) l I) P
  have h4 := ExDensity.exMax_nonneg (subGraph (cellsGraph (L := L) l I) fun x => ¬P x)
  change ExDensity.regMax U ≤ _
  linarith

omit [NeZero L] in
/-- Any set of cells carries a spin state with almost the maximal number of singlets in total. -/
theorem exists_cell_state (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (I : Finset (Fin d → Fin (L + 1))), 1 ≤ l → l ≤ L →
      ∃ D : TJConf (Site d L) → ℝ, SuppOn (fun η => holes η = ∅) D ∧ nsq D = 1 ∧
        ∑ i ∈ I, (exchangeDensity d - C / l) * cellCard d L l i ≤
          1 / 2 * ∑ x, ∑ y, if (torusGraph d L).Adj x y ∧ torCell l x ∈ I ∧ torCell l y ∈ I then
            sngl x y D else 0 := by
  classical
  obtain ⟨C, hC, hbox⟩ := exchange_box d hd
  refine ⟨C, hC, fun L _ l I hl hlL => ?_⟩
  obtain ⟨D, h1, h2, h3⟩ := ExDensity.exists_exMax (cellsGraph (L := L) l I)
  refine ⟨D, fun η hη => h1 η fun h => hη (Finset.card_eq_zero.mp h), h2, ?_⟩
  rw [Crossover.qf_exchangeMat] at h3
  have h4 : 1 / 2 * (∑ x, ∑ y, if (torusGraph d L).Adj x y ∧ torCell l x ∈ I ∧ torCell l y ∈ I then
      sngl x y D else 0) = exMax (cellsGraph (L := L) l I) := h3
  rw [h4]
  refine le_trans ?_ (regMax_le_cellsGraph l I)
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (ExDensity.sum_fibre_le (cellOf l L) I _)
  have h5 : ((latBox (0 : Fin d → ℤ) fun _ => L).filter fun x => cellOf l L x ∈ I).filter
      (fun x => cellOf l L x = i) = cellSites d l L i := by
    ext x
    simp only [cellSites, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hi⟩, h.2⟩⟩
  rw [h5, ← cellSites_card_eq]
  rcases (cellSites d l L i).eq_empty_or_nonempty with h6 | h6
  · rw [h6]
    simpa using ExDensity.exMax_nonneg _
  · obtain ⟨h7, h8⟩ := Measurement.cellSites_eq hl hlL h6
    rw [h8]
    have := (abs_le.mp (hbox l (fun j => (((i j : ℕ) * l : ℕ) : ℤ)) _ hl h7)).1
    change _ ≤ exMax (regionGraph _)
    linarith

end HubbardCoexistence.Phys.PhaseCutoff
