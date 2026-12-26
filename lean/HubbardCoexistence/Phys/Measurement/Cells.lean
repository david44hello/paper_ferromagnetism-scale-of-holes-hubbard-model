-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.TheoremTwo
public import HubbardCoexistence.Phys.ExchangeDensity
public import HubbardCoexistence.Phys.Measurement.Defs
import Mathlib

/-! # Cells of a cube and the largest exchange inside a cell -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Measurement

open scoped BigOperators InnerProductSpace

/-! ### Exchange inside a region -/

section Exchange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exchange form of any state, vacancies allowed, is at most the largest exchange sum. -/
lemma qf_exchange_le_exMax (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → ℝ) :
    qf (exchangeMat G) ψ ≤ exMax G * nsq ψ := by
  have hfill := exchange_fill G ψ
  have hX : ∀ X : Finset V,
      qf (exchangeMat G) (fun η => if FilledUp X η then ψ (vacate X η) else 0) ≤
        exMax G * nsq fun η => if FilledUp X η then ψ (vacate X η) else 0 := by
    intro X
    refine Crossover.qf_exchange_le G fun η hη => ?_
    have : ¬FilledUp X η := fun hf => hη (by simp [holes, hf.1])
    simp [this]
  have hn : ∑ X : Finset V, nsq (fun η => if FilledUp X η then ψ (vacate X η) else 0) = nsq ψ := by
    unfold nsq
    have : ∀ X : Finset V,
        ∑ η, ‖(if FilledUp X η then ψ (vacate X η) else 0)‖ ^ 2 =
          ∑ ζ, if holes ζ = X then ‖ψ ζ‖ ^ 2 else 0 := by
      intro X
      rw [← sum_filledUp X fun ζ => ‖ψ ζ‖ ^ 2]
      refine Finset.sum_congr rfl fun η _ => ?_
      split_ifs <;> simp
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    simp
  have := hfill.trans (Finset.sum_le_sum fun X _ => hX X)
  rwa [← Finset.mul_sum, hn] at this

lemma qf_exchange_le_exMax_complex (G : SimpleGraph V) [DecidableRel G.Adj] (φ : TJConf V → ℂ) :
    qf (exchangeMat G) φ ≤ exMax G * nsq φ := by
  have h1 : qf (exchangeMat G) φ =
      qf (exchangeMat G) (fun η => (φ η).re) + qf (exchangeMat G) fun η => (φ η).im := by
    unfold qf
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, RCLike.inner_apply, conj_trivial]
    ring
  have h2 : nsq φ = nsq (fun η => (φ η).re) + nsq fun η => (φ η).im := by
    unfold nsq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  rw [h1, h2, mul_add]
  exact add_le_add (qf_exchange_le_exMax G _) (qf_exchange_le_exMax G _)

/-- Exchange bonds inside a region, the rest of the lattice being a register. -/
lemma region_exchange_le (p : V → Prop) [DecidablePred p] (G : SimpleGraph {x // p x})
    [DecidableRel G.Adj] (φ : TJConf V → ℂ) :
    (1 / 2) * ∑ u : {x // p x}, ∑ v : {x // p x},
        (if G.Adj u v then Crossover.sngl u.1 v.1 φ else 0) ≤ exMax G * nsq φ := by
  let e := Equiv.piEquivPiSubtypeProd p fun _ => Option (Fin 2)
  have hin : ∀ (ζ : TJConf {x // p x}) (ρ : TJConf {x // ¬p x}) (u : {x // p x}),
      e.symm (ζ, ρ) u.1 = ζ u := by
    intro ζ ρ u
    exact congrFun (congrArg Prod.fst (e.apply_symm_apply (ζ, ρ))) u
  have hout : ∀ (ζ : TJConf {x // p x}) (ρ : TJConf {x // ¬p x}) (u : {x // ¬p x}),
      e.symm (ζ, ρ) u.1 = ρ u := by
    intro ζ ρ u
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply (ζ, ρ))) u
  have hsw : ∀ (ζ : TJConf {x // p x}) (ρ : TJConf {x // ¬p x}) (u v : {x // p x}),
      swapAt u.1 v.1 (e.symm (ζ, ρ)) = e.symm (swapAt u v ζ, ρ) := by
    intro ζ ρ u v
    funext z
    by_cases hz : p z
    · have : Equiv.swap u.1 v.1 z = (Equiv.swap u v ⟨z, hz⟩).1 :=
        Subtype.val_injective.swap_apply u v ⟨z, hz⟩
      rw [hin _ ρ ⟨z, hz⟩]
      unfold swapAt
      rw [Function.comp_apply, Function.comp_apply, this, hin]
    · rw [hout _ ρ ⟨z, hz⟩]
      unfold swapAt
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (fun h => hz (by rw [h]; exact u.2))
        (fun h => hz (by rw [h]; exact v.2))]
      exact hout ζ ρ ⟨z, hz⟩
  have hsn : ∀ u v : {x // p x}, Crossover.sngl u.1 v.1 φ =
      ∑ ρ : TJConf {x // ¬p x}, Crossover.sngl u v fun ζ => φ (e.symm (ζ, ρ)) := by
    intro u v
    unfold Crossover.sngl
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hin, hsw]
  have hn : nsq φ = ∑ ρ : TJConf {x // ¬p x}, nsq fun ζ => φ (e.symm (ζ, ρ)) := by
    unfold nsq
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hq : (1 / 2) * ∑ u : {x // p x}, ∑ v : {x // p x},
        (if G.Adj u v then Crossover.sngl u.1 v.1 φ else 0) =
      ∑ ρ : TJConf {x // ¬p x}, qf (exchangeMat G) fun ζ => φ (e.symm (ζ, ρ)) := by
    simp_rw [Crossover.qf_exchangeMat, ← Finset.mul_sum]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · exact hsn u v
    · simp
  rw [hq, hn, Finset.mul_sum]
  exact Finset.sum_le_sum fun ρ _ => qf_exchange_le_exMax_complex G _

/-- The largest exchange sum depends only on the graph. -/
lemma exMax_congr {W : Type*} [Fintype W] [DecidableEq W] (e : V ≃ W) (G : SimpleGraph V)
    [DecidableRel G.Adj] (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (h : ∀ x y, G.Adj x y ↔ G'.Adj (e x) (e y)) : exMax G = exMax G' := by
  let E : TJConf V ≃ TJConf W := e.arrowCongr (Equiv.refl _)
  have hE : ∀ (η : TJConf V) (x : V), E η (e x) = η x := fun η x => by simp [E]
  have hsw : ∀ (η : TJConf V) (x y : V), swapAt (e x) (e y) (E η) = E (swapAt x y η) := by
    intro η x y
    funext z
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [hE]
    unfold swapAt
    rw [Function.comp_apply, Function.comp_apply, e.injective.swap_apply, hE]
  unfold exMax
  congr 1
  refine bot_congr E (fun _ => 1) (fun _ => one_mul 1) (fun η => ?_) fun η' η _ _ => ?_
  · have : holes (E η) = (holes η).map e.toEmbedding := by
      ext z
      obtain ⟨z, rfl⟩ := e.surjective z
      simp [holes, hE]
    rw [this, Finset.card_map]
  · rw [one_mul, one_mul]
    congr 1
    unfold exchangeMat
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [← h, singletMat, hE, hsw, E.apply_eq_iff_eq]

end Exchange

/-! ### The cells are boxes -/

/-- Side of the interval with index `a`. -/
def sideLen (l m a : ℕ) : ℕ := if a + 1 < m / l then l else m - a * l

lemma sideLen_bounds {l m a : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) (ha : a ≤ m / l - 1) :
    l ≤ sideLen l m a ∧ sideLen l m a ≤ 2 * l := by
  have hM : 1 ≤ m / l := (Nat.one_le_div_iff hl).mpr hlm
  unfold sideLen
  split_ifs with h
  · omega
  · have ha' : a = m / l - 1 := by omega
    have h1 : m / l * l ≤ m := Nat.div_mul_le_self m l
    have h2 : m < (m / l + 1) * l := by
      have := Nat.lt_div_mul_add (a := m) hl; linarith
    obtain ⟨M, hMe⟩ : ∃ M, m / l = M + 1 := ⟨m / l - 1, by omega⟩
    rw [hMe] at h1 h2 ha'
    have : a = M := by omega
    subst this
    have e1 : (a + 1) * l = a * l + l := by ring
    have e2 : (a + 1 + 1) * l = a * l + 2 * l := by ring
    omega

lemma idx_eq_iff {l m t a : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) (ht : t < m) (ha : a ≤ m / l - 1) :
    min (min (t / l) (m / l - 1)) m = a ↔ a * l ≤ t ∧ t < a * l + sideLen l m a := by
  have hM : 1 ≤ m / l := (Nat.one_le_div_iff hl).mpr hlm
  have hMm : m / l ≤ m := Nat.div_le_self m l
  have h1 : a ≤ t / l ↔ a * l ≤ t := Nat.le_div_iff_mul_le hl
  have h2 : t / l < a + 1 ↔ t < (a + 1) * l := Nat.div_lt_iff_lt_mul hl
  have e1 : (a + 1) * l = a * l + l := by ring
  rw [e1] at h2
  unfold sideLen
  split_ifs with h
  · rw [← h1, ← h2]; omega
  · have ha' : a = m / l - 1 := by omega
    rw [← h1]
    have : t < a * l + (m - a * l) := by omega
    omega

section Cells

variable {d l m : ℕ}

lemma cellOf_le (hl : 1 ≤ l) (hlm : l ≤ m) (x : Fin d → ℤ) (j : Fin d) :
    (cellOf l m x j : ℕ) ≤ m / l - 1 := by
  change min (min _ _) _ ≤ _
  omega

lemma cellOf_eq_iff (hl : 1 ≤ l) (hlm : l ≤ m) {x : Fin d → ℤ}
    (hx : x ∈ latBox (0 : Fin d → ℤ) fun _ => m) {i : Fin d → Fin (m + 1)}
    (hi : ∀ j, (i j : ℕ) ≤ m / l - 1) :
    cellOf l m x = i ↔ x ∈ latBox (fun j => ((i j : ℕ) * l : ℕ)) fun j => sideLen l m (i j) := by
  have hx' : ∀ j, 0 ≤ x j ∧ x j < m := fun j => by
    have := Fintype.mem_piFinset.mp hx j
    rw [Finset.mem_Ico] at this
    simpa using this
  unfold latBox
  rw [Fintype.mem_piFinset, funext_iff]
  refine forall_congr' fun j => ?_
  rw [Fin.ext_iff, Finset.mem_Ico]
  have h0 := hx' j
  have key := idx_eq_iff (t := (x j).toNat) hl hlm (by omega) (hi j)
  change min (min ((x j).toNat / l) (m / l - 1)) m = _ ↔ _
  rw [key]
  push_cast
  omega

lemma cellSites_eq (hl : 1 ≤ l) (hlm : l ≤ m) {i : Fin d → Fin (m + 1)}
    (h : (cellSites d l m i).Nonempty) :
    (∀ j, l ≤ sideLen l m (i j) ∧ sideLen l m (i j) ≤ 2 * l) ∧
      cellSites d l m i = latBox (fun j => ((i j : ℕ) * l : ℕ)) fun j => sideLen l m (i j) := by
  obtain ⟨x, hx⟩ := h
  have hx2 := (Finset.mem_filter.mp hx).2
  have hi : ∀ j, (i j : ℕ) ≤ m / l - 1 := fun j => hx2 ▸ cellOf_le hl hlm x j
  refine ⟨fun j => sideLen_bounds hl hlm (hi j), ?_⟩
  ext y
  unfold cellSites
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact (cellOf_eq_iff hl hlm h1 hi).mp h2
  · intro hy
    have hy1 : y ∈ latBox (0 : Fin d → ℤ) fun _ => m := by
      unfold latBox at hy ⊢
      rw [Fintype.mem_piFinset] at hy ⊢
      intro j
      have h3 := hy j
      rw [Finset.mem_Ico] at h3 ⊢
      have h4 : (i j : ℕ) * l + sideLen l m (i j) ≤ m := by
        have hM : 1 ≤ m / l := (Nat.one_le_div_iff hl).mpr hlm
        have h5 : m / l * l ≤ m := Nat.div_mul_le_self m l
        have h6 : ((i j : ℕ) + 1) * l ≤ m / l * l := Nat.mul_le_mul_right l (by have := hi j; omega)
        have h7 : ((i j : ℕ) + 1) * l = (i j : ℕ) * l + l := by ring
        unfold sideLen
        split_ifs <;> omega
      rw [Pi.zero_apply]
      push_cast at h3
      have h8 : (((i j : ℕ) * l + sideLen l m (i j) : ℕ) : ℤ) ≤ m := by exact_mod_cast h4
      push_cast at h8
      have h9 : (0 : ℤ) ≤ ((i j : ℕ) : ℤ) * l := by positivity
      constructor <;> linarith
    exact ⟨hy1, (cellOf_eq_iff hl hlm hy1 hi).mpr hy⟩

lemma card_latBox (c : Fin d → ℤ) (ℓ : Fin d → ℕ) : (latBox c ℓ).card = ∏ j, ℓ j := by
  unfold latBox
  rw [Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ => by rw [Int.card_Ico]; omega

lemma cellSites_card (hl : 1 ≤ l) (hlm : l ≤ m) {i : Fin d → Fin (m + 1)}
    (h : (cellSites d l m i).Nonempty) : l ^ d ≤ (cellSites d l m i).card := by
  obtain ⟨h1, h2⟩ := cellSites_eq hl hlm h
  rw [h2, card_latBox]
  calc l ^ d = ∏ _j : Fin d, l := by simp
    _ ≤ _ := Finset.prod_le_prod' fun j _ => (h1 j).1

/-- Two sites of one cell are close. -/
lemma cell_close (hl : 1 ≤ l) (hlm : l ≤ m) {x y : Fin d → ℤ}
    (hx : x ∈ latBox (0 : Fin d → ℤ) fun _ => m) (hy : y ∈ latBox (0 : Fin d → ℤ) fun _ => m)
    (h : cellOf l m y = cellOf l m x) (j : Fin d) : |y j - x j| ≤ (2 * l : ℕ) := by
  have mx : x ∈ cellSites d l m (cellOf l m x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
  have my : y ∈ cellSites d l m (cellOf l m x) := Finset.mem_filter.mpr ⟨hy, h⟩
  obtain ⟨h1, h2⟩ := cellSites_eq hl hlm ⟨x, mx⟩
  rw [h2] at mx my
  have a := Fintype.mem_piFinset.mp mx j
  have b := Fintype.mem_piFinset.mp my j
  rw [Finset.mem_Ico] at a b
  dsimp only at a b
  have c := (h1 j).2
  rw [abs_le]
  constructor <;> omega

/-- The exchange inside a cell is at most the exchange density times its volume, up to `O(1/l)`. -/
theorem cell_exchange_le (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (l m : ℕ) (i : Fin d → Fin (m + 1)) (φ : TJConf {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m} → ℂ),
      1 ≤ l → l ≤ m → (cellSites d l m i).Nonempty →
      (1 / 2) * ∑ u, ∑ v, (if (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)).Adj u v ∧
          cellOf l m u.1 = i ∧ cellOf l m v.1 = i then Crossover.sngl u v φ else 0) ≤
        (exchangeDensity d + C / l) * (cellSites d l m i).card * nsq φ := by
  obtain ⟨C, hC, hbox⟩ := exchange_box d hd
  refine ⟨C, hC, fun l m i φ hl hlm hne => ?_⟩
  obtain ⟨h1, h2⟩ := cellSites_eq hl hlm hne
  set B := latBox (fun j => (((i j : ℕ) * l : ℕ) : ℤ)) fun j => sideLen l m (i j) with hB
  have hb := (abs_le.mp (hbox l (fun j => (((i j : ℕ) * l : ℕ) : ℤ)) _ hl h1)).2
  rw [← hB] at hb
  let p : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m} → Prop := fun x => cellOf l m x.1 = i
  let _ : DecidablePred p := fun x => inferInstanceAs (Decidable (cellOf l m x.1 = i))
  have hp : ∀ x : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m}, p x ↔ x.1 ∈ B := by
    intro x
    rw [← h2]
    unfold cellSites
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  have hBsub : ∀ x, x ∈ B → x ∈ latBox (0 : Fin d → ℤ) fun _ => m := fun x hx => by
    rw [← h2] at hx; exact (Finset.mem_filter.mp hx).1
  let e : {x // p x} ≃ {x // x ∈ B} :=
    { toFun := fun x => ⟨x.1.1, (hp x.1).mp x.2⟩
      invFun := fun x => ⟨⟨x.1, hBsub x.1 x.2⟩, (hp _).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let G : SimpleGraph {x // p x} := subGraph (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)) p
  have hcong : exMax G = exMax (regionGraph B) := exMax_congr e _ _ fun x y => Iff.rfl
  have h3 := region_exchange_le p G φ
  have h4 : ∑ u, ∑ v, (if (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)).Adj u v ∧
          cellOf l m u.1 = i ∧ cellOf l m v.1 = i then Crossover.sngl u v φ else 0) =
      ∑ u : {x // p x}, ∑ v : {x // p x}, (if G.Adj u v then Crossover.sngl u.1 v.1 φ else 0) := by
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun u hu => ?_) fun u => ?_
    · refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hu ⟨⟨u, h.2.1⟩, rfl⟩
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun v hv => ?_) fun v => ?_
    · exact ite_eq_right fun h => hv ⟨⟨v, h.2.2⟩, rfl⟩
    · refine if_congr ?_ rfl rfl
      exact ⟨fun h => ⟨h, u.2, v.2⟩, fun h => h.1⟩
  rw [h4]
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _))
  rw [hcong, h2]
  linarith

end Cells

end HubbardCoexistence.Phys.Measurement
