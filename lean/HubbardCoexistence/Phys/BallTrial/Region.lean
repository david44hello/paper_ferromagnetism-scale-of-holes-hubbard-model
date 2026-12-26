-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
import HubbardCoexistence.Phys.CubeTrial.Exterior
import Mathlib.Tactic.Linarith

/-!
# A finite region of the lattice inside a torus

A region inside a box of side at most `L - 2` embeds into the torus of side `L` as an induced subgraph.
This file compares the exchange constants and counts the bonds that leave the region.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.BallTrial

open scoped BigOperators InnerProductSpace

/-! ### Exchange -/

section Exchange

variable {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- The exchange constant depends only on the graph up to isomorphism. -/
theorem exMax_congr (e : W ≃ W') (G : SimpleGraph W) [DecidableRel G.Adj] (G' : SimpleGraph W')
    [DecidableRel G'.Adj] (h : ∀ x y, G'.Adj (e x) (e y) ↔ G.Adj x y) : exMax G = exMax G' := by
  unfold exMax
  congr 1
  let E : TJConf W ≃ TJConf W' := Equiv.arrowCongr e (Equiv.refl _)
  have hE : ∀ (η : TJConf W) x, E η (e x) = η x := fun η x => by
    simp [E, Equiv.arrowCongr]
  have hswap : ∀ (η : TJConf W) x y, swapAt (e x) (e y) (E η) = E (swapAt x y η) := by
    intro η x y
    funext z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [hE]
    unfold swapAt
    rw [Function.comp_apply, Function.comp_apply, ← hE η]
    by_cases h1 : w = x
    · subst h1; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2 : w = y
      · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (e.injective.ne h1) (e.injective.ne h2)]
  refine bot_congr E (fun _ => 1) (fun _ => one_mul 1) (fun η => ?_) fun η' η _ _ => ?_
  · have : (holes (E η)) = (holes η).map e.toEmbedding := by
      ext z
      obtain ⟨w, rfl⟩ := e.surjective z
      simp [holes, hE]
    rw [this, Finset.card_map]
  · rw [one_mul, one_mul, neg_inj]
    unfold exchangeMat
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine if_congr (h x y) ?_ rfl
    unfold singletMat
    rw [hE, hE, hswap]
    simp only [E.injective.eq_iff]

/-- Without vacancies the energy is minus the exchange constant. -/
theorem neg_exMax_le (G : SimpleGraph W) [DecidableRel G.Adj] {J : ℝ} (hJ : 0 ≤ J) :
    -(J * exMax G) ≤ eTJ G J 0 := by
  unfold eTJ
  refine le_bot ⟨fun _ => some 0, by simp [holes]⟩ fun ψ hψ h1 => ?_
  have hhop : qf (tjHopMat (stdSign W) G) ψ = 0 := by
    rw [CubeTrial.qf_tjHopMat_eq, neg_eq_zero]
    refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hc
    · have : ψ η = 0 := hψ η fun hcard => by
        have hx : x ∈ holes η := CubeTrial.mem_holes.mpr hc.2.1
        rw [Finset.card_eq_zero.mp hcard] at hx
        exact absurd hx (Finset.notMem_empty x)
      rw [this, inner_zero_right, mul_zero]
    · rfl
  have hex := bot_mul_nsq_le_real (fun η' η => -exchangeMat G η' η) _ hψ
  have hneg : qf (fun η' η => -exchangeMat G η' η) ψ = -qf (exchangeMat G) ψ := by
    have := qf_mul_mat (-1) (exchangeMat G) ψ
    simpa only [neg_one_mul] using this
  rw [h1, mul_one, hneg] at hex
  unfold tjMat
  rw [qf_sub_mat, qf_mul_mat, hhop, zero_sub, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hJ
  unfold exMax
  linarith

/-- Removing a region from the undoped lattice costs at most its exchange constant and the cut bonds. -/
theorem eTJ_compl_le (G : SimpleGraph W) [DecidableRel G.Adj] (p : W → Prop) [DecidablePred p] {J : ℝ}
    (hJ : 0 ≤ J) :
    eTJ (subGraph G fun x => ¬p x) J 0 ≤ eTJ G J 0 + J * (exMax (subGraph G p) + cutSize G p) := by
  have hne : ∃ η : TJConf W, (holes η).card = 0 ∧ ∀ x ∈ holes η, (fun _ : W => False) x :=
    ⟨fun _ => some 0, by simp [holes], fun x hx => by simp [holes] at hx⟩
  have h1 := tj_split_lower G p J 0 (fun _ => False) (fun _ h => h.elim) hne
  have h2 := tj_cut G p J hJ 0 (fun _ => False) (fun _ _ h => h.elim) hne
  have h3 := neg_exMax_le (subGraph G p) hJ
  have hP : (fun η : TJConf W => (holes η).card = 0 ∧ ∀ x ∈ holes η, (fun _ : W => False) x) =
      fun η => (holes η).card = 0 := by
    funext η
    refine propext ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
    rw [Finset.card_eq_zero.mp h] at hx
    exact absurd hx (Finset.notMem_empty x)
  rw [hP] at h1 h2
  change _ ≤ eTJ G J 0 at h2
  linarith

end Exchange

/-! ### The embedding into the torus -/

section Embed

variable {d L : ℕ}

/-- Reduction of the coordinates modulo `L`. -/
def toTorus (L : ℕ) (x : Fin d → ℤ) : Site d L := fun j => (x j : ZMod L)

theorem toTorus_add (x y : Fin d → ℤ) : toTorus L (x + y) = toTorus L x + toTorus L y := by
  funext j; simp [toTorus]

theorem toTorus_single (j : Fin d) : toTorus L (Pi.single j 1) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h; simp [toTorus]
  · simp [toTorus, h]

theorem toTorus_injOn_near {x y : Fin d → ℤ} (h : ∀ i, |x i - y i| < L)
    (he : toTorus L x = toTorus L y) : x = y := by
  funext i
  have h1 : ((x i : ℤ) : ZMod L) = (y i : ℤ) := congrFun he i
  have h2 : (L : ℤ) ∣ x i - y i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h1, sub_self]
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h2 (h i))

/-- The image of the region in the torus. -/
def InRegion (L : ℕ) (S : Finset (Fin d → ℤ)) (a : Site d L) : Prop := a ∈ S.image (toTorus L)

instance (S : Finset (Fin d → ℤ)) : DecidablePred (InRegion L S) := fun a => by
  unfold InRegion; infer_instance

variable {n : ℕ} {c : Fin d → ℤ} {S : Finset (Fin d → ℤ)}

theorem abs_sub_lt (hS : S ⊆ latBox c fun _ => n) {x y : Fin d → ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (i : Fin d) : |x i - y i| < n := by
  have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (hS hx) i)
  have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (hS hy) i)
  simp only at h1 h2
  rw [abs_lt]
  constructor <;> omega

theorem toTorus_injOn (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) :
    Set.InjOn (toTorus L) (S : Set (Fin d → ℤ)) := fun x hx y hy h =>
  toTorus_injOn_near (fun i => (abs_sub_lt hS (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy) i).trans
    (by omega)) h

theorem step_of_torus (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) {x y : Fin d → ℤ} (hx : x ∈ S)
    (hy : y ∈ S) {j : Fin d} (h : toTorus L y = toTorus L x + Pi.single j 1) : y = x + Pi.single j 1 := by
  refine toTorus_injOn_near (L := L) (fun i => ?_) (by rw [h, toTorus_add, toTorus_single])
  have h1 := abs_lt.mp (abs_sub_lt hS hy hx i)
  have h2 : (Pi.single j 1 : Fin d → ℤ) i = 0 ∨ (Pi.single j 1 : Fin d → ℤ) i = 1 := by
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [Pi.add_apply, abs_lt]
  constructor <;> rcases h2 with h2 | h2 <;> omega

theorem torus_adj_iff (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) {x y : Fin d → ℤ} (hx : x ∈ S)
    (hy : y ∈ S) : (torusGraph d L).Adj (toTorus L x) (toTorus L y) ↔ (latGraph d).Adj x y := by
  constructor
  · rintro ⟨_, j, h | h⟩
    · exact ⟨j, Or.inl (step_of_torus hL hS hx hy h)⟩
    · exact ⟨j, Or.inr (step_of_torus hL hS hy hx h)⟩
  · intro h
    refine ⟨fun e => (latGraph d).ne_of_adj h (toTorus_injOn hL hS (Finset.mem_coe.mpr hx)
      (Finset.mem_coe.mpr hy) e), ?_⟩
    obtain ⟨j, h | h⟩ := h
    · exact ⟨j, Or.inl (by rw [h, toTorus_add, toTorus_single])⟩
    · exact ⟨j, Or.inr (by rw [h, toTorus_add, toTorus_single])⟩

/-- The region and its image in the torus. -/
def regionEquiv (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) :
    {x // x ∈ S} ≃ {a : Site d L // InRegion L S a} :=
  Equiv.ofBijective (fun x => ⟨toTorus L x.1, Finset.mem_image_of_mem _ x.2⟩) <| by
    constructor
    · intro x y h
      exact Subtype.ext (toTorus_injOn hL hS (Finset.mem_coe.mpr x.2) (Finset.mem_coe.mpr y.2)
        (congrArg Subtype.val h))
    · rintro ⟨a, ha⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨⟨x, hx⟩, rfl⟩

theorem regionEquiv_adj (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) (x y : {x // x ∈ S}) :
    (subGraph (torusGraph d L) (InRegion L S)).Adj (regionEquiv hL hS x) (regionEquiv hL hS y) ↔
      (regionGraph S).Adj x y := torus_adj_iff hL hS x.2 y.2

variable [NeZero L]

theorem exMax_region (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) :
    exMax (subGraph (torusGraph d L) (InRegion L S)) = exMax (regionGraph S) :=
  (exMax_congr (regionEquiv hL hS) _ _ (regionEquiv_adj hL hS)).symm

/-- The lattice neighbour in a direction and an orientation. -/
def latNbr (x : Fin d → ℤ) (q : Fin d × Bool) : Fin d → ℤ :=
  if q.2 then x + Pi.single q.1 1 else x - Pi.single q.1 1

theorem latBoundary_eq (S : Finset (Fin d → ℤ)) :
    latBoundary S = ((S ×ˢ (Finset.univ : Finset (Fin d × Bool))).filter fun q =>
      latNbr q.1 q.2 ∉ S).card := by
  unfold latBoundary
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [latNbr]

/-- The bonds that leave the region in the torus. -/
theorem cutSize_region_le (S : Finset (Fin d → ℤ)) :
    cutSize (torusGraph d L) (InRegion L S) ≤ 2 * latBoundary S := by
  let A : Finset (Site d L × Site d L) := Finset.univ.filter fun q =>
    (torusGraph d L).Adj q.1 q.2 ∧ InRegion L S q.1 ∧ ¬InRegion L S q.2
  have hA : A.card ≤ latBoundary S := by
    rw [latBoundary_eq]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
      (f := fun q : (Fin d → ℤ) × (Fin d × Bool) => (toTorus L q.1, toTorus L (latNbr q.1 q.2))))
    rintro ⟨a, b⟩ hab
    obtain ⟨⟨_, j, h⟩, ha, hb⟩ := (Finset.mem_filter.mp hab).2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have key : ∀ o : Bool, toTorus L (latNbr x (j, o)) = b → (toTorus L x, b) ∈
        ((S ×ˢ (Finset.univ : Finset (Fin d × Bool))).filter fun q => latNbr q.1 q.2 ∉ S).image
          fun q => (toTorus L q.1, toTorus L (latNbr q.1 q.2)) := by
      rintro o rfl
      refine Finset.mem_image.mpr ⟨(x, j, o), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, fun hm => hb ?_⟩, rfl⟩
      exact Finset.mem_image_of_mem _ hm
    rcases h with h | h
    · refine key true ?_
      simp only at h
      rw [h]
      simp [latNbr, toTorus_add, toTorus_single]
    · refine key false ?_
      have h1 : toTorus L (latNbr x (j, false)) + Pi.single j 1 = toTorus L x := by
        rw [← toTorus_single, ← toTorus_add]
        simp [latNbr]
      exact add_right_cancel (h1.trans h)
  have hsplit : (Finset.univ.filter fun q : Site d L × Site d L =>
      (torusGraph d L).Adj q.1 q.2 ∧ ¬(InRegion L S q.1 ↔ InRegion L S q.2)) ⊆
        A ∪ A.map (Equiv.prodComm _ _).toEmbedding := by
    rintro ⟨a, b⟩ hab
    obtain ⟨hadj, hne⟩ := (Finset.mem_filter.mp hab).2
    simp only at hadj hne
    rw [Finset.mem_union]
    by_cases ha : InRegion L S a
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, ha, fun hb => hne (iff_of_true ha hb)⟩
    · right
      have hb : InRegion L S b := by
        by_contra hb
        exact hne (iff_of_false ha hb)
      exact Finset.mem_map.mpr ⟨(b, a), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hadj.symm, hb, ha⟩, rfl⟩
  unfold cutSize
  refine (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_map]
  omega

end Embed

end HubbardCoexistence.Phys.BallTrial
