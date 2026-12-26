-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
public import HubbardCoexistence.Phys.Bridge
import HubbardCoexistence.Phys.Tensor.JoinTJ
import Mathlib

/-! # The exchange maximum of a finite graph

Variational characterization, dependence on the bond set, invariance under relabelling, splitting into
two regions, and the identification with the operator maximum. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

namespace ExDensity

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma exists_no_holes : ∃ η : TJConf V, (holes η).card = 0 :=
  ⟨fun _ => some 0, by simp [holes]⟩

lemma qf_neg_mat {κ : Type*} [Fintype κ] (A : κ → κ → ℝ) (ψ : κ → ℝ) :
    qf (fun s t => -A s t) ψ = -qf A ψ := by
  simp [qf]

lemma qf_exchangeMat (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → ℝ) :
    qf (exchangeMat G) ψ =
      (1 / 2) * ∑ x : V, ∑ y : V, if G.Adj x y then qf (singletMat x y) ψ else 0 := by
  have h : qf (exchangeMat G) ψ = qf (fun η' η => (1 / 2 : ℝ) *
      ∑ x : V, ∑ y : V, if G.Adj x y then singletMat x y η' η else 0) ψ := rfl
  rw [h, qf_mul_mat, Tensor.qf_sum_mat]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Tensor.qf_sum_mat]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · simp [qf]

variable (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- Every unit vector without vacancies bounds the exchange maximum from below. -/
lemma le_exMax {ψ : TJConf V → ℝ} (hψ : SuppOn (fun η => (holes η).card = 0) ψ) (h1 : nsq ψ = 1) :
    qf (exchangeMat G) ψ ≤ exMax G := by
  have h := bot_mul_nsq_le_real (fun η' η => -exchangeMat G η' η) _ hψ
  rw [h1, mul_one, qf_neg_mat] at h
  unfold exMax
  linarith

/-- The exchange maximum is attained. -/
lemma exists_exMax : ∃ ψ : TJConf V → ℝ, SuppOn (fun η => (holes η).card = 0) ψ ∧ nsq ψ = 1 ∧
    qf (exchangeMat G) ψ = exMax G := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_minimizer (fun η' η => -exchangeMat G η' η)
    (exists_no_holes (V := V))
  refine ⟨ψ, h1, h2, ?_⟩
  rw [qf_neg_mat] at h3
  unfold exMax
  linarith

lemma exMax_nonneg : 0 ≤ exMax G := by
  obtain ⟨ψ, -, -, h⟩ := exists_exMax G
  rw [← h, qf_exchangeMat]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  split_ifs
  · exact Tensor.qf_singletMat_nonneg x y ψ
  · exact le_rfl

variable {G G'} in
/-- More bonds, larger maximum. -/
lemma exMax_mono (h : ∀ x y, G.Adj x y → G'.Adj x y) : exMax G ≤ exMax G' := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_exMax G
  rw [← h3]
  refine le_trans ?_ (le_exMax G' h1 h2)
  rw [qf_exchangeMat, qf_exchangeMat]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
    (by norm_num)
  by_cases hG : G.Adj x y
  · simp [hG, h x y hG]
  · rw [ite_eq_right hG]
    split_ifs
    · exact Tensor.qf_singletMat_nonneg x y ψ
    · exact le_rfl

/-- Every bond that is missing in `G` costs at most one unit. -/
lemma exMax_le_add : exMax G' ≤ exMax G +
    ∑ x : V, ∑ y : V, if G'.Adj x y ∧ ¬G.Adj x y then (1 : ℝ) else 0 := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_exMax G'
  rw [← h3]
  have h4 := le_exMax G h1 h2
  rw [qf_exchangeMat] at h4 ⊢
  have h5 : ∑ x : V, ∑ y : V, (if G'.Adj x y then qf (singletMat x y) ψ else 0) ≤
      ∑ x : V, ∑ y : V, (if G.Adj x y then qf (singletMat x y) ψ else 0) +
        ∑ x : V, ∑ y : V, if G'.Adj x y ∧ ¬G.Adj x y then (1 : ℝ) else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have h6 := Tensor.qf_singletMat_nonneg x y ψ
    have h7 := h2 ▸ Tensor.qf_singletMat_le x y ψ
    by_cases hG : G.Adj x y <;> by_cases hG' : G'.Adj x y <;> simp [hG, hG', h6, h7]
  have h8 : (0 : ℝ) ≤ ∑ x : V, ∑ y : V, if G'.Adj x y ∧ ¬G.Adj x y then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num
  linarith

/-- The value depends only on the graph. -/
lemma exMax_congr {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : SimpleGraph W} [DecidableRel K.Adj] (e : V ≃ W) (h : ∀ x y, G.Adj x y ↔ K.Adj (e x) (e y)) :
    exMax G = exMax K := by
  unfold exMax
  congr 1
  refine bot_congr (Equiv.arrowCongr e (Equiv.refl _)) (fun _ => 1) (fun _ => one_mul 1) ?_ ?_
  · intro η
    have : holes (Equiv.arrowCongr e (Equiv.refl _) η) = (holes η).map e.toEmbedding := by
      ext w
      simp [holes, Equiv.arrowCongr]
    rw [this, Finset.card_map]
  · intro η' η _ _
    rw [one_mul, one_mul]
    congr 1
    unfold exchangeMat
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => if_congr (h x y).symm ?_ rfl
    have hsw : swapAt (e x) (e y) (Equiv.arrowCongr e (Equiv.refl _) η) =
        Equiv.arrowCongr e (Equiv.refl _) (swapAt x y η) := by
      funext w
      obtain ⟨z, rfl⟩ := e.surjective w
      simp only [swapAt, Equiv.arrowCongr, Equiv.coe_fn_mk, Function.comp_apply, Equiv.refl_apply,
        Equiv.symm_apply_apply]
      congr 1
      rw [e.symm_apply_eq, Equiv.swap_apply_def, Equiv.swap_apply_def]
      simp only [e.apply_eq_iff_eq]
      split_ifs <;> rfl
    unfold singletMat
    rw [hsw]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    simp [Equiv.arrowCongr]

/-- A configuration with opposite spins on one bond already gives half a unit. -/
lemma half_le_exMax {x y : V} (hxy : G.Adj x y) : 1 / 2 ≤ exMax G := by
  let η₀ : TJConf V := fun z => if z = x then some 0 else some 1
  have hne : y ≠ x := (G.ne_of_adj hxy).symm
  have hsupp : SuppOn (fun η : TJConf V => (holes η).card = 0) (Pi.single η₀ (1 : ℝ)) := by
    intro η hη
    refine Pi.single_eq_of_ne (fun h => hη ?_) _
    subst h
    simp only [holes, η₀, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _
    split_ifs <;> simp
  have hdiag : ∀ A : TJConf V → TJConf V → ℝ, qf A (Pi.single η₀ (1 : ℝ)) = A η₀ η₀ := by
    intro A
    unfold qf
    rw [Finset.sum_eq_single η₀, Finset.sum_eq_single η₀]
    · simp
    · intro η _ hη; simp [hη]
    · simp
    · intro η _ hη; simp [hη]
    · simp
  have hn : nsq (Pi.single η₀ (1 : ℝ) : TJConf V → ℝ) = 1 := by
    unfold nsq
    rw [Finset.sum_eq_single η₀] <;> simp +contextual
  refine le_trans ?_ (le_exMax G hsupp hn)
  have hterm : ∀ u v : V, G.Adj u v → (u = x ∧ v = y ∨ u = y ∧ v = x) →
      qf (singletMat u v) (Pi.single η₀ (1 : ℝ)) = 1 / 2 := by
    intro u v _ huv
    rw [hdiag]
    have hsw : η₀ ≠ swapAt u v η₀ := by
      intro h
      have := congrFun h x
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [swapAt, η₀, hne] at this
    have h1 : η₀ u ≠ none ∧ η₀ v ≠ none := by
      constructor <;> · simp only [η₀]; split_ifs <;> simp
    unfold singletMat
    rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_right hsw]
    norm_num
  rw [qf_exchangeMat]
  let F : V → V → ℝ := fun u v => if G.Adj u v then qf (singletMat u v) (Pi.single η₀ (1 : ℝ)) else 0
  have hF : ∀ u v, 0 ≤ F u v := by
    intro u v
    simp only [F]
    split_ifs
    · exact Tensor.qf_singletMat_nonneg _ _ _
    · exact le_rfl
  have h1 : 1 / 2 ≤ ∑ v, F x v := by
    refine le_trans ?_ (Finset.single_le_sum (fun v _ => hF x v) (Finset.mem_univ y))
    simp only [F]
    rw [ite_eq_left hxy, hterm x y hxy (Or.inl ⟨rfl, rfl⟩)]
  have h2 : 1 / 2 ≤ ∑ v, F y v := by
    refine le_trans ?_ (Finset.single_le_sum (fun v _ => hF y v) (Finset.mem_univ x))
    simp only [F]
    rw [ite_eq_left hxy.symm, hterm y x hxy.symm (Or.inr ⟨rfl, rfl⟩)]
  have h3 : ∑ v, F x v + ∑ v, F y v ≤ ∑ u, ∑ v, F u v := by
    rw [← Finset.sum_pair hne.symm (f := fun u => ∑ v, F u v)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun u _ _ => Finset.sum_nonneg fun v _ => hF u v
  change 1 / 2 ≤ 1 / 2 * ∑ u, ∑ v, F u v
  linarith

/-! ### Splitting -/

/-- At `J = 1` and without vacancies the projected bottom is minus the exchange maximum. -/
lemma bot_tj_eq (P : TJConf V → Prop) (hP : ∀ η, P η ↔ (holes η).card = 0) :
    bot (tjMat (stdSign V) G 1) P = -exMax G := by
  unfold exMax
  rw [neg_neg]
  refine bot_congr (Equiv.refl _) (fun _ => 1) (fun _ => one_mul 1) hP ?_
  intro η' η _ hη
  have h0 : ∀ x, η x ≠ none := by
    intro x hx
    have := (hP η).mp hη
    rw [Finset.card_eq_zero] at this
    have hmem : x ∈ holes η := by simp [holes, hx]
    simp [this] at hmem
  have h1 : tjHopMat (stdSign V) G η' η = 0 := by
    unfold tjHopMat
    simp [h0]
  simp [tjMat, h1]

variable (p : V → Prop) [DecidablePred p]

/-- Product states: the maximum is superadditive over the two parts. -/
lemma exMax_sub_add_le : exMax (subGraph G p) + exMax (subGraph G fun x => ¬p x) ≤ exMax G := by
  have h := tj_split_upper G p 1 zero_le_one 0 0 (Nat.zero_le _) (Nat.zero_le _)
  unfold eTJ at h
  rw [bot_tj_eq G _ (fun η => by rfl), bot_tj_eq _ _ (fun η => by rfl),
    bot_tj_eq _ _ (fun η => by rfl)] at h
  linarith

/-- Cutting the bonds between the two parts costs at most one unit each. -/
lemma exMax_le_sub_add : exMax G ≤ exMax (subGraph G p) + exMax (subGraph G fun x => ¬p x) +
    cutSize G p := by
  have hne : ∃ η : TJConf V, (holes η).card = 0 ∧ ∀ x ∈ holes η, (fun _ : V => False) x := by
    obtain ⟨η, hη⟩ := exists_no_holes (V := V)
    exact ⟨η, hη, by simp [Finset.card_eq_zero.mp hη]⟩
  have hP : ∀ η : TJConf V, ((holes η).card = 0 ∧ ∀ x ∈ holes η, (fun _ : V => False) x) ↔
      (holes η).card = 0 := by
    intro η
    refine ⟨And.left, fun h => ⟨h, by simp [Finset.card_eq_zero.mp h]⟩⟩
  have h1 := tj_split_lower G p 1 0 (fun _ => False) (fun _ h => h.elim) hne
  have h2 := tj_cut G p 1 zero_le_one 0 (fun _ => False) (fun _ _ h => h.elim) hne
  unfold eTJ at h1
  rw [bot_tj_eq _ _ (fun η => by rfl), bot_tj_eq _ _ (fun η => by rfl), bot_tj_eq _ _ hP] at h1
  rw [bot_tj_eq _ _ hP, bot_tj_eq _ _ hP] at h2
  linarith

end ExDensity

end HubbardCoexistence.Phys
