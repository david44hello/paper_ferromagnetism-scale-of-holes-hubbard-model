-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.DropletState.Frame
import Mathlib

/-! # Alignment of the spins in the droplet -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators Topology
open MeasureTheory Filter Modes Plaquette

variable {d : ℕ}

/-! ### Triangle inequality for exchanges -/

section Swap

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared change under the exchange of `p` and `q`, the vacancy being at `x`. -/
def swapCost (x p q : V) (w : TJConf V → H) : ℝ :=
  ∑ η, if η x = none then ‖w (swapAt p q η) - w η‖ ^ 2 else 0

omit [Fintype V] in
lemma swapAt_fix {x p q : V} (h1 : x ≠ p) (h2 : x ≠ q) (η : TJConf V) : swapAt p q η x = η x := by
  rw [swapAt, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

omit [Fintype V] in
lemma swapAt_conj {p q z : V} (hpz : p ≠ z) (hqz : q ≠ z) (hpq : p ≠ q) (η : TJConf V) :
    swapAt p q η = swapAt p z (swapAt q z (swapAt p z η)) := by
  funext y
  simp only [swapAt, Function.comp_apply]
  congr 1
  by_cases h1 : y = p
  · subst h1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hpq.symm hqz]
  · by_cases h2 : y = q
    · subst h2
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 hqz, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
    · by_cases h3 : y = z
      · subst h3
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hpq hpz, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h3,
          Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h3]

omit [InnerProductSpace ℝ H] in
lemma swapCost_nonneg (x p q : V) (w : TJConf V → H) : 0 ≤ swapCost x p q w :=
  Finset.sum_nonneg fun η _ => by split_ifs <;> positivity

omit [InnerProductSpace ℝ H] in
lemma swapCost_self (x p : V) (w : TJConf V → H) : swapCost x p p w = 0 :=
  Finset.sum_eq_zero fun η _ => by simp [swapAt_self]

omit [InnerProductSpace ℝ H] in
lemma swapCost_comm (x p q : V) (w : TJConf V → H) : swapCost x p q w = swapCost x q p w := by
  unfold swapCost
  refine Finset.sum_congr rfl fun η _ => ?_
  have : swapAt p q η = swapAt q p η := by simp [swapAt, Equiv.swap_comm]
  rw [this]

omit [InnerProductSpace ℝ H] in
lemma swapCost_triangle {x p q z : V} (hp : x ≠ p) (hq : x ≠ q) (hz : x ≠ z) (w : TJConf V → H) :
    swapCost x p q w ≤ 6 * swapCost x p z w + 3 * swapCost x q z w := by
  have n1 := swapCost_nonneg x p z w
  have n2 := swapCost_nonneg x q z w
  have n3 := swapCost_nonneg x p q w
  by_cases hpq : p = q
  · subst hpq; rw [swapCost_self]; positivity
  by_cases hpz : p = z
  · subst hpz; rw [swapCost_self, swapCost_comm x p q]; linarith
  by_cases hqz : q = z
  · subst hqz; linarith
  let G : TJConf V → ℝ := fun η => if η x = none then ‖w (swapAt p z η) - w η‖ ^ 2 else 0
  let G' : TJConf V → ℝ := fun η => if η x = none then ‖w (swapAt q z η) - w η‖ ^ 2 else 0
  have h1 : ∀ η, (if η x = none then ‖w (swapAt p q η) - w η‖ ^ 2 else 0) ≤
      3 * G (swapAt q z (swapAt p z η)) + 3 * G' (swapAt p z η) + 3 * G η := by
    intro η
    simp only [G, G', swapAt_fix hp hz, swapAt_fix hq hz]
    split_ifs with h
    · rw [swapAt_conj hpz hqz hpq]
      set u₁ := w (swapAt p z η)
      set u₂ := w (swapAt q z (swapAt p z η))
      set u₃ := w (swapAt p z (swapAt q z (swapAt p z η)))
      have e : u₃ - w η = (u₃ - u₂) + (u₂ - u₁) + (u₁ - w η) := by abel
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := u₃ - u₂) (b := u₂ - u₁)
        (c := u₁ - w η)) 2
      rw [e]
      nlinarith [sq_nonneg (‖u₃ - u₂‖ - ‖u₂ - u₁‖), sq_nonneg (‖u₂ - u₁‖ - ‖u₁ - w η‖),
        sq_nonneg (‖u₃ - u₂‖ - ‖u₁ - w η‖)]
    · simp
  refine (Finset.sum_le_sum fun η _ => h1 η).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_swapAt p z fun η => G (swapAt q z η), sum_swapAt q z G, sum_swapAt p z G']
  simp only [G, G', swapCost]
  ring

lemma holes_swapAt_card (p q : V) (η : TJConf V) : (holes (swapAt p q η)).card = (holes η).card := by
  have : holes (swapAt p q η) = (holes η).map (Equiv.swap p q).toEmbedding := by
    ext z
    rw [Finset.mem_map_equiv, Plaquette.mem_holes, Plaquette.mem_holes, Equiv.symm_swap]
    rfl
  rw [this, Finset.card_map]

omit [InnerProductSpace ℝ H] in
lemma oneVac_two' {w : TJConf V → H} (hw : OneVac w) (p q : V) {η : TJConf V} {x y : V}
    (hxy : x ≠ y) (hx : η x = none) (hy : η y = none) : w (swapAt p q η) = 0 := by
  refine hw _ fun h0 => ?_
  have h : (holes η).card = 1 := (holes_swapAt_card p q η).symm.trans h0
  have h1 := holes_eq_singleton h hx
  have h2 : y ∈ holes η := Plaquette.mem_holes.mpr hy
  rw [h1, Finset.mem_singleton] at h2
  exact hxy h2.symm

omit [InnerProductSpace ℝ H] in
/-- Singlets of a one-vacancy vector as exchange costs. -/
lemma singletIn_eq_swapCost {w : TJConf V → H} (hw : OneVac w) {x p q : V} (hp : x ≠ p) (hq : x ≠ q) :
    singletIn p q (fun η => η x = none) w = swapCost x p q w / 4 := by
  unfold singletIn swapCost
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · by_cases h1 : η p = none
    · simp [hx, h1, oneVac_two' hw p q hp hx h1, oneVac_two hw hp hx h1]
    · by_cases h2 : η q = none
      · simp [hx, h2, oneVac_two' hw p q hq hx h2, oneVac_two hw hq hx h2]
      · simp [hx, h1, h2]
  · simp [hx]

omit [InnerProductSpace ℝ H] in
lemma singletIn_at_vacancy (x q : V) (w : TJConf V → H) :
    singletIn x q (fun η => η x = none) w = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => h.2.1 h.1

omit [InnerProductSpace ℝ H] in
/-- Decomposition by the position of the vacancy. -/
lemma singletIn_true_eq {ψ : TJConf V → H} (hψ : OneVac ψ) (p q : V) :
    singletIn p q (fun _ => True) ψ = ∑ x, singletIn p q (fun η => η x = none) ψ := by
  unfold singletIn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : (holes η).card = 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    have hx' : η x = none := Plaquette.mem_holes.mp (by rw [hx]; exact Finset.mem_singleton_self x)
    rw [Finset.sum_eq_single x]
    · simp [hx']
    · intro y _ hy
      refine ite_eq_right fun h2 => hy ?_
      have : y ∈ holes η := Plaquette.mem_holes.mpr h2.1
      rwa [hx, Finset.mem_singleton] at this
    · simp
  · have h1 : ψ η = 0 := hψ η h
    have h2 : ψ (swapAt p q η) = 0 := hψ _ fun h0 => h ((holes_swapAt_card p q η).symm.trans h0)
    simp [h1, h2]

end Swap

section Region

variable {S : Finset (Fin d → ℤ)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Triangle inequality on the lattice. -/
lemma singAt_triangle {w : TJConf {x // x ∈ S} → H} (hw : OneVac w) {x p q z : Fin d → ℤ}
    (hz : z ∈ S) (hxz : x ≠ z) : singAt x p q w ≤ 6 * singAt x p z w + 3 * singAt x q z w := by
  have n1 := singAt_nonneg x p z w
  have n2 := singAt_nonneg x q z w
  by_cases h : x ∈ S ∧ p ∈ S ∧ q ∈ S
  swap
  · rw [singAt, dite_eq_right h]; positivity
  obtain ⟨hx, hp, hq⟩ := h
  rw [singAt, dite_eq_left ⟨hx, hp, hq⟩, singAt, dite_eq_left ⟨hx, hp, hz⟩, singAt,
    dite_eq_left ⟨hx, hq, hz⟩]
  rw [singAt, dite_eq_left ⟨hx, hp, hz⟩] at n1
  rw [singAt, dite_eq_left ⟨hx, hq, hz⟩] at n2
  by_cases hxp : x = p
  · subst hxp; rw [singletIn_at_vacancy]; positivity
  by_cases hxq : x = q
  · subst hxq; rw [singletIn_symm, singletIn_at_vacancy]; positivity
  have e1 : (⟨x, hx⟩ : {x // x ∈ S}) ≠ ⟨p, hp⟩ := fun e => hxp (congrArg Subtype.val e)
  have e2 : (⟨x, hx⟩ : {x // x ∈ S}) ≠ ⟨q, hq⟩ := fun e => hxq (congrArg Subtype.val e)
  have e3 : (⟨x, hx⟩ : {x // x ∈ S}) ≠ ⟨z, hz⟩ := fun e => hxz (congrArg Subtype.val e)
  rw [singletIn_eq_swapCost hw e1 e2, singletIn_eq_swapCost hw e1 e3, singletIn_eq_swapCost hw e2 e3]
  linarith [swapCost_triangle e1 e2 e3 w]

/-- From pairs with one central point to all pairs of a ball. -/
lemma sum_singAt_ball_le {X Z : Finset (Fin d → ℤ)} (hZS : Z ⊆ S) {w : TJConf {x // x ∈ S} → H}
    (hw : OneVac w) : ((Z.card : ℝ) - 1) * ∑ x ∈ X, ∑ p ∈ X, ∑ q ∈ X, singAt x p q w ≤
      9 * X.card * ∑ x ∈ X, ∑ p ∈ X, ∑ z ∈ Z, singAt x p z w := by
  classical
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hc : (Z.card : ℝ) - 1 ≤ ((Z.erase x).card : ℝ) := by
    have h1 := Finset.pred_card_le_card_erase (s := Z) (a := x)
    have h2 : Z.card ≤ (Z.erase x).card + 1 := by omega
    have h3 : (Z.card : ℝ) ≤ (Z.erase x).card + 1 := by exact_mod_cast h2
    linarith
  set B : (Fin d → ℤ) → ℝ := fun p => ∑ z ∈ Z, singAt x p z w with hB
  have hB0 : ∀ p, 0 ≤ B p := fun p => Finset.sum_nonneg fun z _ => singAt_nonneg x p z w
  have h1 : ∀ p q, ((Z.card : ℝ) - 1) * singAt x p q w ≤ 6 * B p + 3 * B q := by
    intro p q
    calc ((Z.card : ℝ) - 1) * singAt x p q w ≤ (Z.erase x).card * singAt x p q w :=
          mul_le_mul_of_nonneg_right hc (singAt_nonneg x p q w)
      _ = ∑ _z ∈ Z.erase x, singAt x p q w := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Z.erase x, (6 * singAt x p z w + 3 * singAt x q z w) :=
          Finset.sum_le_sum fun z hz => singAt_triangle hw (hZS (Finset.mem_of_mem_erase hz))
            (Finset.ne_of_mem_erase hz).symm
      _ ≤ ∑ z ∈ Z, (6 * singAt x p z w + 3 * singAt x q z w) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun z _ _ => ?_
          have := singAt_nonneg x p z w
          have := singAt_nonneg x q z w
          positivity
      _ = 6 * B p + 3 * B q := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc ((Z.card : ℝ) - 1) * ∑ p ∈ X, ∑ q ∈ X, singAt x p q w
      = ∑ p ∈ X, ∑ q ∈ X, ((Z.card : ℝ) - 1) * singAt x p q w := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ X, ∑ q ∈ X, (6 * B p + 3 * B q) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h1 p q
    _ = 9 * X.card * ∑ p ∈ X, B p := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring

omit [InnerProductSpace ℝ H] in
/-- Splitting of the singlet sum: vacancies outside `X`, pairs with a point outside `X`, and the rest. -/
lemma sum_singAt_split {X D : Finset (Fin d → ℤ)} (hXD : X ⊆ D) (hDS : D ⊆ S)
    {ψ : TJConf {x // x ∈ S} → H} (hψ : OneVac ψ) (h1 : nsq ψ = 1) :
    ∑ x ∈ S, ∑ p ∈ D, ∑ q ∈ D, singAt x p q ψ ≤
      (D.card : ℝ) ^ 2 * ∑ x ∈ S \ X, siteProb ψ x + 2 * ((D \ X).card : ℝ) * D.card +
        ∑ x ∈ X, ∑ p ∈ X, ∑ q ∈ X, singAt x p q ψ := by
  classical
  have hXS := hXD.trans hDS
  have hp0 := siteProb_nonneg ψ
  rw [← Finset.sum_sdiff hXS]
  have a1 : ∑ x ∈ S \ X, ∑ p ∈ D, ∑ q ∈ D, singAt x p q ψ ≤
      (D.card : ℝ) ^ 2 * ∑ x ∈ S \ X, siteProb ψ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
      singAt_le_siteProb x p q ψ).trans (le_of_eq ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have a2 : ∀ x ∈ X, ∑ p ∈ D, ∑ q ∈ D, singAt x p q ψ ≤
      siteProb ψ x * (2 * ((D \ X).card : ℝ) * D.card) + ∑ p ∈ X, ∑ q ∈ X, singAt x p q ψ := by
    intro x _
    rw [← Finset.sum_sdiff hXD]
    have b1 : ∑ p ∈ D \ X, ∑ q ∈ D, singAt x p q ψ ≤ siteProb ψ x * (((D \ X).card : ℝ) * D.card) := by
      refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
        singAt_le_siteProb x p q ψ).trans (le_of_eq ?_)
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    have b2 : ∑ p ∈ X, ∑ q ∈ D, singAt x p q ψ ≤
        siteProb ψ x * (((D \ X).card : ℝ) * D.card) + ∑ p ∈ X, ∑ q ∈ X, singAt x p q ψ := by
      have b3 : ∀ p ∈ X, ∑ q ∈ D, singAt x p q ψ ≤
          siteProb ψ x * ((D \ X).card : ℝ) + ∑ q ∈ X, singAt x p q ψ := by
        intro p _
        rw [← Finset.sum_sdiff hXD]
        refine add_le_add ?_ le_rfl
        refine (Finset.sum_le_sum fun q _ => singAt_le_siteProb x p q ψ).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine (Finset.sum_le_sum b3).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      refine add_le_add ?_ le_rfl
      have hXD' : (X.card : ℝ) ≤ D.card := by exact_mod_cast Finset.card_le_card hXD
      calc _ = siteProb ψ x * (((D \ X).card : ℝ) * X.card) := by ring
        _ ≤ _ := by have := hp0 x; gcongr
    linarith
  have a3 := Finset.sum_le_sum a2
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at a3
  have a4 : ∑ x ∈ X, siteProb ψ x ≤ 1 := by
    rw [← h1, ← sum_siteProb hψ]
    exact Finset.sum_le_sum_of_subset_of_nonneg hXS fun u _ _ => hp0 u
  have a5 : (∑ x ∈ X, siteProb ψ x) * (2 * ((D \ X).card : ℝ) * D.card) ≤
      1 * (2 * ((D \ X).card : ℝ) * D.card) := by gcongr
  linarith

end Region

/-- The pair sum of the statement. -/
lemma pairSinglets_le {k : ℕ} {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hD : latticeBall d ρ ⊆ ctrCube d k) {ψ : TJConf {x // x ∈ ctrCube d k} → H} (hψ : OneVac ψ) :
    pairSinglets ρ ψ ≤ ∑ x ∈ ctrCube d k, ∑ p ∈ latticeBall d ρ, ∑ q ∈ latticeBall d ρ,
      singAt x p q ψ := by
  classical
  have hsub : ∀ f : (Fin d → ℤ) → ℝ, ∑ y ∈ latticeBall d ρ, f y =
      ∑ x : {x // x ∈ ctrCube d k}, if x.1 ∈ latticeBall d ρ then f x.1 else 0 := by
    intro f
    rw [Finset.sum_coe_sort (ctrCube d k) fun x => if x ∈ latticeBall d ρ then f x else 0,
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hD]
  have h1 : ∀ p q : {x // x ∈ ctrCube d k}, singletIn p q (fun _ => True) ψ =
      ∑ x ∈ ctrCube d k, singAt x p.1 q.1 ψ := by
    intro p q
    rw [singletIn_true_eq hψ, ← Finset.sum_coe_sort (ctrCube d k)]
    exact Finset.sum_congr rfl fun x _ => by rw [singAt, dite_eq_left ⟨x.2, p.2, q.2⟩]
  have h2 : ∑ x ∈ ctrCube d k, ∑ p ∈ latticeBall d ρ, ∑ q ∈ latticeBall d ρ, singAt x p q ψ =
      ∑ p ∈ latticeBall d ρ, ∑ q ∈ latticeBall d ρ, ∑ x ∈ ctrCube d k, singAt x p q ψ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [h2, hsub]
  unfold pairSinglets
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : p.1 ∈ latticeBall d ρ
  · rw [ite_eq_left hp, hsub]
    refine Finset.sum_le_sum fun q _ => ?_
    have hnn : 0 ≤ ∑ x ∈ ctrCube d k, singAt x p.1 q.1 ψ :=
      Finset.sum_nonneg fun x _ => singAt_nonneg x _ _ ψ
    by_cases hq : q.1 ∈ latticeBall d ρ
    · rw [ite_eq_left hq, ← h1]
      rw [← h1] at hnn
      split_ifs
      · exact le_rfl
      · exact hnn
    · rw [ite_eq_right hq, ite_eq_right fun h => hq h.2.2]
  · rw [ite_eq_right hp, Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hp h.2.1]

/-- Shells of small relative volume. -/
lemma exists_thin_shell {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < r ∧
    ∀ r₁ : ℝ, r₀ ≤ r₁ → r₁ < r → ∀ᶠ R : ℝ in atTop,
      ((latticeBall d (R * r) \ latticeBall d (R * r₁)).card : ℝ) ≤
        κ * (latticeBall d (R * r)).card := by
  classical
  set V := volume.real (Metric.ball (0 : Space d) 1) with hV
  have hV0 : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hball : ∀ ρ : ℝ, 0 < ρ → volume.real (Metric.ball (0 : Space d) ρ) = ρ ^ d * V := by
    intro ρ hρ
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hρ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin]
    rfl
  have hcont : Tendsto (fun ρ : ℝ => ρ ^ d) (𝓝[<] r) (𝓝 (r ^ d)) :=
    ((continuous_pow d).tendsto r).mono_left nhdsWithin_le_nhds
  have hlt : (1 - κ) * r ^ d < r ^ d := by
    have : 0 < r ^ d := by positivity
    nlinarith
  obtain ⟨r₀, h1, h2, h3⟩ := ((hcont.eventually_const_lt hlt).and
    ((show ∀ᶠ ρ : ℝ in 𝓝[<] r, ρ < r from self_mem_nhdsWithin).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt hr))).exists
  refine ⟨r₀, h3, h2, fun r₁ h01 h1r => ?_⟩
  have h3' : 0 < r₀ := h3
  have hr1 : 0 < r₁ := h3'.trans_le h01
  have hlim := ((tendsto_card_latticeBall (d := d) hr1).sub
    ((tendsto_card_latticeBall (d := d) hr).const_mul (1 - κ)))
  have hpos : 0 < volume.real (Metric.ball (0 : Space d) r₁) -
      (1 - κ) * volume.real (Metric.ball (0 : Space d) r) := by
    rw [hball r₁ hr1, hball r hr]
    have h4 : r₀ ^ d ≤ r₁ ^ d := by gcongr
    have h5 : 0 < (r₁ ^ d - (1 - κ) * r ^ d) * V := mul_pos (by linarith) hV0
    linarith
  filter_upwards [hlim.eventually_const_lt hpos, eventually_gt_atTop 0] with R hR hR0
  have hRd : 0 < R ^ d := by positivity
  have h6 : 0 < ((latticeBall d (R * r₁)).card : ℝ) - (1 - κ) * (latticeBall d (R * r)).card := by
    have h7 : ((latticeBall d (R * r₁)).card : ℝ) / R ^ d - (1 - κ) *
        (((latticeBall d (R * r)).card : ℝ) / R ^ d) =
        (((latticeBall d (R * r₁)).card : ℝ) - (1 - κ) * (latticeBall d (R * r)).card) / R ^ d := by
      ring
    rw [h7] at hR
    exact (div_pos_iff_of_pos_right hRd).mp hR
  have hsub : latticeBall d (R * r₁) ⊆ latticeBall d (R * r) :=
    latticeBall_mono (by positivity) (by gcongr)
  rw [Finset.cast_card_sdiff hsub]
  linarith

lemma num_offsets_le (d : ℕ) {A R κ E η : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hκ0 : 0 ≤ κ)
    (hκ : 2 * κ + 1 ≤ A * R) (hE0 : 0 ≤ E) (hE : R ^ 2 * E ≤ η) :
    (2 * κ + 1) ^ d * ((2 * κ + 1) ^ d * (3 * (38 * d * (κ + 1)) ^ 2 * E)) ≤
      ((A * R) ^ d) ^ 2 * (3 * (38 * d * A) ^ 2 * η) := by
  have h1 : κ + 1 ≤ A * R := by linarith
  have h2 : (2 * κ + 1) ^ d ≤ (A * R) ^ d := pow_le_pow_left₀ (by linarith) hκ d
  have h3 : 3 * (38 * d * (κ + 1)) ^ 2 * E ≤ 3 * (38 * d * (A * R)) ^ 2 * E := by gcongr
  calc _ ≤ (A * R) ^ d * ((A * R) ^ d * (3 * (38 * d * (A * R)) ^ 2 * E)) := by gcongr
    _ = ((A * R) ^ d) ^ 2 * (3 * (38 * d * A) ^ 2 * (R ^ 2 * E)) := by ring
    _ ≤ _ := by gcongr

lemma num_slabs_le {d : ℕ} (hd : 1 ≤ d) {κ N M B η : ℝ} (hκ0 : 0 ≤ κ) (hN : 0 < N)
    (hκ : 2 * κ + 1 ≤ N) (hM0 : 0 ≤ M) (hM : M ≤ B) (hη : 1 / N ≤ η) :
    16 * (2 * κ + 1) ^ (d - 1) * (2 * κ + 1) ^ d * M ≤ (N ^ d) ^ 2 * (16 * B * η) := by
  have h1 : N ^ (d - 1) = N ^ d * (1 / N) := by
    rw [mul_one_div, eq_div_iff hN.ne', ← pow_succ]
    congr 1; omega
  have hB : 0 ≤ B := hM0.trans hM
  calc _ ≤ 16 * N ^ (d - 1) * N ^ d * B := by gcongr
    _ = (N ^ d) ^ 2 * (16 * B * (1 / N)) := by rw [h1]; ring
    _ ≤ _ := by gcongr

/-- Singlets inside a ball strictly inside the droplet. -/
theorem inner_singlets (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {φ : Space d → ℝ} (hφ : IsGroundMode r φ)
    {r₁ : ℝ} (h0 : 0 < r₁) (h1 : r₁ < r) {ε : ℝ} (hε : 0 < ε) :
    EvD d r fun _ _ R _ ψ => ∑ x ∈ latticeBall d (R * r₁), ∑ p ∈ latticeBall d (R * r₁),
      ∑ q ∈ latticeBall d (R * r₁), singAt x p q ψ ≤ ε * ((latticeBall d (R * r)).card : ℝ) ^ 2 := by
  obtain ⟨r₂, h12, h2r⟩ := exists_between h1
  have h20 : 0 < r₂ := h0.trans h12
  obtain ⟨β, hβ0, hβ1, hβ2, hβ3⟩ := exists_beta h0 h12 d
  obtain ⟨m, hm, hmφ⟩ := mode_lower hφ h0.le h1
  obtain ⟨Φ, hΦ, hΦφ⟩ := mode_bounded hφ
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * r + 9 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hA0 : 0 < A := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = 3 * (38 * d * A) ^ 2 + 16 * (4 / m ^ 2) := ⟨_, rfl⟩
  have hC30 : 0 < C₃ := by rw [hC₃]; positivity
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = (Φ + 1) ^ 2 * (18 * (A ^ d) ^ 3 * C₃ / (β ^ d) ^ 3) := ⟨_, rfl⟩
  have hC40 : 0 < C₄ := by rw [hC₄]; positivity
  obtain ⟨η, hη0, hη1, hηm, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ m / 2 ∧ C₄ * η ≤ ε := by
    refine ⟨min 1 (min (m / 2) (ε / C₄)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have := (min_le_right 1 (min (m / 2) (ε / C₄))).trans (min_le_right _ _)
    calc _ ≤ C₄ * (ε / C₄) := by gcongr
      _ = ε := by field_simp
  refine (((EvD.basic (d := d) r one_pos).and (small_transport hr hφ h20 h2r hη0)).and
    (EvD.of_eventually ((exists_sizes hr hβ0).and (eventually_ge_atTop (1 / η))))).mono ?_
  rintro n k R s ψ ⟨⟨⟨hk, ⟨hψ, hn1, -⟩, -⟩, w, a, hw, ha0, haφ, hψw, hE⟩, ⟨hR1, b, K, hs⟩, hRη⟩
  have hR : 0 < R := by linarith
  have hXS : latticeBall d (R * r₁) ⊆ ctrCube d k :=
    latticeBall_subset_ctrCube (by positivity) (by nlinarith)
  have hTS : latticeBall d (R * r₂) ⊆ ctrCube d k :=
    latticeBall_subset_ctrCube (by positivity) (by nlinarith)
  have hXD : latticeBall d (R * r₁) ⊆ latticeBall d (R * r) :=
    latticeBall_mono (by positivity) (by gcongr)
  have hZX := hs.cube_sub_ball (d := d) hR h0 hβ3
  have hXK := hs.ball_sub (d := d) hR h0.le h1.le
  have hZK := cube_mono (d := d) (hs.b_le_K hr hR hβ1)
  have hE0 := regE_nonneg (latticeBall d (R * r₂)) s w
  have hKA : (2 * ((2 * K : ℕ) : ℝ) + 1) ≤ A * R := by rw [hA]; exact hs.K_le
  have hKA' : ((2 * K : ℕ) : ℝ) + 1 ≤ A * R := by
    have : (0 : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by positivity
    linarith
  have hAR : 0 < A * R := by positivity
  -- lower and upper bounds of the multiplier
  have ha1 : ∀ x ∈ latticeBall d (R * r₁), m / 2 ≤ a x := by
    intro x hx
    have h3 := abs_le.mp (haφ x (hXD hx))
    have h4 := hmφ (latPt R x) (by
      rw [mem_closedBall_zero_iff]; exact ((mem_latticeBall_iff hR h0.le).mp hx).le)
    linarith
  have ha2 : ∀ x ∈ latticeBall d (R * r₁), a x ≤ Φ + 1 := by
    intro x hx
    have h3 := abs_le.mp (haφ x (hXD hx))
    have h4 := hΦφ (latPt R x)
    linarith
  -- mass of the quotient
  have hmass : ∑ x ∈ latticeBall d (R * r₁), siteProb w x ≤ 4 / m ^ 2 := by
    have h3 : ∑ x ∈ latticeBall d (R * r₁), siteProb ψ x ≤ 1 := by
      rw [← hn1, ← sum_siteProb hψ]
      exact Finset.sum_le_sum_of_subset_of_nonneg hXS fun u _ _ => siteProb_nonneg ψ u
    have h4 : (m / 2) ^ 2 * ∑ x ∈ latticeBall d (R * r₁), siteProb w x ≤ 1 := by
      refine le_trans ?_ h3
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [siteProb_scale hψw]
      have h5 := siteProb_nonneg w x
      have h6 := ha1 x hx
      gcongr
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmass0 : 0 ≤ ∑ x ∈ latticeBall d (R * r₁), siteProb w x :=
    Finset.sum_nonneg fun x _ => siteProb_nonneg w x
  -- triples with a central point
  have htri := sum_singAt_triples_le (X := latticeBall d (R * r₁)) (Z := ctrCube d b)
    (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp) hTS s w (K := 2 * K) (k := 2 * K)
    (fun x hx p hp => sub_mem_cube (hXK hx) (hXK hp)) (fun x hx z hz => sub_mem_cube (hXK hx) (hZK hz))
    (hXK.trans (cube_mono (by omega))) (hZK.trans (cube_mono (by omega)))
    fun x hx z hz y hy => near_box_mem hR h0.le h20.le hβ0.le hβ2 hs.b_le hx hz hy
  have hη1R : 1 / R ≤ η := by
    rw [div_le_iff₀ hη0] at hRη
    rw [div_le_iff₀ hR]; linarith
  have hbound : ∑ x ∈ latticeBall d (R * r₁), ∑ p ∈ latticeBall d (R * r₁), ∑ z ∈ ctrCube d b,
      singAt x p z w ≤ ((A * R) ^ d) ^ 2 * (C₃ * η) := by
    refine htri.trans ?_
    have e4 : 1 / (A * R) ≤ η := by
      refine le_trans ?_ hη1R
      apply one_div_le_one_div_of_le hR
      exact le_mul_of_one_le_left hR.le hA1
    have e1 := num_offsets_le d hA0.le hR.le (Nat.cast_nonneg (2 * K)) hKA hE0 hE
    have e2 := num_slabs_le (d := d) (by omega) (Nat.cast_nonneg (2 * K)) hAR hKA hmass0 hmass e4
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    rw [hC₃]; ring
  -- all pairs
  have hball := sum_singAt_ball_le (X := latticeBall d (R * r₁)) (hZX.trans hXS) hw
  have hZ := hs.card_cube (d := d) hR hβ0
  have hZ2 : (β * R) ^ d / 2 ≤ ((ctrCube d b).card : ℝ) - 1 := by
    have h3 : 2 ≤ (ctrCube d b).card := by
      rw [card_ctrCube]
      calc 2 ≤ 2 * b + 1 := by have := hs.one_b; omega
        _ = (2 * b + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (2 : ℝ) ≤ (ctrCube d b).card := by exact_mod_cast h3
    linarith
  have hX := hs.card_le hXK
  rw [← hA] at hX
  obtain ⟨Tw, hTw⟩ : ∃ y, y = ∑ x ∈ latticeBall d (R * r₁), ∑ p ∈ latticeBall d (R * r₁),
      ∑ q ∈ latticeBall d (R * r₁), singAt x p q w := ⟨_, rfl⟩
  have hT0 : 0 ≤ Tw := by
    rw [hTw]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      singAt_nonneg x p q w
  rw [← hTw] at hball
  have hB0 : 0 ≤ ∑ x ∈ latticeBall d (R * r₁), ∑ p ∈ latticeBall d (R * r₁), ∑ z ∈ ctrCube d b,
      singAt x p z w :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun z _ =>
      singAt_nonneg x p z w
  have hT1 : (β * R) ^ d / 2 * Tw ≤ 9 * (A * R) ^ d * (((A * R) ^ d) ^ 2 * (C₃ * η)) := by
    calc (β * R) ^ d / 2 * Tw ≤ (((ctrCube d b).card : ℝ) - 1) * Tw := by gcongr
      _ ≤ _ := hball
      _ ≤ 9 * (A * R) ^ d * _ := by gcongr
      _ ≤ _ := by gcongr
  have hscale : ∑ x ∈ latticeBall d (R * r₁), ∑ p ∈ latticeBall d (R * r₁),
      ∑ q ∈ latticeBall d (R * r₁), singAt x p q ψ ≤ (Φ + 1) ^ 2 * Tw := by
    rw [hTw, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    simp only [singAt_scale hψw, ← Finset.mul_sum]
    have h3 := ha2 x hx
    have h4 := (ha0 x).le
    have h5 : 0 ≤ ∑ p ∈ latticeBall d (R * r₁), ∑ q ∈ latticeBall d (R * r₁), singAt x p q w :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => singAt_nonneg x p q w
    gcongr
  have hD : (β * R) ^ d ≤ ((latticeBall d (R * r)).card : ℝ) :=
    hZ.trans (by exact_mod_cast Finset.card_le_card (hZX.trans hXD))
  have hRd : 0 < R ^ d := by positivity
  have hβd : 0 < β ^ d := by positivity
  have hT2 : Tw ≤ 18 * (A ^ d) ^ 3 * C₃ / (β ^ d) ^ 3 * η * ((β * R) ^ d) ^ 2 := by
    refine le_of_mul_le_mul_left (hT1.trans (le_of_eq ?_))
      (show 0 < (β * R) ^ d / 2 by positivity)
    rw [mul_pow, mul_pow]
    field_simp
    ring
  calc _ ≤ (Φ + 1) ^ 2 * Tw := hscale
    _ ≤ (Φ + 1) ^ 2 * (18 * (A ^ d) ^ 3 * C₃ / (β ^ d) ^ 3 * η * ((β * R) ^ d) ^ 2) := by gcongr
    _ = C₄ * η * ((β * R) ^ d) ^ 2 := by rw [hC₄]; ring
    _ ≤ ε * ((latticeBall d (R * r)).card : ℝ) ^ 2 := by gcongr

/-- Almost no singlets between sites of the droplet. -/
theorem align_small (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {φ : Space d → ℝ} (hφ : IsGroundMode r φ)
    {η : ℝ} (hη : 0 < η) :
    EvD d r fun _ _ R _ ψ =>
      pairSinglets (R * r) ψ ≤ η * ((latticeBall d (R * r)).card : ℝ) ^ 2 := by
  have hκ : 0 < η / 4 := by positivity
  obtain ⟨r₀, hr0, hr0r, hshell⟩ := shell_small (by omega : 1 ≤ d) hr hκ
  obtain ⟨r₀', hr0', hr0r', hthin⟩ := exists_thin_shell (d := d) hr hκ
  obtain ⟨r₁, hr1, hr1r⟩ := exists_between (max_lt hr0r hr0r')
  have h01 : r₀ < r₁ := (le_max_left _ _).trans_lt hr1
  have h01' : r₀' < r₁ := (le_max_right _ _).trans_lt hr1
  have h1 : 0 < r₁ := hr0.trans h01
  refine ((((EvD.basic (d := d) r one_pos).and hshell).and
    (inner_singlets hd hr hφ h1 hr1r hκ)).and (EvD.of_eventually
      ((hthin r₁ h01'.le hr1r).and (eventually_gt_atTop 0)))).mono ?_
  rintro n k R s ψ ⟨⟨⟨⟨hk, ⟨hψ, hn1, -⟩, -⟩, hsh⟩, hin⟩, hth, hR⟩
  have hDS : latticeBall d (R * r) ⊆ ctrCube d k :=
    latticeBall_subset_ctrCube (by positivity) (by nlinarith)
  have hXD : latticeBall d (R * r₁) ⊆ latticeBall d (R * r) :=
    latticeBall_mono (by positivity) (by gcongr)
  have hout : ∑ x ∈ ctrCube d k \ latticeBall d (R * r₁), siteProb ψ x ≤ η / 4 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => siteProb_nonneg ψ u).trans hsh
    exact Finset.sdiff_subset_sdiff subset_rfl (latticeBall_mono (by positivity) (by gcongr))
  have hsplit := (pairSinglets_le hDS hψ).trans (sum_singAt_split hXD hDS hψ hn1)
  have hc : (0 : ℝ) ≤ (latticeBall d (R * r)).card := by positivity
  have a1 := mul_le_mul_of_nonneg_left hout (sq_nonneg ((latticeBall d (R * r)).card : ℝ))
  have a2 := mul_le_mul_of_nonneg_right hth hc
  linarith

end HubbardCoexistence.Phys.Droplet
