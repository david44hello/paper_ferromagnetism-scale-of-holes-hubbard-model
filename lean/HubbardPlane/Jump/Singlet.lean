-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.TwoCells
public import HubbardPlane.Jump.LabelHop
import all HubbardDoping.Body.Labels
import all HubbardDoping.Body.Bonds

/-! # The singlet of two spins in neighbouring cells (Lemma D.2) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

variable {L : ℕ} [NeZero L]

/-- The left side of Lemma D.2 is the component on `singVec`. -/
theorem singR_eq (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L))
    (s s' z : T2 L) (A A' : Finset (T2 L)) (hc : cellIdx l v s ≠ cellIdx l v s')
    (hA : insert s A = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s))
    (hA' : insert s' A' = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s')) :
    singR l v Y g ω s s' z = ∑ σ : Cfg (T2 L),
      (starRingEnd ℂ) (singVec A A' s s' (ω (cellIdx l v s)) (ω (cellIdx l v s')) σ *
        ∏ k ∈ (Finset.univ.erase (cellIdx l v s)).erase (cellIdx l v s'),
          cellVec (cellSites (cellIdx l v) (insert z Y) k) (ω k) σ) * g z σ := by
  have e1 : addFlip l v ω s (cellIdx l v s) = ((ω (cellIdx l v s)).1, insert s (ω (cellIdx l v s)).2) :=
    Function.update_self _ _ _
  have e2 : addFlip l v ω s (cellIdx l v s') = ω (cellIdx l v s') := Function.update_of_ne hc.symm _ _
  have e3 : addFlip l v ω s' (cellIdx l v s') = ((ω (cellIdx l v s')).1, insert s' (ω (cellIdx l v s')).2) :=
    Function.update_self _ _ _
  have e4 : addFlip l v ω s' (cellIdx l v s) = ω (cellIdx l v s) := Function.update_of_ne hc _ _
  have p1 (σ : Cfg (T2 L)) : ∏ k ∈ (Finset.univ.erase (cellIdx l v s)).erase (cellIdx l v s'),
        cellVec (cellSites (cellIdx l v) (insert z Y) k) (addFlip l v ω s k) σ =
      ∏ k ∈ (Finset.univ.erase (cellIdx l v s)).erase (cellIdx l v s'),
        cellVec (cellSites (cellIdx l v) (insert z Y) k) (ω k) σ := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [show addFlip l v ω s k = ω k from
      Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 _ _]
  have p2 (σ : Cfg (T2 L)) : ∏ k ∈ (Finset.univ.erase (cellIdx l v s)).erase (cellIdx l v s'),
        cellVec (cellSites (cellIdx l v) (insert z Y) k) (addFlip l v ω s' k) σ =
      ∏ k ∈ (Finset.univ.erase (cellIdx l v s)).erase (cellIdx l v s'),
        cellVec (cellSites (cellIdx l v) (insert z Y) k) (ω k) σ := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [show addFlip l v ω s' k = ω k from Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _]
  have n1 : nAmp l v Y g ω (cellIdx l v s) z = ∑ σ : Cfg (T2 L), (starRingEnd ℂ) (lowVec (insert s A) (ω (cellIdx l v s)) σ *
      cellVec (insert s' A') (ω (cellIdx l v s')) σ * ∏ k ∈ (Finset.univ.erase (cellIdx l v s)).erase (cellIdx l v s'),
          cellVec (cellSites (cellIdx l v) (insert z Y) k) (ω k) σ) * g z σ := by
    rw [hA, hA']
    exact ampF_split (cellIdx l v) (insert z Y) _ _ _ hc ω (g z)
  have n2 : nAmp l v Y g ω (cellIdx l v s') z = ∑ σ : Cfg (T2 L), (starRingEnd ℂ) (lowVec (insert s' A') (ω (cellIdx l v s')) σ *
      cellVec (insert s A) (ω (cellIdx l v s)) σ * ∏ k ∈ (Finset.univ.erase (cellIdx l v s)).erase (cellIdx l v s'),
          cellVec (cellSites (cellIdx l v) (insert z Y) k) (ω k) σ) * g z σ := by
    rw [hA, hA', Finset.erase_right_comm]
    exact ampF_split (cellIdx l v) (insert z Y) _ _ _ hc.symm ω (g z)
  unfold singR jumpAmp amplAt
  rw [n1, n2, ampl_split_two (cellIdx l v) (insert z Y) ω (g z) _ _ hc,
    ampl_split_two (cellIdx l v) (insert z Y) (addFlip l v ω s) (g z) _ _ hc,
    ampl_split_two (cellIdx l v) (insert z Y) (addFlip l v ω s') (g z) _ _ hc,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [p1 σ, p2 σ, e1, e2, e3, e4]
  unfold singVec flipLow
  rw [hA, hA']
  simp only [map_add, map_mul, Complex.star_def, Complex.conj_conj]
  ring

/-- The condition on the labels of the two cells in the estimate for two cells. -/
def SmallPair (A A' : Finset (T2 L)) (κ : ℝ) (p p' : Label (T2 L)) : Prop := p.2 ⊆ A ∧ p'.2 ⊆ A' ∧
  8 * p.2.card ≤ A.card ∧ 8 * p'.2.card ≤ A'.card ∧ angle (dirVec p.1) (dirVec p'.1) ≤ κ ^ 2

/-- The event of a wall of weak type with two sites that are not flipped. -/
theorem measurable_weakPair (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (s s' : T2 L) :
    MeasurableSet {ω : T2 L → Label (T2 L) | WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧
      ¬Flipped l v ω s ∧ ¬Flipped l v ω s'} := by
  unfold WeakWall Flipped cellAngle
  exact ((measurable_const_condition _).inter
    ((measurable_label_set (cellIdx l v s) fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ)).inter
      ((measurable_label_set (cellIdx l v s') fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ)).inter
        (measurableSet_le (measurable_angle_labels (cellIdx l v s) (cellIdx l v s')) measurable_const)))).inter
    ((measurable_label_set (cellIdx l v s) fun B => ¬s ∈ B).inter
      (measurable_label_set (cellIdx l v s') fun B => ¬s' ∈ B))

theorem measurable_weakWall (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (I I' : T2 L) :
    MeasurableSet {ω : T2 L → Label (T2 L) | WeakWall κ l v Y ω I I'} := by
  unfold WeakWall cellAngle
  exact (measurable_const_condition _).inter
    ((measurable_label_set I fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ)).inter
      ((measurable_label_set I' fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ)).inter
        (measurableSet_le (measurable_angle_labels I I') measurable_const)))

theorem measurable_flipped (l : ℕ) (v : T2 L) (y : T2 L) :
    MeasurableSet {ω : T2 L → Label (T2 L) | ¬Flipped l v ω y} :=
  measurable_label_set (cellIdx l v y) fun B => ¬y ∈ B

theorem measurable_const_event (P : Prop) : MeasurableSet {_ω : T2 L → Label (T2 L) | P} :=
  measurable_const_condition P

/-- The left side of Lemma D.2 is a measurable function of the labels. -/
theorem measurable_singR (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (s s' z : T2 L) :
    Measurable fun ω => singR l v Y g ω s s' z := by
  have hd (I : T2 L) (j : Fin 2) : Measurable fun ω : T2 L → Label (T2 L) => dirVec (ω I).1 j :=
    (measurable_dirVec_label j).comp (measurable_pi_apply I)
  have hp (I : T2 L) (j : Fin 2) : Measurable fun ω : T2 L → Label (T2 L) => perp (dirVec (ω I).1) j :=
    (measurable_perp_label j).comp (measurable_pi_apply I)
  have ha := measurable_amplAt l v Y g z
  have hn := fun I => measurable_nAmp l v Y g I z
  have hj : Measurable fun ω => jumpAmp l v Y g ω (cellIdx l v s) (cellIdx l v s') z := by
    unfold jumpAmp det2
    exact (((((hd _ 0).mul (hd _ 1)).sub ((hd _ 1).mul (hd _ 0))).mul ha).add
      ((((hp _ 0).mul (hd _ 1)).sub ((hp _ 1).mul (hd _ 0))).mul (hn _))).add
      ((((hd _ 0).mul (hp _ 1)).sub ((hd _ 1).mul (hp _ 0))).mul (hn _))
  unfold singR det2
  exact (hj.add
    ((((hp _ 0).mul (hd _ 1)).sub ((hp _ 1).mul (hd _ 0))).mul (ha.comp (measurable_addFlip l v s)))).add
    ((((hd _ 0).mul (hp _ 1)).sub ((hd _ 1).mul (hp _ 0))).mul (ha.comp (measurable_addFlip l v s')))

/-- The change from the scale `m ≥ l² / 2` to `l²`. -/
theorem singlet_scale (C pE k m lam S S' N : ℝ) (hC : 0 ≤ C) (hpE : 0 ≤ pE) (hk : 0 ≤ k) (hm : 0 < m) (hlam : 0 < lam)
    (h : lam ≤ 2 * m) (S₀ : ℝ) (hS : S₀ ≤ S + S') (hS0 : 0 ≤ S₀) (hN : 0 ≤ N) :
    C * (pE + (k + 1 / m) * (S₀ / m) + N / m ^ 2) ≤ 4 * C * (pE + (k + 1 / lam) * ((S + S') / lam) + N / lam ^ 2) := by
  have h1 : 1 / m ≤ 2 * (1 / lam) := by
    rw [mul_one_div, div_le_div_iff₀ hm hlam]
    linarith
  have h2 : S₀ / m ≤ 2 * ((S + S') / lam) := by
    calc
      S₀ / m = S₀ * (1 / m) := by ring
      _ ≤ (S + S') * (2 * (1 / lam)) := mul_le_mul hS h1 (by positivity) (hS0.trans hS)
      _ = _ := by ring
  have h3 : N / m ^ 2 ≤ 4 * (N / lam ^ 2) := by
    calc
      N / m ^ 2 = N * (1 / m) ^ 2 := by ring
      _ ≤ N * (2 * (1 / lam)) ^ 2 := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ (S + S') / lam := div_nonneg (hS0.trans hS) hlam.le
  have h5 : 0 ≤ 1 / lam := by positivity
  have h6 : (k + 1 / m) * (S₀ / m) ≤ (2 * (k + 1 / lam)) * (2 * ((S + S') / lam)) :=
    mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  have h7 : 0 ≤ N / lam ^ 2 := by positivity
  calc
    _ ≤ C * (4 * (pE + (k + 1 / lam) * ((S + S') / lam) + N / lam ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      linarith
    _ = _ := by ring

open Classical in
/-- For every label the amplitude at a wall of weak type is counted in the estimate for two cells. -/
theorem singlet_pointwise (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (s s' z : T2 L)
    (A A' : Finset (T2 L)) (hl : 5 ≤ l) (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hc : cellIdx l v s ≠ cellIdx l v s')
    (hA : insert s A = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s))
    (hA' : insert s' A' = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s')) (hmA : l ^ 2 - 2 ≤ A.card)
    (hmA' : l ^ 2 - 2 ≤ A'.card) (ω : T2 L → Label (T2 L)) :
    (if WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧ ¬Flipped l v ω s ∧ ¬Flipped l v ω s' then
      ‖singR l v Y g ω s s' z‖ ^ 2 else 0) ≤
    if SmallPair A A' κ (ω (cellIdx l v s)) (ω (cellIdx l v s')) then ‖singR l v Y g ω s s' z‖ ^ 2 else 0 := by
  have hl3 : l ^ 2 = l * l := pow_two l
  have hl2 : 25 ≤ l * l := Nat.mul_le_mul hl hl
  have hR0 (h : ∀ σ, singVec A A' s s' (ω (cellIdx l v s)) (ω (cellIdx l v s')) σ = 0) :
      ‖singR l v Y g ω s s' z‖ ^ 2 = 0 := by
    have h1 : singR l v Y g ω s s' z = 0 := by
      rw [singR_eq l v Y g ω s s' z A A' hc hA hA']
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [h σ, zero_mul, map_zero, zero_mul]
    rw [h1, norm_zero, zero_pow two_ne_zero]
  generalize hr : ‖singR l v Y g ω s s' z‖ ^ 2 = r at hR0 ⊢
  have hr0 : 0 ≤ r := hr ▸ sq_nonneg _
  by_cases hω : WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧ ¬Flipped l v ω s ∧ ¬Flipped l v ω s'
  swap
  · rw [ite_eq_right hω]
    split_ifs
    · exact hr0
    · exact le_rfl
  rw [ite_eq_left hω]
  obtain ⟨⟨-, hB, hB', hang⟩, hf, hf'⟩ := hω
  have hfew (B : Finset (T2 L)) (hb : (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ)) : 8 * B.card ≤ l ^ 2 - 2 := by
    have h1 : κ ^ 2 ≤ 1 / 16 := by nlinarith
    have h2 : (16 : ℝ) * B.card ≤ (l : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) l]
    have h3 : 16 * B.card ≤ l := by exact_mod_cast h2
    have h4 : 5 * l ≤ l * l := Nat.mul_le_mul_right l hl
    omega
  by_cases h1 : (ω (cellIdx l v s)).2 ⊆ A
  · by_cases h2 : (ω (cellIdx l v s')).2 ⊆ A'
    · rw [ite_eq_left (show SmallPair A A' κ _ _ from ⟨h1, h2, (hfew _ hB).trans hmA, (hfew _ hB').trans hmA', hang⟩)]
    · have h3 : ¬(ω (cellIdx l v s')).2 ⊆ insert s' A' := fun h => h2 fun w hw =>
        (Finset.mem_insert.mp (h hw)).resolve_left fun e => hf' (by rw [e] at hw; exact hw)
      rw [hR0 fun σ => by
        unfold singVec flipLow
        rw [lowVec_zero h3, cellVec_zero_of_not_subset _ (ω (cellIdx l v s')) h3,
          cellVec_zero_of_not_subset _ ((ω (cellIdx l v s')).1, insert s' (ω (cellIdx l v s')).2)
            fun h => h3 ((Finset.subset_insert _ _).trans h)]
        ring]
      rw [ite_self]
  · have h3 : ¬(ω (cellIdx l v s)).2 ⊆ insert s A := fun h => h1 fun w hw =>
      (Finset.mem_insert.mp (h hw)).resolve_left fun e => hf (by rw [e] at hw; exact hw)
    rw [hR0 fun σ => by
      unfold singVec flipLow
      rw [lowVec_zero h3, cellVec_zero_of_not_subset _ (ω (cellIdx l v s)) h3,
        cellVec_zero_of_not_subset _ ((ω (cellIdx l v s)).1, insert s (ω (cellIdx l v s)).2)
          fun h => h3 ((Finset.subset_insert _ _).trans h)]
      ring]
    rw [ite_self]

theorem measurable_smallPair (A A' : Finset (T2 L)) (κ : ℝ) :
    MeasurableSet {p : Label (T2 L) × Label (T2 L) | SmallPair A A' κ p.1 p.2} :=
  ((measurable_flips_label fun B => B ⊆ A).preimage measurable_fst).inter
    (((measurable_flips_label fun B => B ⊆ A').preimage measurable_snd).inter
      (((measurable_flips_label fun B => 8 * B.card ≤ A.card).preimage measurable_fst).inter
        (((measurable_flips_label fun B => 8 * B.card ≤ A'.card).preimage measurable_snd).inter
          (measurableSet_le measurable_angle_two measurable_const))))

open Classical in
/-- The labels of all cells but two are integrated out. -/
theorem singR_integral (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (s s' z : T2 L)
    (A A' : Finset (T2 L)) (hg : IsHoleFamily Y g) (hc : cellIdx l v s ≠ cellIdx l v s')
    (hA : insert s A = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s))
    (hA' : insert s' A' = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s')) :
    Integrable (fun ω => if SmallPair A A' κ (ω (cellIdx l v s)) (ω (cellIdx l v s')) then
      ‖singR l v Y g ω s s' z‖ ^ 2 else 0) (allMeasure (T2 L) (T2 L)) ∧
    ∫ ω, (if SmallPair A A' κ (ω (cellIdx l v s)) (ω (cellIdx l v s')) then
      ‖singR l v Y g ω s s' z‖ ^ 2 else 0) ∂allMeasure (T2 L) (T2 L) =
      ∫ p : Label (T2 L) × Label (T2 L), (if SmallPair A A' κ p.1 p.2 then
        partNorm (insert s A ∪ insert s' A') (singVec A A' s s' p.1 p.2) (g z) else 0)
          ∂(labelMeasure (T2 L)).prod (labelMeasure (T2 L)) := by
  have h := integral_two_cells (cellIdx l v) (insert z Y) (insert s A ∪ insert s' A') (g z) (hg.2 z)
    (cellIdx l v s) (cellIdx l v s') hc (by rw [hA, hA']) (singVec A A' s s') (measurable_singVec A A' s s')
    (singVec_bounded A A' s s') (singVec_congr A A' s s') (SmallPair A A' κ) (measurable_smallPair A A' κ)
  simp only [← singR_eq l v Y g _ s s' z A A' hc hA hA'] at h
  exact h

open Classical in
/-- The bound for two cells is a bound for the amplitudes at a wall of weak type. -/
theorem singlet_reduce (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (s s' z : T2 L)
    (A A' : Finset (T2 L)) (hl : 5 ≤ l) (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hg : IsHoleFamily Y g)
    (hc : cellIdx l v s ≠ cellIdx l v s')
    (hA : insert s A = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s))
    (hA' : insert s' A' = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s')) (hmA : l ^ 2 - 2 ≤ A.card)
    (hmA' : l ^ 2 - 2 ≤ A'.card) (E : ℝ)
    (hE : ∫ p : Label (T2 L) × Label (T2 L), (if SmallPair A A' κ p.1 p.2 then
      partNorm (insert s A ∪ insert s' A') (singVec A A' s s' p.1 p.2) (g z) else 0)
        ∂(labelMeasure (T2 L)).prod (labelMeasure (T2 L)) ≤ E) :
    Integrable (fun ω => if WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧ ¬Flipped l v ω s ∧ ¬Flipped l v ω s' then
      ‖singR l v Y g ω s s' z‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧ ¬Flipped l v ω s ∧ ¬Flipped l v ω s' then
      ‖singR l v Y g ω s s' z‖ ^ 2 else 0) ∂allMeasure _ _ ≤ E := by
  obtain ⟨hR1, hR2⟩ := singR_integral κ l v Y g s s' z A A' hg hc hA hA'
  have hle := singlet_pointwise κ l v Y g s s' z A A' hl hκ hκ4 hc hA hA' hmA hmA'
  have hmeas : Measurable fun ω => if WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧ ¬Flipped l v ω s ∧
      ¬Flipped l v ω s' then ‖singR l v Y g ω s s' z‖ ^ 2 else 0 :=
    Measurable.ite (measurable_weakPair κ l v Y s s') ((measurable_singR l v Y g s s' z).norm.pow_const 2)
      measurable_const
  have hint : Integrable (fun ω => if WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧ ¬Flipped l v ω s ∧
      ¬Flipped l v ω s' then ‖singR l v Y g ω s s' z‖ ^ 2 else 0) (allMeasure (T2 L) (T2 L)) := by
    refine hR1.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    refine (Real.norm_of_nonneg ?_).trans_le (hle ω)
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  exact ⟨hint, (integral_mono hint hR1 hle).trans (hR2.le.trans hE)⟩

open Classical in
/-- **Lemma D.2** for the amplitudes. -/
theorem singlet_identity : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (κ : ℝ) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (s s' z : T2 L), 5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 / 4 → IsHoleFamily Y g →
    s ≠ z → s' ≠ z → cellIdx l v s ≠ cellIdx l v s' → (cellIdx l v z = cellIdx l v s ∨ cellIdx l v z = cellIdx l v s') →
    (∀ r, cellIdx l v r = cellIdx l v s ∨ cellIdx l v r = cellIdx l v s' → Near (4 * l) z r) →
    Integrable (fun ω => if WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧ ¬Flipped l v ω s ∧ ¬Flipped l v ω s' then
      ‖singR l v Y g ω s s' z‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧ ¬Flipped l v ω s ∧ ¬Flipped l v ω s' then
      ‖singR l v Y g ω s s' z‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      C * ((if s ∉ insert z Y ∧ s' ∉ insert z Y then HubbardDoping.Spin.pairE s s' (g z) else 0) +
        (κ ^ 2 + 1 / (l : ℝ) ^ 2) * ((sitePairs l Y z s (g z) + sitePairs l Y z s' (g z)) / (l : ℝ) ^ 2) +
        sqn (g z) / (l : ℝ) ^ 4) := by
  obtain ⟨C0, hC0, htwo⟩ := singlet_two_cells
  refine ⟨4 * C0, by positivity, ?_⟩
  intro L _ l v κ Y g s s' z hl hL hκ hκ4 hg hsz hsz' hc hz hnear
  have hrhs0 : 0 ≤ (if s ∉ insert z Y ∧ s' ∉ insert z Y then HubbardDoping.Spin.pairE s s' (g z) else 0) := by
    split_ifs
    · exact spinPairE_nn _ _ _
    · exact le_rfl
  have hsp := sitePairs_nonneg_aux l Y z s (g z)
  have hsp' := sitePairs_nonneg_aux l Y z s' (g z)
  have hN := sqn_nn (g z)
  by_cases hY : ∀ w ∈ Y, cellIdx l v w ≠ cellIdx l v s ∧ cellIdx l v w ≠ cellIdx l v s'
  swap
  · have hnot (ω : T2 L → Label (T2 L)) : ¬(WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧
        ¬Flipped l v ω s ∧ ¬Flipped l v ω s') := fun hw => hY hw.1.1
    simp only [hnot, ite_false, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  have hsY : s ∉ Y := fun h => (hY s h).1 rfl
  have hsY' : s' ∉ Y := fun h => (hY s' h).2 rfl
  have hsX : s ∉ insert z Y := by simp [hsz, hsY]
  have hsX' : s' ∉ insert z Y := by simp [hsz', hsY']
  have hsD : s ∈ cellSites (cellIdx l v) (insert z Y) (cellIdx l v s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hsX⟩
  have hsD' : s' ∈ cellSites (cellIdx l v) (insert z Y) (cellIdx l v s') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hsX'⟩
  have hcard := cell_card_bounds l (by omega) (by omega) v s z (insert z Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hY w h).1)
  have hcard' := cell_card_bounds l (by omega) (by omega) v s' z (insert z Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hY w h).2)
  obtain ⟨A, hAdef⟩ : ∃ A, A = (cellSites (cellIdx l v) (insert z Y) (cellIdx l v s)).erase s := ⟨_, rfl⟩
  obtain ⟨A', hAdef'⟩ : ∃ A', A' = (cellSites (cellIdx l v) (insert z Y) (cellIdx l v s')).erase s' := ⟨_, rfl⟩
  have hA : insert s A = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s) := by
    rw [hAdef, Finset.insert_erase hsD]
  have hA' : insert s' A' = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s') := by
    rw [hAdef', Finset.insert_erase hsD']
  have hsA : s ∉ A := by
    rw [hAdef]
    exact Finset.notMem_erase _ _
  have hsA' : s' ∉ A' := by
    rw [hAdef']
    exact Finset.notMem_erase _ _
  have hl3 : l ^ 2 = l * l := pow_two l
  have hl2 : 25 ≤ l * l := Nat.mul_le_mul hl hl
  have hmA : l ^ 2 - 2 ≤ A.card := by
    rw [hAdef, Finset.card_erase_of_mem hsD]
    have := hcard.2.2.1
    omega
  have hmA' : l ^ 2 - 2 ≤ A'.card := by
    rw [hAdef', Finset.card_erase_of_mem hsD']
    have := hcard'.2.2.1
    omega
  have hdisj : Disjoint (insert s A) (insert s' A') := by
    rw [hA, hA']
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact hc ((Finset.mem_filter.mp hw).2.1.symm.trans (Finset.mem_filter.mp hw').2.1)
  have hS1 := sum_le_sitePairs l Y A z s (g z) hsX (by
    intro q hq
    have hq' : q ∈ cellSites (cellIdx l v) (insert z Y) (cellIdx l v s) := hA ▸ Finset.mem_insert_of_mem hq
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hq'
    exact ⟨fun e => hsA (e ▸ hq), h2, hnear q (Or.inl h1)⟩)
  have hS2 := sum_le_sitePairs l Y A' z s' (g z) hsX' (by
    intro q hq
    have hq' : q ∈ cellSites (cellIdx l v) (insert z Y) (cellIdx l v s') := hA' ▸ Finset.mem_insert_of_mem hq
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hq'
    exact ⟨fun e => hsA' (e ▸ hq), h2, hnear q (Or.inr h1)⟩)
  obtain ⟨hE1, hE2⟩ := htwo (T2 L) A A' s s' (l ^ 2 - 2) κ (g z) hdisj hsA hsA' (by omega) hmA hmA' hκ (by linarith)
  have hR3 : ∫ p : Label (T2 L) × Label (T2 L), (if SmallPair A A' κ p.1 p.2 then
      partNorm (insert s A ∪ insert s' A') (singVec A A' s s' p.1 p.2) (g z) else 0)
        ∂(labelMeasure (T2 L)).prod (labelMeasure (T2 L)) ≤
      C0 * (HubbardDoping.Spin.pairE s s' (g z) + (κ ^ 2 + 1 / ((l ^ 2 - 2 : ℕ) : ℝ)) *
        ((∑ q ∈ A, HubbardDoping.Spin.pairE s q (g z) + ∑ q ∈ A', HubbardDoping.Spin.pairE s' q (g z)) /
          ((l ^ 2 - 2 : ℕ) : ℝ)) + sqn (g z) / ((l ^ 2 - 2 : ℕ) : ℝ) ^ 2) := by
    refine le_trans (le_of_eq ?_) hE2
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : SmallPair A A' κ p.1 p.2
    · exact (ite_eq_left hp).trans (ite_eq_left hp).symm
    · exact (ite_eq_right hp).trans (ite_eq_right hp).symm
  obtain ⟨r1, r2⟩ := singlet_reduce κ l v Y g s s' z A A' hl hκ hκ4 hg hc hA hA' hmA hmA' _ hR3
  refine ⟨r1, r2.trans ?_⟩
  rw [ite_eq_left ⟨hsX, hsX'⟩]
  have hlam : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    positivity
  have hmpos : (0 : ℝ) < ((l ^ 2 - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l ^ 2 - 2 by omega)
  have h2m : (l : ℝ) ^ 2 ≤ 2 * ((l ^ 2 - 2 : ℕ) : ℝ) := by exact_mod_cast (show l ^ 2 ≤ 2 * (l ^ 2 - 2) by omega)
  have hpow : (l : ℝ) ^ 4 = ((l : ℝ) ^ 2) ^ 2 := by ring
  rw [hpow]
  exact singlet_scale C0 _ (κ ^ 2) _ _ _ _ _ hC0.le (spinPairE_nn _ _ _) (sq_nonneg κ) hmpos hlam h2m _
    (add_le_add hS1 hS2) (add_nonneg (Finset.sum_nonneg fun q _ => spinPairE_nn _ _ _)
      (Finset.sum_nonneg fun q _ => spinPairE_nn _ _ _)) hN

end HubbardPlane
