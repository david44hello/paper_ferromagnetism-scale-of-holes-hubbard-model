-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Flip.Dipole

/-! # One isolated flipped site: the harmonic extension in a cube (Lemma 4.3) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory

/-- The cube of radius `b` around `0`. -/
def box (b : ℕ) : Finset Z3 := Finset.Icc (fun _ => -(b : ℤ)) (fun _ => (b : ℤ))

open Classical in
/-- The energy on all bonds of the cube. -/
def boxE (b : ℕ) (β : Z3 → ℂ) : ℝ := ∑ a, ∑ x ∈ box b, if x + ez a ∈ box b then ‖β (x + ez a) - β x‖ ^ 2 else 0

open Classical in
/-- The energy on the bonds of the cube that do not touch `0`. -/
def boxE' (b : ℕ) (β : Z3 → ℂ) : ℝ :=
  ∑ a, ∑ x ∈ box b, if x + ez a ∈ box b ∧ x ≠ 0 ∧ x + ez a ≠ 0 then ‖β (x + ez a) - β x‖ ^ 2 else 0

private lemma cube_mem_box (b : ℕ) (x : Z3) :
    x ∈ box b ↔ ∀ j, |x j| ≤ (b : ℤ) := by
  rw [box, Finset.mem_Icc]
  constructor
  · rintro ⟨hl, hh⟩ j
    exact abs_le.mpr ⟨hl j, hh j⟩
  · intro hx
    exact ⟨fun j => (abs_le.mp (hx j)).1,
      fun j => (abs_le.mp (hx j)).2⟩

private lemma cube_ez_apply (a j : Fin 3) :
    ez a j = if j = a then 1 else 0 := by
  classical
  by_cases h : j = a
  · subst j
    simp [ez, stepZ]
  · simp [ez, stepZ, h, Ne.symm h]

private lemma cube_ez_ne_zero (a : Fin 3) : ez a ≠ 0 := by
  intro h
  have hh : (1 : ℤ) = 0 := by
    simpa [ez, stepZ] using congrFun h a
  norm_num at hh

private lemma cube_boundary_of_not_mem (b : ℕ) (x : Z3)
    (hx : x ∉ box b) :
    ∃ j, (b : ℤ) ≤ |x j| := by
  classical
  by_contra h
  push_neg at h
  exact hx ((cube_mem_box b x).2 fun j => le_of_lt (h j))

private lemma cube_neighbours_mem (b : ℕ) (x : Z3)
    (hx : ∀ j, |x j| < (b : ℤ)) (a : Fin 3) :
    x + ez a ∈ box b ∧ x - ez a ∈ box b := by
  classical
  constructor
  · apply (cube_mem_box b (x + ez a)).2
    intro j
    rcases abs_lt.mp (hx j) with ⟨hjlo, hjhi⟩
    change |x j + (ez a) j| ≤ (b : ℤ)
    rw [cube_ez_apply a j]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> omega
  · apply (cube_mem_box b (x - ez a)).2
    intro j
    rcases abs_lt.mp (hx j) with ⟨hjlo, hjhi⟩
    change |x j - (ez a) j| ≤ (b : ℤ)
    rw [cube_ez_apply a j]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> omega

private lemma cube_zero_off (b : ℕ) (u : Z3 → ℂ)
    (hu : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0)
    (x : Z3) (hx : x ∉ box b) :
    u x = 0 :=
  hu x (cube_boundary_of_not_mem b x hx)

private lemma cube_zero_step_off (b : ℕ) (u : Z3 → ℂ)
    (hu : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0)
    (x : Z3) (a : Fin 3) (hx : x ∉ box b) :
    u (x + ez a) = 0 := by
  classical
  apply hu (x + ez a)
  by_contra h
  push_neg at h
  exact hx (by
    simpa using (cube_neighbours_mem b (x + ez a) h a).2)

private lemma cube_zero_of_step_off (b : ℕ) (u : Z3 → ℂ)
    (hu : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0)
    (x : Z3) (a : Fin 3) (hx : x + ez a ∉ box b) :
    u x = 0 := by
  classical
  apply hu x
  by_contra h
  push_neg at h
  exact hx (cube_neighbours_mem b x h a).1

private lemma cube_support_finite (b : ℕ) (u : Z3 → ℂ)
    (hu : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) :
    u.support.Finite := by
  classical
  have hsub : u.support ⊆ (box b : Set Z3) := by
    intro x hx
    by_contra h
    have hux : u x ≠ 0 := hx
    exact hux (cube_zero_off b u hu x h)
  exact (box b).finite_toSet.subset hsub

private lemma cube_energy_eq_tsum (b : ℕ) (u : Z3 → ℂ)
    (hu : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) :
    (∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
      ‖u (x + ez a) - u x‖ ^ 2 else 0) = boxE' b u := by
  classical
  calc
    (∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
        ‖u (x + ez a) - u x‖ ^ 2 else 0) =
        ∑ x ∈ box b, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0 := by
      apply tsum_eq_sum
      intro x hx
      have hx0 : u x = 0 := cube_zero_off b u hu x hx
      have hs0 : ∀ a, u (x + ez a) = 0 :=
        fun a => cube_zero_step_off b u hu x a hx
      simp [hx0, hs0]
    _ = ∑ a, ∑ x ∈ box b, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
    _ = boxE' b u := by
      unfold boxE'
      refine Finset.sum_congr rfl ?_
      intro a ha
      refine Finset.sum_congr rfl ?_
      intro x hx
      by_cases hs : x + ez a ∈ box b
      · simp [hs]
      · have hs0 : u (x + ez a) = 0 :=
          cube_zero_off b u hu (x + ez a) hs
        have hx0 : u x = 0 := cube_zero_of_step_off b u hu x a hs
        simp [hs, hs0, hx0]

private lemma cube_dipole_bound (b : ℕ) (u : Z3 → ℂ)
    (hu : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) :
    kap0 * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤ boxE' b u := by
  classical
  calc
    kap0 * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤
        ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0 :=
      lemma_4_1 u (cube_support_finite b u hu)
    _ = boxE' b u := cube_energy_eq_tsum b u hu

private lemma cube_neighbour_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℕ) (u : Z3 → ℂ),
      (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) → ∀ a,
      ‖u (ez a)‖ ^ 2 + ‖u (-ez a)‖ ^ 2 ≤ C * boxE' b u := by
  classical
  obtain ⟨C, hC, h⟩ := neighbour_bound
  refine ⟨C, hC, ?_⟩
  intro b u hu a
  calc
    ‖u (ez a)‖ ^ 2 + ‖u (-ez a)‖ ^ 2 ≤
        C * (∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) :=
      h u (cube_support_finite b u hu) a
    _ = C * boxE' b u := by
      rw [cube_energy_eq_tsum b u hu]

private lemma cube_boxE_nonneg (b : ℕ) (u : Z3 → ℂ) :
    0 ≤ boxE b u := by
  classical
  unfold boxE
  refine Finset.sum_nonneg fun a ha => ?_
  refine Finset.sum_nonneg fun x hx => ?_
  split_ifs <;> positivity

private lemma cube_boxE'_nonneg (b : ℕ) (u : Z3 → ℂ) :
    0 ≤ boxE' b u := by
  classical
  unfold boxE'
  refine Finset.sum_nonneg fun a ha => ?_
  refine Finset.sum_nonneg fun x hx => ?_
  split_ifs <;> positivity

private lemma cube_norm_add_sq (z w : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ‖z + w‖ ^ 2 ≤
      (1 + ε) * ‖z‖ ^ 2 + (1 + 1 / ε) * ‖w‖ ^ 2 := by
  have htriangle : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 (norm_add_le z w)
  have hyoung :
      2 * ‖z‖ * ‖w‖ ≤ ε * ‖z‖ ^ 2 + (1 / ε) * ‖w‖ ^ 2 := by
    have hh : 0 ≤ (ε * ‖z‖ - ‖w‖) ^ 2 / ε :=
      div_nonneg (sq_nonneg _) hε.le
    have hid :
        (ε * ‖z‖ - ‖w‖) ^ 2 / ε =
          ε * ‖z‖ ^ 2 + (1 / ε) * ‖w‖ ^ 2 - 2 * ‖z‖ * ‖w‖ := by
      field_simp [ne_of_gt hε] <;> ring
    rw [hid] at hh
    linarith
  nlinarith only [htriangle, hyoung]

private lemma cube_dipole_compare (b : ℕ) (β M g : Z3 → ℂ)
    (hg : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → g x = 0)
    (hrel : ∀ x, x ≠ 0 → g x = β x - M x)
    (ε : ℝ) (hε : 0 < ε) :
    kap0 * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2 ≤
      (1 + ε) * boxE' b g +
        (1 + 1 / ε) * (kap0 * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2) := by
  classical
  have hrel' (a : Fin 3) :
      β (ez a) - β (-ez a) =
        (g (ez a) - g (-ez a)) + (M (ez a) - M (-ez a)) := by
    rw [hrel (ez a) (cube_ez_ne_zero a),
      hrel (-ez a) (by simpa using cube_ez_ne_zero a)]
    ring
  have hsum :
      (∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2) ≤
        (1 + ε) * (∑ a, ‖g (ez a) - g (-ez a)‖ ^ 2) +
          (1 + 1 / ε) * (∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2) := by
    calc
      _ ≤ ∑ a, ((1 + ε) * ‖g (ez a) - g (-ez a)‖ ^ 2 +
          (1 + 1 / ε) * ‖M (ez a) - M (-ez a)‖ ^ 2) := by
        refine Finset.sum_le_sum ?_
        intro a ha
        rw [hrel' a]
        exact cube_norm_add_sq _ _ ε hε
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hk : 0 ≤ kap0 := by norm_num [kap0]
  calc
    kap0 * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2 ≤
        kap0 * ((1 + ε) * (∑ a, ‖g (ez a) - g (-ez a)‖ ^ 2) +
          (1 + 1 / ε) * (∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum hk
    _ = (1 + ε) * (kap0 * ∑ a, ‖g (ez a) - g (-ez a)‖ ^ 2) +
        (1 + 1 / ε) * (kap0 * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2) := by
      ring
    _ ≤ (1 + ε) * boxE' b g +
        (1 + 1 / ε) * (kap0 * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (cube_dipole_bound b g hg) (by linarith))
        le_rfl

private def cube_originE (u : Z3 → ℂ) : ℝ :=
  ∑ a, (‖u (ez a) - u 0‖ ^ 2 + ‖u 0 - u (-ez a)‖ ^ 2)

private lemma cube_zero_mem_box (b : ℕ) : (0 : Z3) ∈ box b := by
  apply (cube_mem_box b 0).2
  intro j
  simp

private lemma cube_unit_mem_box (b : ℕ) (hb : 1 ≤ b) (a : Fin 3) :
    ez a ∈ box b ∧ -ez a ∈ box b := by
  have hbpos : (0 : ℤ) < (b : ℤ) := by
    exact_mod_cast (show 0 < b by omega)
  have hi : ∀ j, |(0 : Z3) j| < (b : ℤ) := by
    intro j
    simpa using hbpos
  simpa using cube_neighbours_mem b 0 hi a

private lemma cube_boxE_split (b : ℕ) (hb : 1 ≤ b) (u : Z3 → ℂ) :
    boxE b u = boxE' b u + cube_originE u := by
  classical
  have h0 := cube_zero_mem_box b
  unfold boxE boxE' cube_originE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have hp := (cube_unit_mem_box b hb a).1
  have hm := (cube_unit_mem_box b hb a).2
  have hn : -ez a ≠ 0 := neg_ne_zero.mpr (cube_ez_ne_zero a)
  have h0n : (0 : Z3) ≠ -ez a := Ne.symm hn
  calc
    (∑ x ∈ box b, if x + ez a ∈ box b then
        ‖u (x + ez a) - u x‖ ^ 2 else 0) =
        ∑ x ∈ box b,
          ((if x + ez a ∈ box b ∧ x ≠ 0 ∧ x + ez a ≠ 0 then
              ‖u (x + ez a) - u x‖ ^ 2 else 0) +
            (if x = 0 then ‖u (ez a) - u 0‖ ^ 2 else 0) +
            (if x = -ez a then ‖u 0 - u (-ez a)‖ ^ 2 else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      by_cases hx0 : x = 0
      · subst x
        simp [h0, hp, cube_ez_ne_zero a, h0n]
      · by_cases hxn : x = -ez a
        · subst x
          simp [h0, hn]
        · have hs : x + ez a ≠ 0 := by
            intro h
            apply hxn
            simpa using congrArg (fun y : Z3 => y - ez a) h
          simp [hx0, hxn, hs]
    _ = (∑ x ∈ box b,
          if x + ez a ∈ box b ∧ x ≠ 0 ∧ x + ez a ≠ 0 then
            ‖u (x + ez a) - u x‖ ^ 2 else 0) +
          (‖u (ez a) - u 0‖ ^ 2 + ‖u 0 - u (-ez a)‖ ^ 2) := by
      simp [Finset.sum_add_distrib, h0, hm, add_assoc]

private lemma cube_boxE'_congr (b : ℕ) (u v : Z3 → ℂ)
    (h : ∀ x, x ≠ 0 → u x = v x) :
    boxE' b u = boxE' b v := by
  classical
  unfold boxE'
  refine Finset.sum_congr rfl ?_
  intro a ha
  refine Finset.sum_congr rfl ?_
  intro x hx
  split_ifs with hc
  · rw [h x hc.2.1, h (x + ez a) hc.2.2]
  · rfl

private lemma cube_norm_add_sq_two (z w : ℂ) :
    ‖z + w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have h := cube_norm_add_sq z w 1 (by norm_num)
  norm_num at h
  nlinarith only [h]

private lemma cube_originE_add (M g : Z3 → ℂ) (η : ℝ) (hη : 0 < η) :
    cube_originE (fun x => M x + g x) ≤
      (1 + η) * cube_originE g + (1 + 1 / η) * cube_originE M := by
  classical
  unfold cube_originE
  calc
    _ ≤ ∑ a : Fin 3,
        ((1 + η) * ‖g (ez a) - g 0‖ ^ 2 +
          (1 + 1 / η) * ‖M (ez a) - M 0‖ ^ 2 +
          ((1 + η) * ‖g 0 - g (-ez a)‖ ^ 2 +
            (1 + 1 / η) * ‖M 0 - M (-ez a)‖ ^ 2)) := by
      refine Finset.sum_le_sum ?_
      intro a ha
      have hp :
          (M (ez a) + g (ez a)) - (M 0 + g 0) =
            (g (ez a) - g 0) + (M (ez a) - M 0) := by ring
      have hm :
          (M 0 + g 0) - (M (-ez a) + g (-ez a)) =
            (g 0 - g (-ez a)) + (M 0 - M (-ez a)) := by ring
      rw [hp, hm]
      exact add_le_add (cube_norm_add_sq _ _ η hη)
        (cube_norm_add_sq _ _ η hη)
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro a ha
      ring

private lemma cube_dipole_origin (M : Z3 → ℂ) :
    (∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2) ≤ 2 * cube_originE M := by
  classical
  calc
    _ ≤ ∑ a : Fin 3,
        2 * (‖M (ez a) - M 0‖ ^ 2 + ‖M 0 - M (-ez a)‖ ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro a ha
      have h :
          M (ez a) - M (-ez a) =
            (M (ez a) - M 0) + (M 0 - M (-ez a)) := by ring
      rw [h]
      exact cube_norm_add_sq_two _ _
    _ = _ := by
      simp only [cube_originE, Finset.mul_sum]

private lemma cube_L2_triangle (b : ℕ) (β M : Z3 → ℂ) :
    (∑ x ∈ box b, ‖M x‖ ^ 2) ≤
      2 * ((∑ x ∈ box b, ‖β x‖ ^ 2) +
        ∑ x ∈ box b, ‖M x - β x‖ ^ 2) := by
  classical
  calc
    _ ≤ ∑ x ∈ box b, 2 * (‖β x‖ ^ 2 + ‖M x - β x‖ ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro x hx
      have h := cube_norm_add_sq_two (β x) (M x - β x)
      have heq : β x + (M x - β x) = M x := by ring
      rw [heq] at h
      exact h
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]

private lemma cube_L2_difference (b : ℕ) (β M g : Z3 → ℂ)
    (hβ : β 0 = 0) (hg0 : g 0 = 0)
    (hrel : ∀ x, x ≠ 0 → g x = β x - M x) :
    (∑ x ∈ box b, ‖M x - β x‖ ^ 2) =
      (∑ x ∈ box b, ‖g x‖ ^ 2) + ‖M 0‖ ^ 2 := by
  classical
  have hp (x : Z3) :
      ‖M x - β x‖ ^ 2 =
        ‖g x‖ ^ 2 + if x = 0 then ‖M 0‖ ^ 2 else 0 := by
    by_cases hx : x = 0
    · subst x
      simp [hβ, hg0]
    · rw [hrel x hx]
      simp [hx, norm_sub_rev]
  calc
    _ = ∑ x ∈ box b,
        (‖g x‖ ^ 2 + if x = 0 then ‖M 0‖ ^ 2 else 0) := by
      exact Finset.sum_congr rfl fun x hx => hp x
    _ = _ := by
      simp [Finset.sum_add_distrib, cube_zero_mem_box]

private def cube_boundarySpace (b : ℕ) : Submodule ℂ (Z3 → ℂ) where
  carrier := {u | ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0}
  zero_mem' := by
    intro x hx
    rfl
  add_mem' := by
    intro u v hu hv x hx
    change u x + v x = 0
    rw [hu x hx, hv x hx, add_zero]
  smul_mem' := by
    intro c u hu x hx
    change c • u x = 0
    rw [hu x hx, smul_zero]

open Classical in
private def cube_edgeMap (b : ℕ) :
    (Z3 → ℂ) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 3 × {x : Z3 // x ∈ box b}) where
  toFun u := WithLp.toLp 2 fun i =>
    if i.2.1 + ez i.1 ∈ box b then u (i.2.1 + ez i.1) - u i.2.1 else 0
  map_add' u v := by
    ext i
    change
      (if i.2.1 + ez i.1 ∈ box b then
        (u (i.2.1 + ez i.1) + v (i.2.1 + ez i.1)) - (u i.2.1 + v i.2.1)
      else 0) =
      (if i.2.1 + ez i.1 ∈ box b then u (i.2.1 + ez i.1) - u i.2.1 else 0) +
      (if i.2.1 + ez i.1 ∈ box b then v (i.2.1 + ez i.1) - v i.2.1 else 0)
    split_ifs <;> ring
  map_smul' c u := by
    ext i
    change
      (if i.2.1 + ez i.1 ∈ box b then
        c * u (i.2.1 + ez i.1) - c * u i.2.1 else 0) =
      c * (if i.2.1 + ez i.1 ∈ box b then
        u (i.2.1 + ez i.1) - u i.2.1 else 0)
    split_ifs <;> ring

private lemma cube_edgeMap_norm_sq (b : ℕ) (u : Z3 → ℂ) :
    ‖cube_edgeMap b u‖ ^ 2 = boxE b u := by
  classical
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change
    (∑ a : Fin 3, ∑ x : {x : Z3 // x ∈ box b},
      ‖(if x.1 + ez a ∈ box b then u (x.1 + ez a) - u x.1 else 0 : ℂ)‖ ^ 2) =
      boxE b u
  unfold boxE
  refine Finset.sum_congr rfl ?_
  intro a ha
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x hx
    exact x.property
  · intro x hx y hy hxy
    exact Subtype.ext hxy
  · intro x hx
    exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  · intro x hx
    by_cases h : x.val + ez a ∈ box b <;> simp [h]

private lemma cube_edge_pythagoras (b : ℕ) (M u : Z3 → ℂ)
    (hinner : inner ℂ (cube_edgeMap b M) (cube_edgeMap b u) = 0) :
    boxE b (fun x => M x + u x) = boxE b M + boxE b u := by
  have hsum :
      cube_edgeMap b (fun x => M x + u x) =
        cube_edgeMap b M + cube_edgeMap b u :=
    (cube_edgeMap b).map_add M u
  rw [← cube_edgeMap_norm_sq b (fun x => M x + u x), hsum,
    ← cube_edgeMap_norm_sq b M, ← cube_edgeMap_norm_sq b u]
  simpa only [pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner

private lemma cube_projection_exists (b : ℕ) (β : Z3 → ℂ) :
    ∃ M : Z3 → ℂ,
      (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → M x = β x) ∧
      (∀ u : Z3 → ℂ,
        (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) →
        boxE b (fun x => M x + u x) = boxE b M + boxE b u) := by
  classical
  let K : Submodule ℂ
      (EuclideanSpace ℂ (Fin 3 × {x : Z3 // x ∈ box b})) :=
    (cube_boundarySpace b).map (cube_edgeMap b)
  let v := cube_edgeMap b β
  have hp :
      K.starProjection v ∈ (cube_boundarySpace b).map (cube_edgeMap b) :=
    Submodule.starProjection_apply_mem K v
  obtain ⟨g, hg, hgeq⟩ := Submodule.mem_map.mp hp
  have hgb : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → g x = 0 := hg
  let M : Z3 → ℂ := β - g
  have hMedge : cube_edgeMap b M = v - K.starProjection v := by
    simp only [M, map_sub, hgeq, v]
  refine ⟨M, ?_, ?_⟩
  · intro x hx
    change β x - g x = β x
    rw [hgb x hx, sub_zero]
  · intro u hu
    apply cube_edge_pythagoras
    rw [hMedge]
    exact Submodule.starProjection_inner_eq_zero (K := K) v
      (cube_edgeMap b u) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)

private lemma cube_sum_range_sub (f : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k + 1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private lemma cube_sum_range_norm_sq (f : ℕ → ℂ) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, f k‖ ^ 2 ≤
      (n : ℝ) * ∑ k ∈ Finset.range n, ‖f k‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        simp
      have hnpos : 0 < (n : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hn)
      have hcoef :
          (1 + 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) + 1 := by
        field_simp [ne_of_gt hnpos] <;> ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        _ ≤ (1 + 1 / (n : ℝ)) *
              ‖∑ k ∈ Finset.range n, f k‖ ^ 2 +
            (1 + 1 / (1 / (n : ℝ))) * ‖f n‖ ^ 2 :=
          cube_norm_add_sq _ _ (1 / (n : ℝ)) (by positivity)
        _ ≤ (1 + 1 / (n : ℝ)) *
              ((n : ℝ) * ∑ k ∈ Finset.range n, ‖f k‖ ^ 2) +
            (1 + 1 / (1 / (n : ℝ))) * ‖f n‖ ^ 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl
        _ = _ := by
          rw [← mul_assoc, hcoef]
          simp only [one_div, inv_inv, Nat.cast_succ]
          ring

private lemma cube_shift_sum_le (s : Finset Z3) (f : Z3 → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (hfs : ∀ x, x ∉ s → f x = 0) (v : Z3) :
    (∑ x ∈ s, f (x + v)) ≤ ∑ x ∈ s, f x := by
  classical
  let t : Finset Z3 := s.image (fun x => x + v)
  have himage : (∑ x ∈ s, f (x + v)) = ∑ y ∈ t, f y := by
    symm
    dsimp [t]
    apply Finset.sum_image
    intro x hx y hy hxy
    exact add_right_cancel hxy
  calc
    _ = ∑ y ∈ t, f y := himage
    _ ≤ ∑ y ∈ s ∪ t, f y :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun y hy hyn => hf y)
    _ = ∑ y ∈ s, f y := by
      symm
      apply Finset.sum_subset Finset.subset_union_left
      intro y hy hyn
      exact hfs y hyn

private lemma cube_poincare (b : ℕ) (u : Z3 → ℂ)
    (hu : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) :
    (∑ x ∈ box b, ‖u x‖ ^ 2) ≤
      4 * (b : ℝ) ^ 2 * boxE b u := by
  classical
  let n : ℕ := 2 * b
  let F : Z3 → ℝ := fun x => ‖u (x + ez 0) - u x‖ ^ 2
  have hF0 (x : Z3) : 0 ≤ F x := sq_nonneg _
  have hFoff (x : Z3) (hx : x ∉ box b) : F x = 0 := by
    simp [F, cube_zero_off b u hu x hx,
      cube_zero_step_off b u hu x 0 hx]
  have hshift (k : ℕ) :
      (∑ x ∈ box b, F (x + k • ez 0)) ≤ ∑ x ∈ box b, F x :=
    cube_shift_sum_le (box b) F hF0 hFoff (k • ez 0)
  have hval (x : Z3) (hx : x ∈ box b) :
      ‖u x‖ ^ 2 ≤
        (n : ℝ) * ∑ k ∈ Finset.range n, F (x + k • ez 0) := by
    have hlast : u (x + n • ez 0) = 0 := by
      apply hu
      refine ⟨0, ?_⟩
      have hxlo : -(b : ℤ) ≤ x 0 :=
        (abs_le.mp ((cube_mem_box b x).1 hx 0)).1
      have hcoord :
          (x + n • ez (0 : Fin 3)) 0 = x 0 + (n : ℤ) := by
        simp [ez, stepZ, nsmul_eq_mul]
      rw [hcoord]
      apply le_trans ?_ (le_abs_self _)
      dsimp [n]
      push_cast
      omega
    have htel :
        (∑ k ∈ Finset.range n,
          (u (x + (k + 1) • ez 0) - u (x + k • ez 0))) = -u x := by
      rw [cube_sum_range_sub (fun k => u (x + k • ez 0)) n]
      simp only [zero_nsmul, add_zero, hlast, zero_sub]
    have hc := cube_sum_range_norm_sq
      (fun k => u (x + (k + 1) • ez 0) - u (x + k • ez 0)) n
    rw [htel] at hc
    simp only [norm_neg] at hc
    simpa only [F, add_nsmul, one_nsmul, add_assoc] using hc
  have hdir : (∑ x ∈ box b, F x) ≤ boxE b u := by
    calc
      _ = ∑ x ∈ box b,
          if x + ez 0 ∈ box b then ‖u (x + ez 0) - u x‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        by_cases h : x + ez 0 ∈ box b
        · simp [F, h]
        · have hs : u (x + ez 0) = 0 :=
            cube_zero_off b u hu (x + ez 0) h
          have hz : u x = 0 := cube_zero_of_step_off b u hu x 0 h
          simp [F, h, hs, hz]
      _ ≤ boxE b u := by
        unfold boxE
        refine Finset.single_le_sum (s := Finset.univ)
          (f := fun a : Fin 3 =>
            ∑ x ∈ box b,
              if x + ez a ∈ box b then
                ‖u (x + ez a) - u x‖ ^ 2 else 0)
          ?_ (Finset.mem_univ (0 : Fin 3))
        intro a ha
        refine Finset.sum_nonneg ?_
        intro x hx
        split_ifs <;> positivity
  calc
    (∑ x ∈ box b, ‖u x‖ ^ 2) ≤
        ∑ x ∈ box b,
          (n : ℝ) * ∑ k ∈ Finset.range n, F (x + k • ez 0) :=
      Finset.sum_le_sum fun x hx => hval x hx
    _ = (n : ℝ) *
        ∑ k ∈ Finset.range n, ∑ x ∈ box b, F (x + k • ez 0) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (n : ℝ) *
        ∑ _k ∈ Finset.range n, ∑ x ∈ box b, F x := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      exact Finset.sum_le_sum fun k hk => hshift k
    _ = (n : ℝ) ^ 2 * (∑ x ∈ box b, F x) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ (n : ℝ) ^ 2 * boxE b u :=
      mul_le_mul_of_nonneg_left hdir (sq_nonneg _)
    _ = 4 * (b : ℝ) ^ 2 * boxE b u := by
      dsimp [n]
      push_cast
      ring

/-- The average over the six neighbours. -/
private def cube_avg (ψ : Z3 → ℂ) (x : Z3) : ℂ :=
  (∑ a, (ψ (x + ez a) + ψ (x - ez a))) / 6

private lemma cube_lam_eq (t : TorMom 3) :
    (latLam t : ℂ) = (∑ a, ((UnitAddTorus.mFourier (ez a) t : ℂ) +
      UnitAddTorus.mFourier (-ez a) t)) / 6 := by
  have h : ∀ a : Fin 3, (UnitAddTorus.mFourier (ez a) t : ℂ) + UnitAddTorus.mFourier (-ez a) t =
      ((2 * (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).re : ℝ) : ℂ) := by
    intro a
    rw [UnitAddTorus.mFourier_neg, Complex.add_conj]
  simp_rw [h]
  unfold latLam
  rw [← Complex.ofReal_sum, ← Finset.mul_sum]
  push_cast
  ring

private lemma cube_lam_continuous : Continuous (fun t : TorMom 3 => (latLam t : ℂ)) := by
  unfold latLam
  fun_prop

/-- The iterated average as a Fourier integral. -/
private lemma cube_avg_fourier (ψ : Z3 → ℂ) (hψ : ψ.support.Finite) (k : ℕ) :
    ∀ z : Z3, (cube_avg^[k] ψ) z =
      ∫ t : TorMom 3, UnitAddTorus.mFourier z t * ((latLam t : ℂ) ^ k * latHat ψ t) := by
  induction k with
  | zero =>
      intro z
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact (dipole_fourier_inversion ψ hψ z).symm
  | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply']
      have hlam := cube_lam_continuous
      have hhat := dipole_hat_continuous ψ hψ
      have hint : ∀ y : Z3, Integrable (fun t : TorMom 3 =>
          UnitAddTorus.mFourier y t * ((latLam t : ℂ) ^ k * latHat ψ t)) :=
        fun y => dipole_continuous_integrable _
          ((UnitAddTorus.mFourier y).continuous.mul ((hlam.pow k).mul hhat))
      change (∑ a, ((cube_avg^[k] ψ) (z + ez a) + (cube_avg^[k] ψ) (z - ez a))) / 6 = _
      simp_rw [ih, ← integral_add (hint _) (hint _)]
      have hint2 : ∀ a : Fin 3, Integrable (fun t : TorMom 3 =>
          UnitAddTorus.mFourier (z + ez a) t * ((latLam t : ℂ) ^ k * latHat ψ t) +
            UnitAddTorus.mFourier (z - ez a) t * ((latLam t : ℂ) ^ k * latHat ψ t)) :=
        fun a => (hint _).add (hint _)
      rw [← integral_finset_sum _ (fun a _ => hint2 a), ← integral_div]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      change (∑ a, (UnitAddTorus.mFourier (z + ez a) t * ((latLam t : ℂ) ^ k * latHat ψ t) +
        UnitAddTorus.mFourier (z - ez a) t * ((latLam t : ℂ) ^ k * latHat ψ t))) / 6 =
          UnitAddTorus.mFourier z t * ((latLam t : ℂ) ^ (k + 1) * latHat ψ t)
      rw [pow_succ, cube_lam_eq t]
      simp_rw [sub_eq_add_neg, UnitAddTorus.mFourier_add]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      ring

private lemma cube_iterate_harmonic (N : ℕ) (ψ : Z3 → ℂ)
    (hharm : ∀ x, (∀ j, |x j| < (N : ℤ)) → cube_avg ψ x = ψ x) (k : ℕ) :
    ∀ z : Z3, (∀ j, |z j| + (k : ℤ) ≤ N) → (cube_avg^[k] ψ) z = ψ z := by
  induction k with
  | zero =>
      intro z hz
      rfl
  | succ k ih =>
      intro z hz
      rw [Function.iterate_succ_apply']
      have hz' : ∀ j, |z j| < (N : ℤ) := by
        intro j
        have h := hz j
        push_cast at h
        omega
      rw [← hharm z hz']
      change (∑ a, ((cube_avg^[k] ψ) (z + ez a) + (cube_avg^[k] ψ) (z - ez a))) / 6 =
        (∑ a, (ψ (z + ez a) + ψ (z - ez a))) / 6
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have hbound : ∀ j, -((N : ℤ) - k - 1) ≤ z j ∧ z j ≤ (N : ℤ) - k - 1 := by
        intro j
        have h := hz j
        push_cast at h
        exact abs_le.mp (by omega)
      rw [ih (z + ez a), ih (z - ez a)]
      · intro j
        have h := hbound j
        have h1 : |(z - ez a) j| ≤ (N : ℤ) - k := by
          rw [Pi.sub_apply, cube_ez_apply]
          apply abs_le.mpr
          split_ifs <;> constructor <;> omega
        omega
      · intro j
        have h := hbound j
        have h1 : |(z + ez a) j| ≤ (N : ℤ) - k := by
          rw [Pi.add_apply, cube_ez_apply]
          apply abs_le.mpr
          split_ifs <;> constructor <;> omega
        omega

/-- The mean value bound: a function on the cube of radius `N` that is harmonic at the inner points. -/
private lemma cube_mean_value (N : ℕ) (ψ : Z3 → ℂ) (hoff : ∀ x, x ∉ box N → ψ x = 0)
    (hharm : ∀ x, (∀ j, |x j| < (N : ℤ)) → cube_avg ψ x = ψ x) (k : ℕ) (hk : 1 ≤ k)
    (z : Z3) (hz : ∀ j, |z j| + (k : ℤ) ≤ N) :
    ‖ψ z‖ ^ 2 ≤ (k : ℝ) ^ (-(3 / 2) : ℝ) * ∑ x ∈ box N, ‖ψ x‖ ^ 2 := by
  have hfin : ψ.support.Finite := by
    refine (box N).finite_toSet.subset ?_
    intro x hx
    by_contra h
    exact hx (hoff x h)
  have hval := cube_avg_fourier ψ hfin k z
  rw [cube_iterate_harmonic N ψ hharm k z hz] at hval
  have hcont : Continuous (fun t : TorMom 3 =>
      (UnitAddTorus.mFourier z t : ℂ) * (latLam t : ℂ) ^ k) :=
    (UnitAddTorus.mFourier z).continuous.mul (cube_lam_continuous.pow k)
  have hcs := dipole_cauchy_schwarz _ _ hcont (dipole_hat_continuous ψ hfin)
  simp_rw [mul_assoc] at hcs
  rw [← hval, dipole_scalar_parseval ψ hfin] at hcs
  have hm : ∀ t : TorMom 3, ‖(UnitAddTorus.mFourier z t : ℂ) * (latLam t : ℂ) ^ k‖ ^ 2 =
      latLam t ^ (2 * k) := by
    intro t
    rw [norm_mul, dipole_mFourier_norm, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
  simp_rw [hm] at hcs
  have hsum : (∑' x, ‖ψ x‖ ^ 2) = ∑ x ∈ box N, ‖ψ x‖ ^ 2 := by
    apply tsum_eq_sum
    intro x hx
    simp [hoff x hx]
  rw [hsum] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (lam_moment k hk).2
    (Finset.sum_nonneg fun x _ => sq_nonneg _))

private lemma cube_norm_add_expand (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (starRingEnd ℂ w * z).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Orthogonality to all functions with zero values on the surface means harmonic at the inner points. -/
private lemma cube_harmonic (b : ℕ) (M : Z3 → ℂ)
    (horth : ∀ u : Z3 → ℂ, (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) →
      boxE b (fun x => M x + u x) = boxE b M + boxE b u)
    (x : Z3) (hx : ∀ j, |x j| < (b : ℤ)) : cube_avg M x = M x := by
  classical
  let c : ℂ := 6 * M x - ∑ a, (M (x + ez a) + M (x - ez a))
  let u : Z3 → ℂ := fun y => if y = x then c else 0
  have hu : ∀ y, (∃ j, (b : ℤ) ≤ |y j|) → u y = 0 := by
    rintro y ⟨j, hj⟩
    have hne : y ≠ x := by
      rintro rfl
      exact absurd (hx j) (not_lt.mpr hj)
    simp [u, hne]
  have h := horth u hu
  have hxbox : x ∈ box b := (cube_mem_box b x).2 fun j => (hx j).le
  let T : Fin 3 → Z3 → ℝ := fun a y =>
    (if y = x - ez a then 2 * (starRingEnd ℂ c * (M x - M (x - ez a))).re else 0) +
      (if y = x then -(2 * (starRingEnd ℂ c * (M (x + ez a) - M x)).re) else 0)
  have hterm : ∀ a, ∀ y ∈ box b,
      (if y + ez a ∈ box b then ‖(M (y + ez a) + u (y + ez a)) - (M y + u y)‖ ^ 2 else 0) =
        (if y + ez a ∈ box b then ‖M (y + ez a) - M y‖ ^ 2 else 0) +
          (if y + ez a ∈ box b then ‖u (y + ez a) - u y‖ ^ 2 else 0) + T a y := by
    intro a y hy
    obtain ⟨hpb, hmb⟩ := cube_neighbours_mem b x hx a
    by_cases hyx : y = x
    · subst y
      have h1 : x ≠ x - ez a := fun hh => cube_ez_ne_zero a (by
        have h2 := congrArg (fun w => x - w) hh
        simpa using h2.symm)
      have h3 : x + ez a ≠ x := fun hh => cube_ez_ne_zero a (by simpa using hh)
      simp only [T, u, if_neg h1, if_neg h3, if_pos hpb, if_true]
      have h4 : M (x + ez a) + 0 - (M x + c) = (M (x + ez a) - M x) + (0 - c) := by ring
      rw [h4, cube_norm_add_expand]
      simp only [zero_sub, map_neg, neg_mul, Complex.neg_re]
      ring
    · by_cases hyx' : y = x - ez a
      · subst y
        have h1 : x - ez a + ez a = x := by abel
        simp only [T, u, h1, if_neg hyx, if_pos hxbox, if_true]
        have h4 : M x + c - (M (x - ez a) + 0) = (M x - M (x - ez a)) + (c - 0) := by ring
        rw [h4, cube_norm_add_expand]
        simp only [sub_zero, add_zero]
      · have h1 : y + ez a ≠ x := fun hh => hyx' (by rw [← hh]; abel)
        simp [T, u, hyx, hyx', h1]
  have hsumT : ∑ a, ∑ y ∈ box b, T a y = 0 := by
    have h5 : boxE b (fun y => M y + u y) = boxE b M + boxE b u + ∑ a, ∑ y ∈ box b, T a y := by
      unfold boxE
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y hy => hterm a y hy
    linarith
  have hT : ∀ a, ∑ y ∈ box b, T a y = 2 * (starRingEnd ℂ c * (M x - M (x - ez a))).re +
      -(2 * (starRingEnd ℂ c * (M (x + ez a) - M x)).re) := by
    intro a
    have hmb := (cube_neighbours_mem b x hx a).2
    simp only [T, Finset.sum_add_distrib, Finset.sum_ite_eq', hmb, hxbox, if_true]
  have hc : 2 * ‖c‖ ^ 2 = 0 := by
    rw [← hsumT]
    simp_rw [hT]
    have h6 : ‖c‖ ^ 2 = (starRingEnd ℂ c * c).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    have h7 : c = ∑ a, ((M x - M (x - ez a)) - (M (x + ez a) - M x)) := by
      simp only [c, Fin.sum_univ_three]
      ring
    have h8 : starRingEnd ℂ c * c = ∑ a, (starRingEnd ℂ c * (M x - M (x - ez a)) -
        starRingEnd ℂ c * (M (x + ez a) - M x)) := by
      refine (congrArg (fun w => starRingEnd ℂ c * w) h7).trans ?_
      change starRingEnd ℂ c * (∑ a, ((M x - M (x - ez a)) - (M (x + ez a) - M x))) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_sub _ _ _
    rw [h6, h8, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.sub_re]
    ring
  have hc0 : c = 0 := by
    have h8 : ‖c‖ = 0 := by nlinarith [norm_nonneg c]
    exact norm_eq_zero.mp h8
  have h9 : ∑ a, (M (x + ez a) + M (x - ez a)) = 6 * M x := (sub_eq_zero.mp hc0).symm
  unfold cube_avg
  rw [h9]
  ring

private lemma cube_rpow_eq (y : ℝ) (hy : 0 < y) :
    y ^ (-(3 / 2) : ℝ) = 1 / (y * Real.sqrt y) := by
  rw [Real.rpow_neg hy.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy,
    Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

private lemma cube_scale_bound (b : ℕ) (hb : 3 ≤ b) :
    ((b - 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) ≤ 6 / ((b : ℝ) * Real.sqrt (b : ℝ)) := by
  have hcast : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < (b : ℝ) - 2 := by linarith
  rw [hcast, cube_rpow_eq _ hpos]
  have hs : 0 < Real.sqrt ((b : ℝ) - 2) := Real.sqrt_pos.2 hpos
  have hsb : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hroot : Real.sqrt (b : ℝ) ≤ 2 * Real.sqrt ((b : ℝ) - 2) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [div_le_div_iff₀ (mul_pos hpos hs) (mul_pos (by linarith) hsb)]
  have h1 : (b : ℝ) * Real.sqrt b ≤ (3 * ((b : ℝ) - 2)) * (2 * Real.sqrt ((b : ℝ) - 2)) :=
    mul_le_mul (by linarith) hroot hsb.le (by linarith)
  linarith

/-- The two mean value bounds for a function that is harmonic at the inner points of the cube. -/
private lemma cube_harmonic_mean_bounds :
    ∃ H : ℝ, 0 < H ∧ ∀ b : ℕ, 3 ≤ b →
      ∀ M : Z3 → ℂ,
        (∀ u : Z3 → ℂ,
          (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) →
          boxE b (fun x => M x + u x) = boxE b M + boxE b u) →
        cube_originE M ≤
          H / ((b : ℝ) * Real.sqrt (b : ℝ)) * boxE b M ∧
        ‖M 0‖ ^ 2 ≤
          H / ((b : ℝ) * Real.sqrt (b : ℝ)) *
            (∑ x ∈ box b, ‖M x‖ ^ 2) := by
  classical
  refine ⟨12, by norm_num, ?_⟩
  intro b hb M horth
  have hharm := cube_harmonic b M horth
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ht : 0 < (b : ℝ) * Real.sqrt (b : ℝ) := mul_pos hbpos (Real.sqrt_pos.2 hbpos)
  constructor
  · -- the six differences at the centre
    let N : ℕ := b - 1
    have hN : (N : ℤ) = (b : ℤ) - 1 := by simp only [N]; omega
    let ψ : Fin 3 → Z3 → ℂ := fun a x => if x ∈ box N then M (x + ez a) - M x else 0
    have hψ : ∀ a x, x ∈ box N → ψ a x = M (x + ez a) - M x := by
      intro a x hx
      simp only [ψ, if_pos hx]
    have hmem : ∀ x, x ∈ box N → ∀ j, |x j| < (b : ℤ) := by
      intro x hx j
      have h := (cube_mem_box N x).1 hx j
      omega
    have hψh : ∀ a x, (∀ j, |x j| < (N : ℤ)) → cube_avg (ψ a) x = ψ a x := by
      intro a x hx
      have hxN : x ∈ box N := (cube_mem_box N x).2 fun j => (hx j).le
      have hxa : ∀ j, |(x + ez a) j| < (b : ℤ) := by
        intro j
        have h := (cube_mem_box N _).1 (cube_neighbours_mem N x hx a).1 j
        omega
      rw [hψ a x hxN, ← hharm (x + ez a) hxa, ← hharm x (hmem x hxN)]
      unfold cube_avg
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hψ a _ (cube_neighbours_mem N x hx c).1, hψ a _ (cube_neighbours_mem N x hx c).2,
        show x + ez c + ez a = x + ez a + ez c by abel,
        show x - ez c + ez a = x + ez a - ez c by abel]
      ring
    let E : Fin 3 → ℝ := fun a =>
      ∑ x ∈ box b, if x + ez a ∈ box b then ‖M (x + ez a) - M x‖ ^ 2 else 0
    have hE : ∑ a, E a = boxE b M := rfl
    have hψE : ∀ a, ∑ x ∈ box N, ‖ψ a x‖ ^ 2 ≤ E a := by
      intro a
      calc
        ∑ x ∈ box N, ‖ψ a x‖ ^ 2 =
            ∑ x ∈ box N, if x + ez a ∈ box b then ‖M (x + ez a) - M x‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hψ a x hx, if_pos (cube_neighbours_mem b x (hmem x hx) a).1]
        _ ≤ E a := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            exact (cube_mem_box b x).2 fun j => (hmem x hx j).le
          · intro x _ _
            split_ifs <;> positivity
    have hk : 1 ≤ b - 2 := by omega
    have hkz : ((b - 2 : ℕ) : ℤ) = (b : ℤ) - 2 := by omega
    have hscale := cube_scale_bound b hb
    have hS : 0 ≤ 6 / ((b : ℝ) * Real.sqrt (b : ℝ)) := by positivity
    have hcommon : ∀ a z, (∀ j, |z j| ≤ 1) →
        ‖ψ a z‖ ^ 2 ≤ 6 / ((b : ℝ) * Real.sqrt (b : ℝ)) * E a := by
      intro a z hz
      have h := cube_mean_value N (ψ a) (fun x hx => by simp only [ψ, if_neg hx]) (hψh a)
        (b - 2) hk z (fun j => by
          have h1 := hz j
          omega)
      have hsum0 : 0 ≤ ∑ x ∈ box N, ‖ψ a x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
      exact h.trans ((mul_le_mul_of_nonneg_right hscale hsum0).trans
        (mul_le_mul_of_nonneg_left (hψE a) hS))
    have hN1 : 1 ≤ N := by simp only [N]; omega
    calc
      cube_originE M ≤ ∑ a, (6 / ((b : ℝ) * Real.sqrt (b : ℝ)) * E a +
          6 / ((b : ℝ) * Real.sqrt (b : ℝ)) * E a) := by
        unfold cube_originE
        refine Finset.sum_le_sum fun a _ => add_le_add ?_ ?_
        · have h := hcommon a 0 (fun j => by simp)
          rw [hψ a 0 (cube_zero_mem_box N), zero_add] at h
          exact h
        · have h := hcommon a (-ez a) (fun j => by
            rw [Pi.neg_apply, abs_neg, cube_ez_apply]
            split_ifs <;> simp)
          rw [hψ a (-ez a) (cube_unit_mem_box N hN1 a).2, neg_add_cancel] at h
          exact h
      _ = 12 / ((b : ℝ) * Real.sqrt (b : ℝ)) * boxE b M := by
        rw [← hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
  · -- the value at the centre
    let ψ : Z3 → ℂ := fun x => if x ∈ box b then M x else 0
    have hψ : ∀ x, x ∈ box b → ψ x = M x := by
      intro x hx
      simp only [ψ, if_pos hx]
    have hψh : ∀ x, (∀ j, |x j| < (b : ℤ)) → cube_avg ψ x = ψ x := by
      intro x hx
      rw [hψ x ((cube_mem_box b x).2 fun j => (hx j).le), ← hharm x hx]
      unfold cube_avg
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hψ _ (cube_neighbours_mem b x hx a).1, hψ _ (cube_neighbours_mem b x hx a).2]
    have h := cube_mean_value b ψ (fun x hx => by simp only [ψ, if_neg hx]) hψh b (by omega) 0
      (fun j => by simp)
    rw [hψ 0 (cube_zero_mem_box b), cube_rpow_eq _ hbpos] at h
    have hsum : ∑ x ∈ box b, ‖ψ x‖ ^ 2 = ∑ x ∈ box b, ‖M x‖ ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [hψ x hx]
    rw [hsum] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => sq_nonneg _))
    exact div_le_div_of_nonneg_right (by norm_num) ht.le

private lemma cube_harmonic_bounds :
    ∃ H : ℝ, 0 < H ∧ ∀ b : ℕ, 3 ≤ b →
      (∀ u : Z3 → ℂ,
        (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) →
        (∑ x ∈ box b, ‖u x‖ ^ 2) ≤
          H * (b : ℝ) ^ 2 * boxE b u) ∧
      ∀ M : Z3 → ℂ,
        (∀ u : Z3 → ℂ,
          (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) →
          boxE b (fun x => M x + u x) = boxE b M + boxE b u) →
        cube_originE M ≤
          H / ((b : ℝ) * Real.sqrt (b : ℝ)) * boxE b M ∧
        ‖M 0‖ ^ 2 ≤
          H / ((b : ℝ) * Real.sqrt (b : ℝ)) *
            (∑ x ∈ box b, ‖M x‖ ^ 2) := by
  obtain ⟨H, hH, hmean⟩ := cube_harmonic_mean_bounds
  refine ⟨H + 4, by linarith, ?_⟩
  intro b hb
  have hfour : (4 : ℝ) ≤ H + 4 := by linarith
  have hHH : H ≤ H + 4 := by linarith
  have ht : 0 ≤ (b : ℝ) * Real.sqrt (b : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · intro u hu
    exact (cube_poincare b u hu).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfour (sq_nonneg _))
        (cube_boxE_nonneg b u))
  · intro M horth
    obtain ⟨hgrad, hcentre⟩ := hmean b hb M horth
    constructor
    · exact hgrad.trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hHH ht) (cube_boxE_nonneg b M))
    · exact hcentre.trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hHH ht)
          (Finset.sum_nonneg fun x hx => sq_nonneg _))

private lemma cube_harmonic_projection :
    ∃ H : ℝ, 0 < H ∧ ∀ b : ℕ, 3 ≤ b →
      (∀ u : Z3 → ℂ,
        (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) →
        (∑ x ∈ box b, ‖u x‖ ^ 2) ≤
          H * (b : ℝ) ^ 2 * boxE b u) ∧
      ∀ β : Z3 → ℂ, ∃ M : Z3 → ℂ,
        (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → M x = β x) ∧
        (∀ u : Z3 → ℂ,
          (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) →
          boxE b (fun x => M x + u x) = boxE b M + boxE b u) ∧
        cube_originE M ≤
          H / ((b : ℝ) * Real.sqrt (b : ℝ)) * boxE b M ∧
        ‖M 0‖ ^ 2 ≤
          H / ((b : ℝ) * Real.sqrt (b : ℝ)) *
            (∑ x ∈ box b, ‖M x‖ ^ 2) := by
  obtain ⟨H, hH, hbounds⟩ := cube_harmonic_bounds
  refine ⟨H, hH, ?_⟩
  intro b hb
  obtain ⟨hpoincare, hmean⟩ := hbounds b hb
  refine ⟨hpoincare, ?_⟩
  intro β
  obtain ⟨M, hMb, horth⟩ := cube_projection_exists b β
  obtain ⟨hgrad, hcentre⟩ := hmean M horth
  exact ⟨M, hMb, horth, hgrad, hcentre⟩

private lemma cube_harmonic_estimates :
    ∃ A : ℝ, 0 < A ∧ ∀ b : ℕ, 3 ≤ b →
      ∀ β : Z3 → ℂ, β 0 = 0 →
      ∃ M g : Z3 → ℂ,
        (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → M x = β x) ∧
        (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → g x = 0) ∧
        g 0 = 0 ∧
        (∀ x, x ≠ 0 → g x = β x - M x) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          boxE b M + (1 - ε) * boxE' b g ≤
            boxE' b β +
              A / (ε * (b : ℝ) * Real.sqrt (b : ℝ)) * boxE b M) ∧
        (kap0 * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2 ≤
          A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ))) * boxE b M) ∧
        (∑ x ∈ box b, ‖M x - β x‖ ^ 2 ≤
          A * (b : ℝ) ^ 2 * boxE' b g +
            A / ((b : ℝ) * Real.sqrt (b : ℝ)) *
              ((∑ x ∈ box b, ‖β x‖ ^ 2) +
                ∑ x ∈ box b, ‖M x - β x‖ ^ 2)) := by
  classical
  obtain ⟨H, hH, hprojection⟩ := cube_harmonic_projection
  obtain ⟨C, hC, hneighbour⟩ := cube_neighbour_bound
  have hk : 0 ≤ kap0 := by norm_num [kap0]
  let N : ℝ := 3 * C
  have hN : 0 < N := by dsimp [N]; positivity
  let A : ℝ := H * (1 + N) + (4 * kap0 + 2) * H
  have hHK : 0 ≤ H * (1 + N) := by positivity
  have hAK : H * (1 + N) ≤ A := by
    dsimp [A]
    have hh : 0 ≤ (4 * kap0 + 2) * H := by positivity
    linarith
  have hA2 : 2 * H ≤ A := by
    dsimp [A]
    nlinarith only [hHK, mul_nonneg hk hH.le]
  have hA4 : 4 * kap0 * H ≤ A := by
    dsimp [A]
    nlinarith only [hHK, hH]
  have hA : 0 < A := lt_of_lt_of_le (by positivity : 0 < 2 * H) hA2
  refine ⟨A, hA, ?_⟩
  intro b hb β hβ
  have hb1 : 1 ≤ b := by omega
  have hbpos : 0 < (b : ℝ) := by
    exact_mod_cast (show 0 < b by omega)
  let t : ℝ := (b : ℝ) * Real.sqrt (b : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨hpoincare, hM⟩ := hprojection b hb
  obtain ⟨M, hMb, horth, hgrad, hmean⟩ := hM β
  let g : Z3 → ℂ := fun x => if x = 0 then 0 else β x - M x
  have hg0 : g 0 = 0 := by simp [g]
  have hgrel : ∀ x, x ≠ 0 → g x = β x - M x := by
    intro x hx
    simp [g, hx]
  have hgb : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → g x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [g, hx0]
    · simp [g, hx0, hMb x hx]
  have hpunct : boxE' b β = boxE' b (fun x => M x + g x) := by
    apply cube_boxE'_congr
    intro x hx
    rw [hgrel x hx]
    ring
  have hpyth := horth g hgb
  rw [cube_boxE_split b hb1 (fun x => M x + g x),
    cube_boxE_split b hb1 g, ← hpunct] at hpyth
  have htG : cube_originE g ≤ N * boxE' b g := by
    calc
      cube_originE g =
          ∑ a : Fin 3, (‖g (ez a)‖ ^ 2 + ‖g (-ez a)‖ ^ 2) := by
        simp [cube_originE, hg0]
      _ ≤ ∑ _a : Fin 3, C * boxE' b g := by
        exact Finset.sum_le_sum fun a ha => hneighbour b g hgb a
      _ = N * boxE' b g := by
        simp [N, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hgrad' : cube_originE M ≤ (H / t) * boxE b M := hgrad
  have hmean' :
      ‖M 0‖ ^ 2 ≤ (H / t) * (∑ x ∈ box b, ‖M x‖ ^ 2) := hmean
  refine ⟨M, g, hMb, hgb, hg0, hgrel, ?_, ?_, ?_⟩
  · intro ε hε hε1
    let η : ℝ := ε / N
    have hη : 0 < η := div_pos hε hN
    have hηN : η * N = ε := by
      dsimp [η]
      field_simp [ne_of_gt hN]
    have hηG : η * cube_originE g ≤ ε * boxE' b g := by
      calc
        η * cube_originE g ≤ η * (N * boxE' b g) :=
          mul_le_mul_of_nonneg_left htG hη.le
        _ = ε * boxE' b g := by rw [← mul_assoc, hηN]
    have hcoeff : (1 + 1 / η) * (H / t) ≤ A / (ε * t) := by
      calc
        (1 + 1 / η) * (H / t) = (H * (ε + N)) / (ε * t) := by
          dsimp [η]
          field_simp [ne_of_gt hε, ne_of_gt hN, ne_of_gt ht] <;> ring
        _ ≤ A / (ε * t) := by
          apply div_le_div_of_nonneg_right _ (mul_pos hε ht).le
          calc
            H * (ε + N) ≤ H * (1 + N) :=
              mul_le_mul_of_nonneg_left (by linarith) hH.le
            _ ≤ A := hAK
    have hterm :
        (1 + 1 / η) * cube_originE M ≤
          (A / (ε * t)) * boxE b M := by
      calc
        _ ≤ (1 + 1 / η) * ((H / t) * boxE b M) :=
          mul_le_mul_of_nonneg_left hgrad' (by positivity)
        _ = ((1 + 1 / η) * (H / t)) * boxE b M := by ring
        _ ≤ (A / (ε * t)) * boxE b M :=
          mul_le_mul_of_nonneg_right hcoeff (cube_boxE_nonneg b M)
    have hadd := cube_originE_add M g η hη
    have hest :
        boxE b M + (1 - ε) * boxE' b g ≤
          boxE' b β + A / (ε * t) * boxE b M := by
      nlinarith only [hpyth, hadd, hηG, hterm]
    simpa only [t, mul_assoc] using hest
  · have hcoeff : (2 * kap0) * (H / t) ≤ A / (2 * t) := by
      calc
        (2 * kap0) * (H / t) = (4 * kap0 * H) / (2 * t) := by
          field_simp [ne_of_gt ht] <;> ring
        _ ≤ A / (2 * t) :=
          div_le_div_of_nonneg_right hA4 (by positivity)
    calc
      kap0 * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2 ≤
          kap0 * (2 * cube_originE M) :=
        mul_le_mul_of_nonneg_left (cube_dipole_origin M) hk
      _ = (2 * kap0) * cube_originE M := by ring
      _ ≤ (2 * kap0) * ((H / t) * boxE b M) :=
        mul_le_mul_of_nonneg_left hgrad' (by positivity)
      _ = ((2 * kap0) * (H / t)) * boxE b M := by ring
      _ ≤ (A / (2 * t)) * boxE b M :=
        mul_le_mul_of_nonneg_right hcoeff (cube_boxE_nonneg b M)
  · have hEg : boxE b g ≤ (1 + N) * boxE' b g := by
      rw [cube_boxE_split b hb1 g]
      nlinarith only [htG]
    have hPG :
        (∑ x ∈ box b, ‖g x‖ ^ 2) ≤
          A * (b : ℝ) ^ 2 * boxE' b g := by
      calc
        _ ≤ H * (b : ℝ) ^ 2 * boxE b g := hpoincare g hgb
        _ ≤ H * (b : ℝ) ^ 2 * ((1 + N) * boxE' b g) :=
          mul_le_mul_of_nonneg_left hEg (by positivity)
        _ = (H * (1 + N)) * ((b : ℝ) ^ 2 * boxE' b g) := by ring
        _ ≤ A * ((b : ℝ) ^ 2 * boxE' b g) :=
          mul_le_mul_of_nonneg_right hAK
            (mul_nonneg (sq_nonneg _) (cube_boxE'_nonneg b g))
        _ = A * (b : ℝ) ^ 2 * boxE' b g := by ring
    have hVU :
        0 ≤ (∑ x ∈ box b, ‖β x‖ ^ 2) +
          ∑ x ∈ box b, ‖M x - β x‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun x hx => sq_nonneg _)
        (Finset.sum_nonneg fun x hx => sq_nonneg _)
    have hmeanA :
        ‖M 0‖ ^ 2 ≤
          (A / t) * ((∑ x ∈ box b, ‖β x‖ ^ 2) +
            ∑ x ∈ box b, ‖M x - β x‖ ^ 2) := by
      calc
        _ ≤ (H / t) * (∑ x ∈ box b, ‖M x‖ ^ 2) := hmean'
        _ ≤ (H / t) *
            (2 * ((∑ x ∈ box b, ‖β x‖ ^ 2) +
              ∑ x ∈ box b, ‖M x - β x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (cube_L2_triangle b β M) (by positivity)
        _ = ((2 * H) / t) *
            ((∑ x ∈ box b, ‖β x‖ ^ 2) +
              ∑ x ∈ box b, ‖M x - β x‖ ^ 2) := by ring
        _ ≤ (A / t) *
            ((∑ x ∈ box b, ‖β x‖ ^ 2) +
              ∑ x ∈ box b, ‖M x - β x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hA2 ht.le) hVU
    calc
      (∑ x ∈ box b, ‖M x - β x‖ ^ 2) =
          (∑ x ∈ box b, ‖g x‖ ^ 2) + ‖M 0‖ ^ 2 :=
        cube_L2_difference b β M g hβ hg0 hgrel
      _ ≤ A * (b : ℝ) ^ 2 * boxE' b g +
          (A / t) * ((∑ x ∈ box b, ‖β x‖ ^ 2) +
            ∑ x ∈ box b, ‖M x - β x‖ ^ 2) :=
        add_le_add hPG hmeanA

private lemma cube_large_radius (A δ : ℝ) (hA : 0 < A)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 8) :
    ∃ b₀ : ℕ, 3 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      A / ((δ / 8) * (b : ℝ) * Real.sqrt (b : ℝ)) ≤ δ / 16 ∧
      A / ((b : ℝ) * Real.sqrt (b : ℝ)) ≤ (δ / (b : ℝ)) / 2 := by
  let R : ℝ := max 3 (128 * A / δ ^ 2)
  have hR3 : (3 : ℝ) ≤ R := le_max_left _ _
  have hRA : 128 * A / δ ^ 2 ≤ R := le_max_right _ _
  obtain ⟨b₀, hb₀⟩ := exists_nat_ge (R ^ 2)
  have hb₀3 : 3 ≤ b₀ := by
    have hh : (3 : ℝ) ≤ (b₀ : ℝ) := by
      nlinarith [sq_nonneg (R - 3)]
    exact_mod_cast hh
  refine ⟨b₀, hb₀3, ?_⟩
  intro b hb
  have hbb : (b₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (le_trans hb₀3 hb)
  have hbpos : 0 < (b : ℝ) := by linarith
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by linarith
  have hsqrt : R ≤ Real.sqrt (b : ℝ) := by
    calc
      R = Real.sqrt (R ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (b : ℝ) :=
        Real.sqrt_le_sqrt (le_trans hb₀ hbb)
  have hspos : 0 < Real.sqrt (b : ℝ) := by linarith
  have hAroot : A ≤ δ ^ 2 / 128 * Real.sqrt (b : ℝ) := by
    have hh : 128 * A ≤ Real.sqrt (b : ℝ) * δ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hδ)).mp (le_trans hRA hsqrt)
    nlinarith
  have hscale :
      Real.sqrt (b : ℝ) ≤ (b : ℝ) * Real.sqrt (b : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb1 hspos.le
  constructor
  · apply (div_le_iff₀
      (mul_pos (mul_pos (by positivity : 0 < δ / 8) hbpos) hspos)).2
    calc
      A ≤ δ ^ 2 / 128 * Real.sqrt (b : ℝ) := hAroot
      _ ≤ δ ^ 2 / 128 * ((b : ℝ) * Real.sqrt (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = δ / 16 * ((δ / 8) * (b : ℝ) * Real.sqrt (b : ℝ)) := by
        ring
  · apply (div_le_iff₀ (mul_pos hbpos hspos)).2
    have hsmall : δ ^ 2 / 128 ≤ δ / 2 := by
      nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith)]
    calc
      A ≤ δ ^ 2 / 128 * Real.sqrt (b : ℝ) := hAroot
      _ ≤ δ / 2 * Real.sqrt (b : ℝ) :=
        mul_le_mul_of_nonneg_right hsmall hspos.le
      _ = ((δ / (b : ℝ)) / 2) *
          ((b : ℝ) * Real.sqrt (b : ℝ)) := by
        field_simp [ne_of_gt hbpos] <;> ring

/-- **Lemma 4.3** for one cube. `M` agrees with `β` on the surface of the cube and outside. -/
theorem cube_lemma (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ β : Z3 → ℂ, β 0 = 0 → ∃ M : Z3 → ℂ, (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → M x = β x) ∧
      (1 - δ) * boxE b M + (1 - δ) * kap0 * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2 ≤ boxE' b β ∧
      ∑ x ∈ box b, ‖M x - β x‖ ^ 2 ≤ δ / b * ∑ x ∈ box b, ‖β x‖ ^ 2 + Cb * boxE' b β := by
  classical
  obtain ⟨A, hA, happrox⟩ := cube_harmonic_estimates
  obtain ⟨b₀, hb₀3, hlarge⟩ := cube_large_radius A δ hA hδ hδ1
  refine ⟨b₀, ?_⟩
  intro b hb
  have hb3 : 3 ≤ b := le_trans hb₀3 hb
  have hb3r : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
  have hbpos : 0 < (b : ℝ) := by linarith
  have hsqrtpos : 0 < Real.sqrt (b : ℝ) := by positivity
  have hCb : 0 < 4 * A * (b : ℝ) ^ 2 := by positivity
  refine ⟨4 * A * (b : ℝ) ^ 2, hCb, ?_⟩
  intro β hβ
  obtain ⟨M, g, hMb, hgb, _hg0, hgrel, henergy, hMD, hL2⟩ :=
    happrox b hb3 β hβ
  let ε : ℝ := δ / 8
  let q : ℝ := A / (ε * (b : ℝ) * Real.sqrt (b : ℝ))
  let s : ℝ := A / ((b : ℝ) * Real.sqrt (b : ℝ))
  let E : ℝ := boxE b M
  let G : ℝ := boxE' b g
  let B : ℝ := boxE' b β
  let D : ℝ := kap0 * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2
  let DM : ℝ := kap0 * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2
  let U : ℝ := ∑ x ∈ box b, ‖M x - β x‖ ^ 2
  let V : ℝ := ∑ x ∈ box b, ‖β x‖ ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by dsimp [ε]; linarith
  have hεhalf : ε ≤ (1 : ℝ) / 2 := by dsimp [ε]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqbound : q ≤ δ / 16 := by
    simpa only [q, ε] using (hlarge b hb).1
  have hsSmall : s ≤ (δ / (b : ℝ)) / 2 := (hlarge b hb).2
  have hq1 : q ≤ 1 := by linarith
  have hE0 : 0 ≤ E := cube_boxE_nonneg b M
  have hG0 : 0 ≤ G := cube_boxE'_nonneg b g
  have hU0 : 0 ≤ U := by
    exact Finset.sum_nonneg fun x hx => sq_nonneg _
  have hV0 : 0 ≤ V := by
    exact Finset.sum_nonneg fun x hx => sq_nonneg _
  have he : E + (1 - ε) * G ≤ B + q * E :=
    henergy ε hε hε1
  have heclean : (1 - q) * E + (1 - ε) * G ≤ B := by
    nlinarith only [he]
  have hdm : DM ≤
      A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ))) * E := hMD
  have hsplit : D ≤ (1 + ε) * G + (1 + 1 / ε) * DM :=
    cube_dipole_compare b β M g hgb hgrel ε hε
  have hfac : 1 + 1 / ε ≤ 2 / ε := by
    apply (le_div_iff₀ hε).2
    have hinv : (1 / ε) * ε = 1 := by
      field_simp [ne_of_gt hε]
    nlinarith only [hε1, hinv]
  have hcoeff :
      (1 + 1 / ε) *
        (A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ)))) ≤ q := by
    calc
      _ ≤ (2 / ε) *
          (A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ)))) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = q := by
        dsimp [q]
        field_simp [ne_of_gt hε, ne_of_gt hbpos, ne_of_gt hsqrtpos] <;> ring
  have hd : D ≤ (1 + ε) * G + q * E := by
    calc
      D ≤ (1 + ε) * G + (1 + 1 / ε) * DM := hsplit
      _ ≤ (1 + ε) * G + (1 + 1 / ε) *
          (A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ))) * E) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hdm (by positivity))
      _ = (1 + ε) * G +
          ((1 + 1 / ε) *
            (A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ))))) * E := by
        ring
      _ ≤ (1 + ε) * G + q * E :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff hE0)
  have hcoeffE : (1 - δ) * (1 + q) ≤ 1 - q := by
    nlinarith only [hqbound, hδ, mul_nonneg hδ.le hq0]
  have hcoeffG : (1 - δ) * (1 + ε) ≤ 1 - ε := by
    dsimp [ε]
    nlinarith only [hδ, sq_nonneg δ]
  have hmain : (1 - δ) * E + (1 - δ) * D ≤ B := by
    calc
      _ ≤ (1 - δ) * E + (1 - δ) * ((1 + ε) * G + q * E) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 1 - δ))
      _ = (1 - δ) * (1 + q) * E +
          (1 - δ) * (1 + ε) * G := by ring
      _ ≤ (1 - q) * E + (1 - ε) * G :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeffE hE0)
          (mul_le_mul_of_nonneg_right hcoeffG hG0)
      _ ≤ B := heclean
  have hGbound : G ≤ 2 * B := by
    have hh : (1 / 2 : ℝ) * G ≤ B := by
      calc
        _ ≤ (1 - ε) * G :=
          mul_le_mul_of_nonneg_right (by linarith) hG0
        _ ≤ (1 - q) * E + (1 - ε) * G :=
          le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hq1) hE0)
        _ ≤ B := heclean
    linarith
  have hsHalf : s ≤ (1 : ℝ) / 2 := by
    have hh : δ / (b : ℝ) ≤ 1 :=
      (div_le_iff₀ hbpos).2 (by linarith)
    linarith
  have hl : U ≤ A * (b : ℝ) ^ 2 * G + s * (V + U) := hL2
  have htG :
      A * (b : ℝ) ^ 2 * G ≤ A * (b : ℝ) ^ 2 * (2 * B) :=
    mul_le_mul_of_nonneg_left hGbound (by positivity)
  have htV : s * V ≤ ((δ / (b : ℝ)) / 2) * V :=
    mul_le_mul_of_nonneg_right hsSmall hV0
  have htU : s * U ≤ (1 / 2 : ℝ) * U :=
    mul_le_mul_of_nonneg_right hsHalf hU0
  have hnorm :
      U ≤ δ / (b : ℝ) * V + (4 * A * (b : ℝ) ^ 2) * B := by
    nlinarith only [hl, htG, htV, htU]
  refine ⟨M, hMb, ?_, ?_⟩
  · simpa only [E, D, B, mul_assoc] using hmain
  · exact hnorm

end HubbardTexture
