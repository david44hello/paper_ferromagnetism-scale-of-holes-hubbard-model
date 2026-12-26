-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Flip.Cube

/-! # Lemma 4.2 for one label -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

open Classical in
/-- The energy on the free bonds and on the bonds at the isolated flipped sites. -/
def freeStarE (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (β : T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
    (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) then ‖β (x + ee a) - β x‖ ^ 2 else 0

section Isolate

open Classical

variable (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))

private abbrev IsoY : Type :=
  {y : T2 L // Flipped l v ω y ∧ Isolated b l v Y ω y}

private def zc (u : Z2) : T2 L :=
  fun j => (u j : ZMod L)

private lemma i_cast_zero :
    zc (L := L) 0 = 0 := by
  funext j
  simp [zc]

private lemma i_cast_add (u w : Z2) :
    zc (L := L) (u + w) = zc u + zc w := by
  funext j
  simp [zc]

private lemma i_cast_neg (u : Z2) :
    zc (L := L) (-u) = -zc u := by
  funext j
  simp [zc]

private lemma i_cast_ez (a : Fin 2) :
    zc (L := L) (ez a) = ee a := by
  funext j
  by_cases h : j = a
  · subst j
    simp [zc, ez, stepZ, ee]
  · simp [zc, ez, stepZ, ee, Pi.single_apply, h, Ne.symm h]

private def pbk (β : T2 L → ℂ) (y : T2 L) (u : Z2) : ℂ :=
  β (y + zc u)

private lemma i_mem_box (b : ℕ) (u : Z2) :
    u ∈ box b ↔ ∀ j, |u j| ≤ (b : ℤ) := by
  simp only [box, Finset.mem_Icc]
  constructor
  · rintro ⟨hlo, hhi⟩ j
    exact abs_le.mpr ⟨hlo j, hhi j⟩
  · intro h
    constructor
    · intro j
      exact (abs_le.mp (h j)).1
    · intro j
      exact (abs_le.mp (h j)).2

private lemma i_box_mono {r s : ℕ} (h : r ≤ s)
    {u : Z2} (hu : u ∈ box r) : u ∈ box s := by
  apply (i_mem_box s u).mpr
  intro j
  exact ((i_mem_box r u).mp hu j).trans (by exact_mod_cast h)

private lemma i_near_iff (r : ℕ) (y x : T2 L) :
    Near r y x ↔ ∃ u ∈ box r, x = y + zc u := by
  constructor
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, (i_mem_box r u).mpr hu, hx⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, (i_mem_box r u).mp hu, hx⟩

private lemma i_near_symm {r : ℕ} {x y : T2 L}
    (h : Near r x y) : Near r y x := by
  rcases h with ⟨u, hu, rfl⟩
  refine ⟨-u, ?_, ?_⟩
  · intro j
    simpa only [Pi.neg_apply, abs_neg] using hu j
  · change x = (x + zc u) + zc (-u)
    rw [i_cast_neg]
    simp

private lemma i_near_trans {r s : ℕ} {x y z : T2 L}
    (hxy : Near r x y) (hyz : Near s y z) :
    Near (r + s) x z := by
  rcases hxy with ⟨u, hu, rfl⟩
  rcases hyz with ⟨w, hw, rfl⟩
  refine ⟨u + w, ?_, ?_⟩
  · intro j
    calc
      |(u + w) j| ≤ |u j| + |w j| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add (hu j) (hw j)
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change (x + zc u) + zc w =
      x + zc (u + w)
    rw [i_cast_add, add_assoc]

private lemma i_near_mono {r s : ℕ} (h : r ≤ s)
    {x y : T2 L} (hn : Near r x y) : Near s x y := by
  rcases hn with ⟨u, hu, hx⟩
  refine ⟨u, ?_, hx⟩
  intro j
  exact (hu j).trans (by exact_mod_cast h)

private lemma i_translate_inj (r : ℕ) (hL : 2 * r < L)
    (y : T2 L) {u w : Z2} (hu : u ∈ box r) (hw : w ∈ box r)
    (h : y + zc u = y + zc w) : u = w := by
  have hcast : zc (L := L) u = zc w := add_left_cancel h
  have htoNatCast (t : ℤ) (ht : 0 ≤ t) :
      ((t.toNat : ℕ) : ZMod L) = (t : ZMod L) := by
    have hnat : (t.toNat : ℤ) = t := by omega
    simpa only [Int.cast_natCast] using
      congrArg (fun n : ℤ => (n : ZMod L)) hnat
  funext j
  rcases abs_le.mp ((i_mem_box r u).mp hu j) with ⟨hulo, huhi⟩
  rcases abs_le.mp ((i_mem_box r w).mp hw j) with ⟨hwlo, hwhi⟩
  have hu0 : 0 ≤ u j + (r : ℤ) := by omega
  have hw0 : 0 ≤ w j + (r : ℤ) := by omega
  have huL : (u j + (r : ℤ)).toNat < L := by omega
  have hwL : (w j + (r : ℤ)).toNat < L := by omega
  have hcoord : (u j : ZMod L) = (w j : ZMod L) := congrFun hcast j
  have heq :
      (((u j + (r : ℤ)).toNat : ℕ) : ZMod L) =
        (((w j + (r : ℤ)).toNat : ℕ) : ZMod L) := by
    rw [htoNatCast _ hu0, htoNatCast _ hw0]
    simpa only [Int.cast_add, Int.cast_natCast] using
      congrArg (fun z : ZMod L => z + (r : ZMod L)) hcoord
  have heq' := congrArg (fun z : ZMod L => z.val) heq
  rw [ZMod.val_natCast_of_lt huL, ZMod.val_natCast_of_lt hwL] at heq'
  omega

private lemma i_eq_center_iff (r : ℕ) (hL : 2 * r < L)
    (y : T2 L) {u : Z2} (hu : u ∈ box r) :
    y + zc u = y ↔ u = 0 := by
  have hzero : (0 : Z2) ∈ box r := by
    apply (i_mem_box r 0).mpr
    intro j
    simp
  constructor
  · intro h
    exact i_translate_inj r hL y hu hzero
      (by simpa only [i_cast_zero, add_zero] using h)
  · rintro rfl
    simp only [i_cast_zero, add_zero]

private lemma i_ez_bound (a j : Fin 2) :
    |ez a j| ≤ (1 : ℤ) := by
  by_cases h : j = a
  · subst j
    simp [ez, stepZ]
  · simp [ez, stepZ, Pi.single_apply, h, Ne.symm h]

private lemma i_step_mem (r : ℕ) {u : Z2}
    (hu : u ∈ box r) (a : Fin 2) :
    u + ez a ∈ box (r + 1) := by
  apply (i_mem_box (r + 1) (u + ez a)).mpr
  intro j
  calc
    |(u + ez a) j| ≤ |u j| + |ez a j| := abs_add_le _ _
    _ ≤ (r : ℤ) + 1 :=
      add_le_add ((i_mem_box r u).mp hu j) (i_ez_bound a j)
    _ = ((r + 1 : ℕ) : ℤ) := by simp

private lemma i_near_step_iff (r : ℕ)
    (hL : 2 * (r + 1) < L) (y : T2 L) (u : Z2)
    (hu : u ∈ box r) (a : Fin 2) :
    Near r y (y + zc u + ee a) ↔ u + ez a ∈ box r := by
  have hstep :
      y + zc (u + ez a) = (y + zc u) + ee a := by
    rw [i_cast_add, i_cast_ez, add_assoc]
  constructor
  · intro hn
    obtain ⟨w, hw, heq⟩ := (i_near_iff r y _).mp hn
    have huw : u + ez a = w :=
      i_translate_inj (r + 1) hL y
        (i_step_mem r hu a)
        (i_box_mono (by omega : r ≤ r + 1) hw)
        (hstep.trans heq)
    rw [huw]
    exact hw
  · intro hw
    exact (i_near_iff r y _).mpr ⟨u + ez a, hw, hstep.symm⟩

private lemma i_sites_eq_of_near
    {b l : ℕ} {v : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)}
    {y z : IsoY b l v Y ω}
    (h : Near (2 * b) y.1 z.1) : y = z := by
  apply Subtype.ext
  by_contra hne
  exact ((y.2.2 z.1 h).2.2 (Ne.symm hne)) z.2.1

private lemma i_cubes_disjoint
    {b l : ℕ} {v : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)}
    {y z : IsoY b l v Y ω} {x : T2 L}
    (hy : Near b y.1 x) (hz : Near b z.1 x) : y = z := by
  apply i_sites_eq_of_near
  simpa only [two_mul] using
    i_near_trans hy (i_near_symm hz)

private lemma i_dip_eq (β : T2 L → ℂ) :
    dipE b l v Y ω β =
      ∑ y : IsoY b l v Y ω, ∑ a, ‖pbk β y.1 (ez a) - pbk β y.1 (-ez a)‖ ^ 2 := by
  calc
    dipE b l v Y ω β =
        ∑ y ∈ Finset.univ.filter
            (fun y : T2 L => Flipped l v ω y ∧ Isolated b l v Y ω y),
          ∑ a, ‖β (y + ee a) - β (y - ee a)‖ ^ 2 := by
      unfold dipE
      rw [Finset.sum_filter]
    _ = ∑ y : IsoY b l v Y ω, ∑ a, ‖β (y.1 + ee a) - β (y.1 - ee a)‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
      · intro y hy z hz heq
        exact Subtype.ext heq
      · intro y hy
        exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩,
          Finset.mem_univ _, rfl⟩
      · intro y hy
        rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro a ha
      simp only [pbk, i_cast_neg, i_cast_ez,
        sub_eq_add_neg]

private def cubeMap (β : T2 L → ℂ) (F : IsoY b l v Y ω → Z2 → ℂ) (x : T2 L) : ℂ :=
  if h : ∃ (y : IsoY b l v Y ω) (u : Z2),
      u ∈ box (b - 1) ∧ x = y.1 + zc u then
    F h.choose h.choose_spec.choose
  else β x

private lemma i_patch_support (β : T2 L → ℂ) (F : IsoY b l v Y ω → Z2 → ℂ) :
    ∀ x, cubeMap b l v Y ω β F x ≠ β x →
      ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧
        Near (b - 1) y x := by
  intro x hx
  unfold cubeMap at hx
  split_ifs at hx with h
  · rcases h with ⟨y, u, hu, hxu⟩
    refine ⟨y.1, y.2.1, y.2.2, ?_⟩
    exact (i_near_iff (b - 1) y.1 x).mpr ⟨u, hu, hxu⟩
  · exact (hx rfl).elim

private lemma i_patch_on_cube (β : T2 L → ℂ) (F : IsoY b l v Y ω → Z2 → ℂ)
    (hb : 2 ≤ b) (hL : 8 * b + 4 ≤ L)
    (hF : ∀ y u, (∃ j, (b : ℤ) ≤ |u j|) → F y u = pbk β y.1 u)
    (y : IsoY b l v Y ω) (u : Z2) (hu : u ∈ box b) :
    cubeMap b l v Y ω β F (y.1 + zc u) = F y u := by
  unfold cubeMap
  split_ifs with h
  · let z : IsoY b l v Y ω := h.choose
    let w : Z2 := h.choose_spec.choose
    have hw : w ∈ box (b - 1) := h.choose_spec.choose_spec.1
    have hx : y.1 + zc u = z.1 + zc w :=
      h.choose_spec.choose_spec.2
    have hw' : w ∈ box b :=
      i_box_mono (Nat.sub_le b 1) hw
    have hyx : Near b y.1 (y.1 + zc u) :=
      (i_near_iff b y.1 _).mpr ⟨u, hu, rfl⟩
    have hzx : Near b z.1 (y.1 + zc u) :=
      (i_near_iff b z.1 _).mpr ⟨w, hw', hx⟩
    have hzy : z = y := i_cubes_disjoint hzx hyx
    have hx' : y.1 + zc u = y.1 + zc w := by
      simpa only [hzy] using hx
    have huw : u = w :=
      i_translate_inj b (by omega) y.1 hu hw' hx'
    change F z w = F y u
    rw [hzy, ← huw]
  · change pbk β y.1 u = F y u
    symm
    apply hF y u
    by_contra hbdry
    push_neg at hbdry
    have huinner : u ∈ box (b - 1) := by
      apply (i_mem_box (b - 1) u).mpr
      intro j
      have hj := hbdry j
      omega
    exact h ⟨y, u, huinner, rfl⟩

private lemma i_sum_near (b : ℕ) (hL : 2 * b < L)
    (y : T2 L) (G : T2 L → ℝ) :
    (∑ x : T2 L, if Near b y x then G x else 0) =
      ∑ u ∈ box b, G (y + zc u) := by
  calc
    (∑ x : T2 L, if Near b y x then G x else 0) =
        ∑ x ∈ Finset.univ.filter (Near b y), G x := by
      rw [Finset.sum_filter]
    _ = ∑ u ∈ box b, G (y + zc u) := by
      symm
      refine Finset.sum_bij (fun u _ => y + zc u) ?_ ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (i_near_iff b y _).mpr ⟨u, hu, rfl⟩⟩
      · intro u hu w hw heq
        exact i_translate_inj b hL y hu hw heq
      · intro x hx
        obtain ⟨u, hu, heq⟩ :=
          (i_near_iff b y x).mp (Finset.mem_filter.mp hx).2
        exact ⟨u, hu, heq.symm⟩
      · intro u hu
        rfl

private lemma i_free_iff (y : IsoY b l v Y ω) (a : Fin 2) (x : T2 L)
    (hx : Near b y.1 x) (hz : Near b y.1 (x + ee a)) :
    freeBond l v ω a x ↔ x ≠ y.1 ∧ x + ee a ≠ y.1 := by
  have hx' := y.2.2 x
    (i_near_mono (by omega : b ≤ 2 * b) hx)
  have hz' := y.2.2 (x + ee a)
    (i_near_mono (by omega : b ≤ 2 * b) hz)
  have hc : cellIdx l v x = cellIdx l v (x + ee a) :=
    hx'.1.trans hz'.1.symm
  change
    (cellIdx l v x = cellIdx l v (x + ee a) ∧
      x ∉ (ω (cellIdx l v x)).2 ∧
      x + ee a ∉ (ω (cellIdx l v x)).2) ↔
      x ≠ y.1 ∧ x + ee a ≠ y.1
  constructor
  · rintro ⟨_, hnx, hnz⟩
    constructor
    · intro heq
      apply hnx
      simpa only [Flipped, heq] using y.2.1
    · intro heq
      apply hnz
      rw [heq, hx'.1]
      exact y.2.1
  · rintro ⟨hnx, hnz⟩
    refine ⟨hc, ?_, ?_⟩
    · exact hx'.2.2 hnx
    · rw [hc]
      exact hz'.2.2 hnz

private lemma i_local_bond_eq (β : T2 L → ℂ) (hL : 8 * b + 4 ≤ L)
    (y : IsoY b l v Y ω) :
    (∑ a, ∑ x : T2 L,
      if Near b y.1 x ∧ Near b y.1 (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) =
      boxE' b (pbk β y.1) := by
  unfold boxE'
  apply Finset.sum_congr rfl
  intro a ha
  calc
    (∑ x : T2 L,
        if Near b y.1 x ∧ Near b y.1 (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) =
        ∑ x : T2 L, if Near b y.1 x then
          (if Near b y.1 (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hn : Near b y.1 x <;> simp [hn]
    _ = ∑ u ∈ box b,
        if Near b y.1 ((y.1 + zc u) + ee a) ∧
            freeBond l v ω a (y.1 + zc u) then
          ‖β ((y.1 + zc u) + ee a) - β (y.1 + zc u)‖ ^ 2 else 0 :=
      i_sum_near b (by omega) y.1
        (fun x => if Near b y.1 (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      have hxu : Near b y.1 (y.1 + zc u) :=
        (i_near_iff b y.1 _).mpr ⟨u, hu, rfl⟩
      have hstep :
          y.1 + zc (u + ez a) =
            (y.1 + zc u) + ee a := by
        rw [i_cast_add, i_cast_ez, add_assoc]
      have hxn :
          (y.1 + zc u ≠ y.1) ↔ u ≠ 0 :=
        not_congr (i_eq_center_iff b (by omega) y.1 hu)
      have hzn :
          ((y.1 + zc u) + ee a ≠ y.1) ↔
            u + ez a ≠ 0 := by
        rw [← hstep]
        exact not_congr (i_eq_center_iff (b + 1) (by omega)
          y.1 (i_step_mem b hu a))
      have hnear :
          Near b y.1 ((y.1 + zc u) + ee a) ↔
            u + ez a ∈ box b :=
        i_near_step_iff b (by omega) y.1 u hu a
      have hp :
          (Near b y.1 ((y.1 + zc u) + ee a) ∧
            freeBond l v ω a (y.1 + zc u)) ↔
          (u + ez a ∈ box b ∧ u ≠ 0 ∧ u + ez a ≠ 0) := by
        constructor
        · rintro ⟨hn, hf⟩
          obtain ⟨hx, hz⟩ :=
            (i_free_iff b l v Y ω y a
              (y.1 + zc u) hxu hn).mp hf
          exact ⟨hnear.mp hn, hxn.mp hx, hzn.mp hz⟩
        · rintro ⟨hu', hx, hz⟩
          have hn := hnear.mpr hu'
          refine ⟨hn, (i_free_iff b l v Y ω y a
            (y.1 + zc u) hxu hn).mpr ?_⟩
          exact ⟨hxn.mpr hx, hzn.mpr hz⟩
      by_cases hc : u + ez a ∈ box b ∧ u ≠ 0 ∧ u + ez a ≠ 0
      · rw [if_pos (hp.mpr hc), if_pos hc]
        simp only [pbk, i_cast_add,
          i_cast_ez, add_assoc]
      · rw [if_neg (mt hp.mp hc), if_neg hc]

private def resE (β : T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x,
    if freeBond l v ω a x ∧
        ¬∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a) then ‖β (x + ee a) - β x‖ ^ 2
    else 0

private lemma i_residual_nonneg (β : T2 L → ℂ) :
    0 ≤ resE b l v Y ω β := by
  unfold resE
  apply Finset.sum_nonneg
  intro a ha
  apply Finset.sum_nonneg
  intro x hx
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma i_cube_sum (a : Fin 2) (x : T2 L) (p : Prop) (c : ℝ) :
    (∑ y : IsoY b l v Y ω, if Near b y.1 x ∧ Near b y.1 (x + ee a) ∧ p then c else 0) =
      if (∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a)) ∧ p then c else 0 := by
  by_cases hp : p
  · simp only [hp, and_true]
    by_cases h : ∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a)
    · rw [if_pos h]
      obtain ⟨y, hy⟩ := h
      calc
        (∑ z : IsoY b l v Y ω,
            if Near b z.1 x ∧ Near b z.1 (x + ee a) then c else 0) =
            if Near b y.1 x ∧ Near b y.1 (x + ee a) then c else 0 := by
          apply Finset.sum_eq_single y
          · intro z hz hzy
            apply if_neg
            intro hz'
            exact hzy (i_cubes_disjoint hz'.1 hy.1)
          · intro hy'
            exact (hy' (Finset.mem_univ y)).elim
        _ = c := if_pos hy
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro y hy
      apply if_neg
      intro hy'
      exact h ⟨y, hy'⟩
  · simp [hp]

private lemma i_free_ledger (β : T2 L → ℂ) (hL : 8 * b + 4 ≤ L) :
    freeE l v ω β =
      (∑ y : IsoY b l v Y ω, boxE' b (pbk β y.1)) +
        resE b l v Y ω β := by
  have hsplit :
      freeE l v ω β =
        (∑ a, ∑ x : T2 L,
          if (∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a)) ∧
              freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) +
          resE b l v Y ω β := by
    unfold freeE resE
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hf : freeBond l v ω a x <;>
      by_cases hc : ∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a) <;>
      simp [hf, hc]
  rw [hsplit]
  apply congrArg (fun t : ℝ => t + resE b l v Y ω β)
  calc
    (∑ a, ∑ x : T2 L,
        if (∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a)) ∧
            freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) =
        ∑ a, ∑ x : T2 L, ∑ y : IsoY b l v Y ω, if Near b y.1 x ∧ Near b y.1 (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro x hx
      exact (i_cube_sum b l v Y ω a x
        (freeBond l v ω a x) (‖β (x + ee a) - β x‖ ^ 2)).symm
    _ = ∑ a, ∑ y : IsoY b l v Y ω, ∑ x : T2 L,
          if Near b y.1 x ∧ Near b y.1 (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ y : IsoY b l v Y ω, ∑ a, ∑ x : T2 L,
          if Near b y.1 x ∧ Near b y.1 (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ y : IsoY b l v Y ω, boxE' b (pbk β y.1) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact i_local_bond_eq b l v Y ω β hL y

private lemma i_near_self (r : ℕ) (x : T2 L) :
    Near r x x := by
  refine ⟨0, ?_, ?_⟩
  · intro j
    simp
  · change x = x + zc 0
    rw [i_cast_zero, add_zero]

private lemma i_near_unit (a : Fin 2) (x : T2 L) :
    Near 1 x (x + ee a) := by
  refine ⟨ez a, ?_, ?_⟩
  · intro j
    exact i_ez_bound a j
  · change x + ee a = x + zc (ez a)
    rw [i_cast_ez]

private lemma i_inner_neighbours (b : ℕ) (hb : 1 ≤ b)
    (a : Fin 2) {y x : T2 L} (hn : Near (b - 1) y x) :
    Near b y x ∧ Near b y (x + ee a) ∧ Near b y (x - ee a) := by
  have hr : b - 1 + 1 = b := by omega
  have hback : Near 1 x (x - ee a) := by
    refine ⟨-ez a, ?_, ?_⟩
    · intro j
      simpa only [Pi.neg_apply, abs_neg, Nat.cast_one] using i_ez_bound a j
    · change x - ee a = x + zc (-ez a)
      rw [i_cast_neg, i_cast_ez]
      exact sub_eq_add_neg x (ee a)
  refine ⟨i_near_mono (Nat.sub_le b 1) hn, ?_, ?_⟩
  · simpa only [hr] using
      i_near_trans hn (i_near_unit a x)
  · simpa only [hr] using i_near_trans hn hback

private lemma i_patch_off_bond (β : T2 L → ℂ) (F : IsoY b l v Y ω → Z2 → ℂ)
    (hb : 2 ≤ b) (a : Fin 2) (x : T2 L)
    (hc : ¬∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a)) :
    cubeMap b l v Y ω β F x = β x ∧
      cubeMap b l v Y ω β F (x + ee a) = β (x + ee a) := by
  constructor
  · by_contra hne
    obtain ⟨y, hy, hi, hn⟩ :=
      i_patch_support b l v Y ω β F x hne
    rcases i_inner_neighbours b (by omega) a hn with ⟨hx, hz, _⟩
    exact hc ⟨⟨y, hy, hi⟩, hx, hz⟩
  · by_contra hne
    obtain ⟨y, hy, hi, hn⟩ :=
      i_patch_support b l v Y ω β F (x + ee a) hne
    rcases i_inner_neighbours b (by omega) a hn with ⟨hz, _, hx⟩
    apply hc
    refine ⟨⟨y, hy, hi⟩, ?_, hz⟩
    simpa only [add_sub_cancel_right] using hx

private lemma i_center_bond (hb : 2 ≤ b) (a : Fin 2) (x : T2 L)
    (h : (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
      (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) :
    ∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a) := by
  have h1b : 1 ≤ b := by omega
  rcases h with ⟨hf, hi⟩ | ⟨hf, hi⟩
  · exact ⟨⟨x, hf, hi⟩, i_near_self b x,
      i_near_mono h1b (i_near_unit a x)⟩
  · exact ⟨⟨x + ee a, hf, hi⟩,
      i_near_mono h1b (i_near_symm (i_near_unit a x)),
      i_near_self b (x + ee a)⟩

private lemma i_star_on_bond (y : IsoY b l v Y ω) (a : Fin 2) (x : T2 L)
    (hx : Near b y.1 x) (hz : Near b y.1 (x + ee a)) :
    freeBond l v ω a x ∨
      (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
      (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) := by
  by_cases hxy : x = y.1
  · exact Or.inr (Or.inl (by simpa only [hxy] using y.2))
  · by_cases hzy : x + ee a = y.1
    · exact Or.inr (Or.inr (by simpa only [hzy] using y.2))
    · exact Or.inl ((i_free_iff b l v Y ω y a x hx hz).mpr ⟨hxy, hzy⟩)

private lemma i_full_bond_eq (β : T2 L → ℂ) (F : IsoY b l v Y ω → Z2 → ℂ)
    (hb : 2 ≤ b) (hL : 8 * b + 4 ≤ L)
    (hF : ∀ y u, (∃ j, (b : ℤ) ≤ |u j|) → F y u = pbk β y.1 u)
    (y : IsoY b l v Y ω) :
    (∑ a, ∑ x : T2 L,
      if Near b y.1 x ∧ Near b y.1 (x + ee a) then ‖cubeMap b l v Y ω β F (x + ee a) - cubeMap b l v Y ω β F x‖ ^ 2 else 0) =
      boxE b (F y) := by
  let M : T2 L → ℂ := cubeMap b l v Y ω β F
  change (∑ a, ∑ x : T2 L,
    if Near b y.1 x ∧ Near b y.1 (x + ee a) then ‖M (x + ee a) - M x‖ ^ 2 else 0) = _
  unfold boxE
  apply Finset.sum_congr rfl
  intro a ha
  calc
    (∑ x : T2 L,
        if Near b y.1 x ∧ Near b y.1 (x + ee a) then ‖M (x + ee a) - M x‖ ^ 2 else 0) =
        ∑ x : T2 L, if Near b y.1 x then
          (if Near b y.1 (x + ee a) then ‖M (x + ee a) - M x‖ ^ 2 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hn : Near b y.1 x <;> simp [hn]
    _ = ∑ u ∈ box b,
        if Near b y.1 ((y.1 + zc u) + ee a) then
          ‖M ((y.1 + zc u) + ee a) - M (y.1 + zc u)‖ ^ 2 else 0 :=
      i_sum_near b (by omega) y.1
        (fun x => if Near b y.1 (x + ee a) then ‖M (x + ee a) - M x‖ ^ 2 else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      have hnear :
          Near b y.1 ((y.1 + zc u) + ee a) ↔
            u + ez a ∈ box b :=
        i_near_step_iff b (by omega) y.1 u hu a
      rw [hnear]
      by_cases hs : u + ez a ∈ box b
      · simp only [if_pos hs]
        have hstep :
            y.1 + zc (u + ez a) =
              (y.1 + zc u) + ee a := by
          rw [i_cast_add, i_cast_ez, add_assoc]
        have hpu : M (y.1 + zc u) = F y u :=
          i_patch_on_cube b l v Y ω β F hb hL hF y u hu
        have hpv : M (y.1 + zc (u + ez a)) = F y (u + ez a) :=
          i_patch_on_cube b l v Y ω β F hb hL hF y (u + ez a) hs
        rw [← hstep, hpv, hpu]
      · simp only [if_neg hs]

private lemma i_star_ledger (β : T2 L → ℂ) (F : IsoY b l v Y ω → Z2 → ℂ)
    (hb : 2 ≤ b) (hL : 8 * b + 4 ≤ L)
    (hF : ∀ y u, (∃ j, (b : ℤ) ≤ |u j|) → F y u = pbk β y.1 u) :
    freeStarE b l v Y ω (cubeMap b l v Y ω β F) =
      (∑ y : IsoY b l v Y ω, boxE b (F y)) +
        resE b l v Y ω β := by
  let M : T2 L → ℂ := cubeMap b l v Y ω β F
  change freeStarE b l v Y ω M = _
  have hsplit :
      freeStarE b l v Y ω M =
        (∑ a, ∑ x : T2 L,
          if ∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a) then ‖M (x + ee a) - M x‖ ^ 2 else 0) +
          resE b l v Y ω β := by
    unfold freeStarE resE
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hc : ∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a)
    · have hs :
          freeBond l v ω a x ∨
            (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
            (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) := by
        obtain ⟨y, hyx, hyz⟩ := hc
        exact i_star_on_bond b l v Y ω y a x hyx hyz
      simp only [hs, hc, not_true_eq_false, and_false, if_true, if_false, add_zero]
    · have hM : M x = β x ∧ M (x + ee a) = β (x + ee a) :=
        i_patch_off_bond b l v Y ω β F hb a x hc
      have hs :
          (freeBond l v ω a x ∨
            (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
            (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) ↔
          freeBond l v ω a x := by
        constructor
        · rintro (hf | hf | hf)
          · exact hf
          · exact (hc (i_center_bond b l v Y ω hb a x (Or.inl hf))).elim
          · exact (hc (i_center_bond b l v Y ω hb a x (Or.inr hf))).elim
        · intro hf
          exact Or.inl hf
      simp only [hs, hc, not_false_eq_true, and_true, if_false, zero_add,
        hM.1, hM.2]
  rw [hsplit]
  apply congrArg (fun t : ℝ => t + resE b l v Y ω β)
  calc
    (∑ a, ∑ x : T2 L,
        if ∃ y : IsoY b l v Y ω, Near b y.1 x ∧ Near b y.1 (x + ee a) then ‖M (x + ee a) - M x‖ ^ 2 else 0) =
        ∑ a, ∑ x : T2 L, ∑ y : IsoY b l v Y ω, if Near b y.1 x ∧ Near b y.1 (x + ee a) then ‖M (x + ee a) - M x‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro x hx
      simpa only [and_true] using
        (i_cube_sum b l v Y ω a x True
          (‖M (x + ee a) - M x‖ ^ 2)).symm
    _ = ∑ a, ∑ y : IsoY b l v Y ω, ∑ x : T2 L,
          if Near b y.1 x ∧ Near b y.1 (x + ee a) then ‖M (x + ee a) - M x‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ y : IsoY b l v Y ω, ∑ a, ∑ x : T2 L,
          if Near b y.1 x ∧ Near b y.1 (x + ee a) then ‖M (x + ee a) - M x‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ y : IsoY b l v Y ω, boxE b (F y) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact i_full_bond_eq b l v Y ω β F hb hL hF y

private lemma i_diff_eq (β : T2 L → ℂ) (F : IsoY b l v Y ω → Z2 → ℂ)
    (hb : 2 ≤ b) (hL : 8 * b + 4 ≤ L)
    (hF : ∀ y u, (∃ j, (b : ℤ) ≤ |u j|) → F y u = pbk β y.1 u)
    (y : IsoY b l v Y ω) :
    (∑ x : T2 L, if Near b y.1 x then
      ‖cubeMap b l v Y ω β F x - β x‖ ^ 2 else 0) =
        ∑ u ∈ box b, ‖F y u - pbk β y.1 u‖ ^ 2 := by
  rw [i_sum_near b (by omega) y.1
    (fun x => ‖cubeMap b l v Y ω β F x - β x‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [i_patch_on_cube b l v Y ω β F hb hL hF y u hu]
  rfl

private lemma i_pbk_add (β γ : T2 L → ℂ) (y : T2 L) :
    pbk (β + γ) y = pbk β y + pbk γ y := rfl

private lemma i_pbk_smul (c : ℂ) (β : T2 L → ℂ) (y : T2 L) :
    pbk (c • β) y = c • pbk β y := rfl

private lemma i_cubeMap_add (K : (Z2 → ℂ) →ₗ[ℂ] (Z2 → ℂ)) (β γ : T2 L → ℂ) :
    cubeMap b l v Y ω (β + γ) (fun y => K (pbk (β + γ) y.1)) =
      cubeMap b l v Y ω β (fun y => K (pbk β y.1)) +
        cubeMap b l v Y ω γ (fun y => K (pbk γ y.1)) := by
  funext x
  rw [Pi.add_apply]
  unfold cubeMap
  split_ifs with h
  · simp only [i_pbk_add, map_add, Pi.add_apply]
  · rfl

private lemma i_cubeMap_smul (K : (Z2 → ℂ) →ₗ[ℂ] (Z2 → ℂ)) (c : ℂ) (β : T2 L → ℂ) :
    cubeMap b l v Y ω (c • β) (fun y => K (pbk (c • β) y.1)) =
      c • cubeMap b l v Y ω β (fun y => K (pbk β y.1)) := by
  funext x
  rw [Pi.smul_apply]
  unfold cubeMap
  split_ifs with h
  · simp only [i_pbk_smul, map_smul, Pi.smul_apply]
  · rfl

/-- The linear map `K` of one cube, applied in the cube around every isolated flipped site. -/
private def cubeLin (K : (Z2 → ℂ) →ₗ[ℂ] (Z2 → ℂ)) : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ) where
  toFun β := cubeMap b l v Y ω β (fun y => K (pbk β y.1))
  map_add' β γ := i_cubeMap_add b l v Y ω K β γ
  map_smul' c β := i_cubeMap_smul b l v Y ω K c β

private lemma i_lin_apply (K : (Z2 → ℂ) →ₗ[ℂ] (Z2 → ℂ)) (β : T2 L → ℂ) :
    cubeLin b l v Y ω K β =
      cubeMap b l v Y ω β (fun y => K (pbk β y.1)) := rfl

end Isolate

open Classical in
/-- **Lemma 4.2** for one label. `M` is linear, and `M β` differs from `β` only at distance less than `b` from an isolated flipped site. The
estimates hold for functions `β` that vanish on the flipped sites. -/
theorem lemma_4_2 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)), 8 * b + 4 ≤ L →
      ∃ M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ),
      (∀ β x, M β x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near (b - 1) y x) ∧
      ∀ β : T2 L → ℂ, (∀ y, Flipped l v ω y → β y = 0) →
        (1 - δ) * freeStarE b l v Y ω (M β) + (1 - δ) * kap0 * dipE b l v Y ω β ≤ freeE l v ω β ∧
        ∀ y, Flipped l v ω y → Isolated b l v Y ω y →
          ∑ x, (if Near b y x then ‖M β x - β x‖ ^ 2 else 0) ≤ δ / b * ∑ x, (if Near b y x then ‖β x‖ ^ 2 else 0) +
            Cb * ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
  obtain ⟨b₁, hb₁⟩ := cube_lemma δ hδ hδ1
  refine ⟨max b₁ 2, ?_⟩
  intro b hb
  have hb2 : 2 ≤ b := (le_max_right b₁ 2).trans hb
  obtain ⟨Cb, hCb, K, hK, hcube⟩ :=
    hb₁ b ((le_max_left b₁ 2).trans hb)
  refine ⟨Cb, hCb, ?_⟩
  intro L hL₀ l v Y ω hL
  refine ⟨cubeLin b l v Y ω K, ?_, ?_⟩
  · intro β x hx
    rw [i_lin_apply] at hx
    exact i_patch_support b l v Y ω β _ x hx
  intro β hβ
  have hF (y : IsoY b l v Y ω) :=
    hcube (pbk β y.1) (by
      simpa only [pbk, i_cast_zero, add_zero] using
        hβ y.1 y.2.1)
  have hout : ∀ (y : IsoY b l v Y ω) (u : Z2), (∃ j, (b : ℤ) ≤ |u j|) →
      (fun y : IsoY b l v Y ω => K (pbk β y.1)) y u = pbk β y.1 u :=
    fun y u hu => hK (pbk β y.1) u hu
  have hstar : freeStarE b l v Y ω
      (cubeMap b l v Y ω β (fun y => K (pbk β y.1))) =
        (∑ y : IsoY b l v Y ω, boxE b (K (pbk β y.1))) +
          resE b l v Y ω β :=
    i_star_ledger b l v Y ω β (fun y => K (pbk β y.1)) hb2 hL hout
  have hfree := i_free_ledger b l v Y ω β hL
  rw [i_lin_apply]
  refine ⟨?_, ?_⟩
  · have hsum :
        (1 - δ) *
            (∑ y : IsoY b l v Y ω, boxE b (K (pbk β y.1))) +
          (1 - δ) * kap0 *
            (∑ y : IsoY b l v Y ω, ∑ a, ‖pbk β y.1 (ez a) - pbk β y.1 (-ez a)‖ ^ 2) ≤
          ∑ y : IsoY b l v Y ω, boxE' b (pbk β y.1) := by
      calc
        _ = ∑ y : IsoY b l v Y ω,
            ((1 - δ) * boxE b (K (pbk β y.1)) +
              (1 - δ) * kap0 * ∑ a, ‖pbk β y.1 (ez a) - pbk β y.1 (-ez a)‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun y _ => (hF y).1
    have hR := i_residual_nonneg b l v Y ω β
    rw [hstar, hfree, i_dip_eq b l v Y ω β]
    nlinarith only [hsum, mul_nonneg (le_of_lt hδ) hR]
  · intro y hy hi
    let s : IsoY b l v Y ω := ⟨y, hy, hi⟩
    have hdiff := i_diff_eq b l v Y ω β
      (fun y => K (pbk β y.1)) hb2 hL hout s
    have hmass : (∑ x : T2 L, if Near b s.1 x then ‖β x‖ ^ 2 else 0) =
        ∑ u ∈ box b, ‖pbk β s.1 u‖ ^ 2 :=
      i_sum_near b (by omega) s.1 (fun x => ‖β x‖ ^ 2)
    have hbond := i_local_bond_eq b l v Y ω β hL s
    rw [hdiff, hmass, hbond]
    exact (hF s).2

end HubbardPlane
