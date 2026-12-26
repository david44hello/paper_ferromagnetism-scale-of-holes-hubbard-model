-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Flip.Cube

/-! # All isolated flipped sites (Lemma 4.3) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

open Classical in
/-- The energy on the free bonds and on the bonds at the isolated flipped sites. -/
def freeStarE (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
    (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) then ‖β (x + ee a) - β x‖ ^ 2 else 0

open Classical

private abbrev isolateSites (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) : Type :=
  {y : T3 L // Flipped l v ω y ∧ Isolated b l v Y ω y}

private def isolateCast (u : Z3) : T3 L :=
  fun j => (u j : ZMod L)

private lemma isolate_cast_zero :
    isolateCast (L := L) 0 = 0 := by
  funext j
  simp [isolateCast]

private lemma isolate_cast_add (u w : Z3) :
    isolateCast (L := L) (u + w) = isolateCast u + isolateCast w := by
  funext j
  simp [isolateCast]

private lemma isolate_cast_neg (u : Z3) :
    isolateCast (L := L) (-u) = -isolateCast u := by
  funext j
  simp [isolateCast]

private lemma isolate_cast_ez (a : Fin 3) :
    isolateCast (L := L) (ez a) = ee a := by
  funext j
  by_cases h : j = a
  · subst j
    simp [isolateCast, ez, stepZ, ee]
  · simp [isolateCast, ez, stepZ, ee, Pi.single_apply, h, Ne.symm h]

private def isolatePullback (β : T3 L → ℂ) (y : T3 L) (u : Z3) : ℂ :=
  β (y + isolateCast u)

private lemma isolate_mem_box (b : ℕ) (u : Z3) :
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

private lemma isolate_box_mono {r s : ℕ} (h : r ≤ s)
    {u : Z3} (hu : u ∈ box r) : u ∈ box s := by
  apply (isolate_mem_box s u).mpr
  intro j
  exact ((isolate_mem_box r u).mp hu j).trans (by exact_mod_cast h)

private lemma isolate_near_iff (r : ℕ) (y x : T3 L) :
    Near r y x ↔ ∃ u ∈ box r, x = y + isolateCast u := by
  constructor
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, (isolate_mem_box r u).mpr hu, hx⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, (isolate_mem_box r u).mp hu, hx⟩

private lemma isolate_near_symm {r : ℕ} {x y : T3 L}
    (h : Near r x y) : Near r y x := by
  rcases h with ⟨u, hu, rfl⟩
  refine ⟨-u, ?_, ?_⟩
  · intro j
    simpa only [Pi.neg_apply, abs_neg] using hu j
  · change x = (x + isolateCast u) + isolateCast (-u)
    rw [isolate_cast_neg]
    simp

private lemma isolate_near_trans {r s : ℕ} {x y z : T3 L}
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
  · change (x + isolateCast u) + isolateCast w =
      x + isolateCast (u + w)
    rw [isolate_cast_add, add_assoc]

private lemma isolate_near_mono {r s : ℕ} (h : r ≤ s)
    {x y : T3 L} (hn : Near r x y) : Near s x y := by
  rcases hn with ⟨u, hu, hx⟩
  refine ⟨u, ?_, hx⟩
  intro j
  exact (hu j).trans (by exact_mod_cast h)

private lemma isolate_translate_inj (r : ℕ) (hL : 2 * r < L)
    (y : T3 L) {u w : Z3} (hu : u ∈ box r) (hw : w ∈ box r)
    (h : y + isolateCast u = y + isolateCast w) : u = w := by
  have hcast : isolateCast (L := L) u = isolateCast w := add_left_cancel h
  have htoNatCast (t : ℤ) (ht : 0 ≤ t) :
      ((t.toNat : ℕ) : ZMod L) = (t : ZMod L) := by
    have hnat : (t.toNat : ℤ) = t := by omega
    simpa only [Int.cast_natCast] using
      congrArg (fun n : ℤ => (n : ZMod L)) hnat
  funext j
  rcases abs_le.mp ((isolate_mem_box r u).mp hu j) with ⟨hulo, huhi⟩
  rcases abs_le.mp ((isolate_mem_box r w).mp hw j) with ⟨hwlo, hwhi⟩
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

private lemma isolate_eq_center_iff (r : ℕ) (hL : 2 * r < L)
    (y : T3 L) {u : Z3} (hu : u ∈ box r) :
    y + isolateCast u = y ↔ u = 0 := by
  have hzero : (0 : Z3) ∈ box r := by
    apply (isolate_mem_box r 0).mpr
    intro j
    simp
  constructor
  · intro h
    exact isolate_translate_inj r hL y hu hzero
      (by simpa only [isolate_cast_zero, add_zero] using h)
  · rintro rfl
    simp only [isolate_cast_zero, add_zero]

private lemma isolate_ez_bound (a j : Fin 3) :
    |ez a j| ≤ (1 : ℤ) := by
  by_cases h : j = a
  · subst j
    simp [ez, stepZ]
  · simp [ez, stepZ, Pi.single_apply, h, Ne.symm h]

private lemma isolate_step_mem (r : ℕ) {u : Z3}
    (hu : u ∈ box r) (a : Fin 3) :
    u + ez a ∈ box (r + 1) := by
  apply (isolate_mem_box (r + 1) (u + ez a)).mpr
  intro j
  calc
    |(u + ez a) j| ≤ |u j| + |ez a j| := abs_add_le _ _
    _ ≤ (r : ℤ) + 1 :=
      add_le_add ((isolate_mem_box r u).mp hu j) (isolate_ez_bound a j)
    _ = ((r + 1 : ℕ) : ℤ) := by simp

private lemma isolate_near_step_iff (r : ℕ)
    (hL : 2 * (r + 1) < L) (y : T3 L) (u : Z3)
    (hu : u ∈ box r) (a : Fin 3) :
    Near r y (y + isolateCast u + ee a) ↔ u + ez a ∈ box r := by
  have hstep :
      y + isolateCast (u + ez a) = (y + isolateCast u) + ee a := by
    rw [isolate_cast_add, isolate_cast_ez, add_assoc]
  constructor
  · intro hn
    obtain ⟨w, hw, heq⟩ := (isolate_near_iff r y _).mp hn
    have huw : u + ez a = w :=
      isolate_translate_inj (r + 1) hL y
        (isolate_step_mem r hu a)
        (isolate_box_mono (by omega : r ≤ r + 1) hw)
        (hstep.trans heq)
    rw [huw]
    exact hw
  · intro hw
    exact (isolate_near_iff r y _).mpr ⟨u + ez a, hw, hstep.symm⟩

private lemma isolate_sites_eq_of_near
    {b l : ℕ} {v : T3 L} {Y : Finset (T3 L)}
    {ω : T3 L → Label (T3 L)}
    {y z : isolateSites b l v Y ω}
    (h : Near (2 * b) y.val z.val) : y = z := by
  apply Subtype.ext
  by_contra hne
  exact ((y.property.2 z.val h).2.2 (Ne.symm hne)) z.property.1

private lemma isolate_cubes_disjoint
    {b l : ℕ} {v : T3 L} {Y : Finset (T3 L)}
    {ω : T3 L → Label (T3 L)}
    {y z : isolateSites b l v Y ω} {x : T3 L}
    (hy : Near b y.val x) (hz : Near b z.val x) : y = z := by
  apply isolate_sites_eq_of_near
  simpa only [two_mul] using
    isolate_near_trans hy (isolate_near_symm hz)

private lemma isolate_sum_subtype {α : Type*} [Fintype α]
    (p : α → Prop) (f : α → ℝ) :
    (∑ x : {x // p x}, f x.val) =
      ∑ x : α, if p x then f x else 0 := by
  classical
  calc
    (∑ x : {x // p x}, f x.val) =
        ∑ x ∈ Finset.univ.filter p, f x := by
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩
      · intro x hx y hy hxy
        exact Subtype.ext hxy
      · intro y hy
        exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩,
          Finset.mem_univ _, rfl⟩
      · intro x hx
        rfl
    _ = ∑ x : α, if p x then f x else 0 := by
      rw [Finset.sum_filter]

private lemma isolate_dip_eq (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ) :
    dipE b l v Y ω β =
      ∑ y : isolateSites b l v Y ω, ∑ a,
        ‖isolatePullback β y.val (ez a) -
          isolatePullback β y.val (-ez a)‖ ^ 2 := by
  calc
    dipE b l v Y ω β =
        ∑ y ∈ Finset.univ.filter
            (fun y : T3 L => Flipped l v ω y ∧ Isolated b l v Y ω y),
          ∑ a, ‖β (y + ee a) - β (y - ee a)‖ ^ 2 := by
      unfold dipE
      rw [Finset.sum_filter]
    _ = ∑ y : isolateSites b l v Y ω, ∑ a,
          ‖β (y.val + ee a) - β (y.val - ee a)‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩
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
      simp only [isolatePullback, isolate_cast_neg, isolate_cast_ez,
        sub_eq_add_neg]

private def isolatePatch (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ)
    (F : isolateSites b l v Y ω → Z3 → ℂ) (x : T3 L) : ℂ :=
  if h : ∃ (y : isolateSites b l v Y ω) (u : Z3),
      u ∈ box (b - 1) ∧ x = y.val + isolateCast u then
    F h.choose h.choose_spec.choose
  else β x

private lemma isolate_patch_support (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ)
    (F : isolateSites b l v Y ω → Z3 → ℂ) :
    ∀ x, isolatePatch b l v Y ω β F x ≠ β x →
      ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧
        Near (b - 1) y x := by
  intro x hx
  unfold isolatePatch at hx
  split_ifs at hx with h
  · rcases h with ⟨y, u, hu, hxu⟩
    refine ⟨y.val, y.property.1, y.property.2, ?_⟩
    exact (isolate_near_iff (b - 1) y.val x).mpr ⟨u, hu, hxu⟩
  · exact (hx rfl).elim

private lemma isolate_patch_on_cube (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ)
    (F : isolateSites b l v Y ω → Z3 → ℂ)
    (hb : 2 ≤ b) (hL : 8 * b + 4 ≤ L)
    (hF : ∀ y u, (∃ j, (b : ℤ) ≤ |u j|) →
      F y u = isolatePullback β y.val u)
    (y : isolateSites b l v Y ω) (u : Z3) (hu : u ∈ box b) :
    isolatePatch b l v Y ω β F (y.val + isolateCast u) = F y u := by
  unfold isolatePatch
  split_ifs with h
  · let z : isolateSites b l v Y ω := h.choose
    let w : Z3 := h.choose_spec.choose
    have hw : w ∈ box (b - 1) := h.choose_spec.choose_spec.1
    have hx : y.val + isolateCast u = z.val + isolateCast w :=
      h.choose_spec.choose_spec.2
    have hw' : w ∈ box b :=
      isolate_box_mono (Nat.sub_le b 1) hw
    have hyx : Near b y.val (y.val + isolateCast u) :=
      (isolate_near_iff b y.val _).mpr ⟨u, hu, rfl⟩
    have hzx : Near b z.val (y.val + isolateCast u) :=
      (isolate_near_iff b z.val _).mpr ⟨w, hw', hx⟩
    have hzy : z = y := isolate_cubes_disjoint hzx hyx
    have hx' : y.val + isolateCast u = y.val + isolateCast w := by
      simpa only [hzy] using hx
    have huw : u = w :=
      isolate_translate_inj b (by omega) y.val hu hw' hx'
    change F z w = F y u
    rw [hzy, ← huw]
  · change isolatePullback β y.val u = F y u
    symm
    apply hF y u
    by_contra hbdry
    push_neg at hbdry
    have huinner : u ∈ box (b - 1) := by
      apply (isolate_mem_box (b - 1) u).mpr
      intro j
      have hj := hbdry j
      omega
    exact h ⟨y, u, huinner, rfl⟩

private lemma isolate_sum_near (b : ℕ) (hL : 2 * b < L)
    (y : T3 L) (G : T3 L → ℝ) :
    (∑ x : T3 L, if Near b y x then G x else 0) =
      ∑ u ∈ box b, G (y + isolateCast u) := by
  calc
    (∑ x : T3 L, if Near b y x then G x else 0) =
        ∑ x ∈ Finset.univ.filter (Near b y), G x := by
      rw [Finset.sum_filter]
    _ = ∑ u ∈ box b, G (y + isolateCast u) := by
      symm
      refine Finset.sum_bij (fun u _ => y + isolateCast u) ?_ ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isolate_near_iff b y _).mpr ⟨u, hu, rfl⟩⟩
      · intro u hu w hw heq
        exact isolate_translate_inj b hL y hu hw heq
      · intro x hx
        obtain ⟨u, hu, heq⟩ :=
          (isolate_near_iff b y x).mp (Finset.mem_filter.mp hx).2
        exact ⟨u, hu, heq.symm⟩
      · intro u hu
        rfl

private lemma isolate_free_iff (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (y : isolateSites b l v Y ω) (a : Fin 3) (x : T3 L)
    (hx : Near b y.val x) (hz : Near b y.val (x + ee a)) :
    freeBond l v ω a x ↔ x ≠ y.val ∧ x + ee a ≠ y.val := by
  have hx' := y.property.2 x
    (isolate_near_mono (by omega : b ≤ 2 * b) hx)
  have hz' := y.property.2 (x + ee a)
    (isolate_near_mono (by omega : b ≤ 2 * b) hz)
  have hc : cellIdx l v x = cellIdx l v (x + ee a) :=
    hx'.1.trans hz'.1.symm
  change
    (cellIdx l v x = cellIdx l v (x + ee a) ∧
      x ∉ (ω (cellIdx l v x)).2 ∧
      x + ee a ∉ (ω (cellIdx l v x)).2) ↔
      x ≠ y.val ∧ x + ee a ≠ y.val
  constructor
  · rintro ⟨_, hnx, hnz⟩
    constructor
    · intro heq
      apply hnx
      simpa only [Flipped, heq] using y.property.1
    · intro heq
      apply hnz
      rw [heq, hx'.1]
      exact y.property.1
  · rintro ⟨hnx, hnz⟩
    refine ⟨hc, ?_, ?_⟩
    · exact hx'.2.2 hnx
    · rw [hc]
      exact hz'.2.2 hnz

private lemma isolate_local_bond_eq (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ) (hL : 8 * b + 4 ≤ L)
    (y : isolateSites b l v Y ω) :
    (∑ a, ∑ x : T3 L,
      if Near b y.val x ∧ Near b y.val (x + ee a) ∧
          freeBond l v ω a x then
        ‖β (x + ee a) - β x‖ ^ 2 else 0) =
      boxE' b (isolatePullback β y.val) := by
  unfold boxE'
  apply Finset.sum_congr rfl
  intro a ha
  calc
    (∑ x : T3 L,
        if Near b y.val x ∧ Near b y.val (x + ee a) ∧
            freeBond l v ω a x then
          ‖β (x + ee a) - β x‖ ^ 2 else 0) =
        ∑ x : T3 L, if Near b y.val x then
          (if Near b y.val (x + ee a) ∧ freeBond l v ω a x then
            ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hn : Near b y.val x <;> simp [hn]
    _ = ∑ u ∈ box b,
        if Near b y.val ((y.val + isolateCast u) + ee a) ∧
            freeBond l v ω a (y.val + isolateCast u) then
          ‖β ((y.val + isolateCast u) + ee a) -
            β (y.val + isolateCast u)‖ ^ 2 else 0 :=
      isolate_sum_near b (by omega) y.val
        (fun x => if Near b y.val (x + ee a) ∧ freeBond l v ω a x then
          ‖β (x + ee a) - β x‖ ^ 2 else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      have hxu : Near b y.val (y.val + isolateCast u) :=
        (isolate_near_iff b y.val _).mpr ⟨u, hu, rfl⟩
      have hstep :
          y.val + isolateCast (u + ez a) =
            (y.val + isolateCast u) + ee a := by
        rw [isolate_cast_add, isolate_cast_ez, add_assoc]
      have hxn :
          (y.val + isolateCast u ≠ y.val) ↔ u ≠ 0 :=
        not_congr (isolate_eq_center_iff b (by omega) y.val hu)
      have hzn :
          ((y.val + isolateCast u) + ee a ≠ y.val) ↔
            u + ez a ≠ 0 := by
        rw [← hstep]
        exact not_congr (isolate_eq_center_iff (b + 1) (by omega)
          y.val (isolate_step_mem b hu a))
      have hnear :
          Near b y.val ((y.val + isolateCast u) + ee a) ↔
            u + ez a ∈ box b :=
        isolate_near_step_iff b (by omega) y.val u hu a
      have hp :
          (Near b y.val ((y.val + isolateCast u) + ee a) ∧
            freeBond l v ω a (y.val + isolateCast u)) ↔
          (u + ez a ∈ box b ∧ u ≠ 0 ∧ u + ez a ≠ 0) := by
        constructor
        · rintro ⟨hn, hf⟩
          obtain ⟨hx, hz⟩ :=
            (isolate_free_iff b l v Y ω y a
              (y.val + isolateCast u) hxu hn).mp hf
          exact ⟨hnear.mp hn, hxn.mp hx, hzn.mp hz⟩
        · rintro ⟨hu', hx, hz⟩
          have hn := hnear.mpr hu'
          refine ⟨hn, (isolate_free_iff b l v Y ω y a
            (y.val + isolateCast u) hxu hn).mpr ?_⟩
          exact ⟨hxn.mpr hx, hzn.mpr hz⟩
      by_cases hc : u + ez a ∈ box b ∧ u ≠ 0 ∧ u + ez a ≠ 0
      · rw [if_pos (hp.mpr hc), if_pos hc]
        simp only [isolatePullback, isolate_cast_add,
          isolate_cast_ez, add_assoc]
      · rw [if_neg (mt hp.mp hc), if_neg hc]

private def isolateResidualE (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ) : ℝ :=
  ∑ a, ∑ x,
    if freeBond l v ω a x ∧
        ¬∃ y : isolateSites b l v Y ω,
          Near b y.val x ∧ Near b y.val (x + ee a) then
      ‖β (x + ee a) - β x‖ ^ 2
    else 0

private lemma isolate_residual_nonneg (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ) :
    0 ≤ isolateResidualE b l v Y ω β := by
  unfold isolateResidualE
  apply Finset.sum_nonneg
  intro a ha
  apply Finset.sum_nonneg
  intro x hx
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma isolate_cube_sum (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (a : Fin 3) (x : T3 L) (p : Prop) (c : ℝ) :
    (∑ y : isolateSites b l v Y ω,
      if Near b y.val x ∧ Near b y.val (x + ee a) ∧ p then c else 0) =
      if (∃ y : isolateSites b l v Y ω,
        Near b y.val x ∧ Near b y.val (x + ee a)) ∧ p then c else 0 := by
  by_cases hp : p
  · simp only [hp, and_true]
    by_cases h : ∃ y : isolateSites b l v Y ω,
        Near b y.val x ∧ Near b y.val (x + ee a)
    · rw [if_pos h]
      obtain ⟨y, hy⟩ := h
      calc
        (∑ z : isolateSites b l v Y ω,
            if Near b z.val x ∧ Near b z.val (x + ee a) then c else 0) =
            if Near b y.val x ∧ Near b y.val (x + ee a) then c else 0 := by
          apply Finset.sum_eq_single y
          · intro z hz hzy
            apply if_neg
            intro hz'
            exact hzy (isolate_cubes_disjoint hz'.1 hy.1)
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

private lemma isolate_free_ledger (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ) (hL : 8 * b + 4 ≤ L) :
    freeE l v ω β =
      (∑ y : isolateSites b l v Y ω,
        boxE' b (isolatePullback β y.val)) +
        isolateResidualE b l v Y ω β := by
  have hsplit :
      freeE l v ω β =
        (∑ a, ∑ x : T3 L,
          if (∃ y : isolateSites b l v Y ω,
              Near b y.val x ∧ Near b y.val (x + ee a)) ∧
              freeBond l v ω a x then
            ‖β (x + ee a) - β x‖ ^ 2 else 0) +
          isolateResidualE b l v Y ω β := by
    unfold freeE isolateResidualE
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hf : freeBond l v ω a x <;>
      by_cases hc : ∃ y : isolateSites b l v Y ω,
        Near b y.val x ∧ Near b y.val (x + ee a) <;>
      simp [hf, hc]
  rw [hsplit]
  apply congrArg (fun t : ℝ => t + isolateResidualE b l v Y ω β)
  calc
    (∑ a, ∑ x : T3 L,
        if (∃ y : isolateSites b l v Y ω,
            Near b y.val x ∧ Near b y.val (x + ee a)) ∧
            freeBond l v ω a x then
          ‖β (x + ee a) - β x‖ ^ 2 else 0) =
        ∑ a, ∑ x : T3 L, ∑ y : isolateSites b l v Y ω,
          if Near b y.val x ∧ Near b y.val (x + ee a) ∧
              freeBond l v ω a x then
            ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro x hx
      exact (isolate_cube_sum b l v Y ω a x
        (freeBond l v ω a x) (‖β (x + ee a) - β x‖ ^ 2)).symm
    _ = ∑ a, ∑ y : isolateSites b l v Y ω, ∑ x : T3 L,
          if Near b y.val x ∧ Near b y.val (x + ee a) ∧
              freeBond l v ω a x then
            ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ y : isolateSites b l v Y ω, ∑ a, ∑ x : T3 L,
          if Near b y.val x ∧ Near b y.val (x + ee a) ∧
              freeBond l v ω a x then
            ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ y : isolateSites b l v Y ω,
          boxE' b (isolatePullback β y.val) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact isolate_local_bond_eq b l v Y ω β hL y

private lemma isolate_near_self (r : ℕ) (x : T3 L) :
    Near r x x := by
  refine ⟨0, ?_, ?_⟩
  · intro j
    simp
  · change x = x + isolateCast 0
    rw [isolate_cast_zero, add_zero]

private lemma isolate_near_unit (a : Fin 3) (x : T3 L) :
    Near 1 x (x + ee a) := by
  refine ⟨ez a, ?_, ?_⟩
  · intro j
    exact isolate_ez_bound a j
  · change x + ee a = x + isolateCast (ez a)
    rw [isolate_cast_ez]

private lemma isolate_inner_neighbours (b : ℕ) (hb : 1 ≤ b)
    (a : Fin 3) {y x : T3 L} (hn : Near (b - 1) y x) :
    Near b y x ∧ Near b y (x + ee a) ∧ Near b y (x - ee a) := by
  have hr : b - 1 + 1 = b := by omega
  have hback : Near 1 x (x - ee a) := by
    refine ⟨-ez a, ?_, ?_⟩
    · intro j
      simpa only [Pi.neg_apply, abs_neg, Nat.cast_one] using isolate_ez_bound a j
    · change x - ee a = x + isolateCast (-ez a)
      rw [isolate_cast_neg, isolate_cast_ez]
      exact sub_eq_add_neg x (ee a)
  refine ⟨isolate_near_mono (Nat.sub_le b 1) hn, ?_, ?_⟩
  · simpa only [hr] using
      isolate_near_trans hn (isolate_near_unit a x)
  · simpa only [hr] using isolate_near_trans hn hback

private lemma isolate_patch_off_bond (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ)
    (F : isolateSites b l v Y ω → Z3 → ℂ)
    (hb : 2 ≤ b) (a : Fin 3) (x : T3 L)
    (hc : ¬∃ y : isolateSites b l v Y ω,
      Near b y.val x ∧ Near b y.val (x + ee a)) :
    isolatePatch b l v Y ω β F x = β x ∧
      isolatePatch b l v Y ω β F (x + ee a) = β (x + ee a) := by
  constructor
  · by_contra hne
    obtain ⟨y, hy, hi, hn⟩ :=
      isolate_patch_support b l v Y ω β F x hne
    rcases isolate_inner_neighbours b (by omega) a hn with ⟨hx, hz, _⟩
    exact hc ⟨⟨y, hy, hi⟩, hx, hz⟩
  · by_contra hne
    obtain ⟨y, hy, hi, hn⟩ :=
      isolate_patch_support b l v Y ω β F (x + ee a) hne
    rcases isolate_inner_neighbours b (by omega) a hn with ⟨hz, _, hx⟩
    apply hc
    refine ⟨⟨y, hy, hi⟩, ?_, hz⟩
    simpa only [add_sub_cancel_right] using hx

private lemma isolate_center_bond (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (hb : 2 ≤ b) (a : Fin 3) (x : T3 L)
    (h : (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
      (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) :
    ∃ y : isolateSites b l v Y ω,
      Near b y.val x ∧ Near b y.val (x + ee a) := by
  have h1b : 1 ≤ b := by omega
  rcases h with ⟨hf, hi⟩ | ⟨hf, hi⟩
  · exact ⟨⟨x, hf, hi⟩, isolate_near_self b x,
      isolate_near_mono h1b (isolate_near_unit a x)⟩
  · exact ⟨⟨x + ee a, hf, hi⟩,
      isolate_near_mono h1b (isolate_near_symm (isolate_near_unit a x)),
      isolate_near_self b (x + ee a)⟩

private lemma isolate_star_on_bond (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (y : isolateSites b l v Y ω) (a : Fin 3) (x : T3 L)
    (hx : Near b y.val x) (hz : Near b y.val (x + ee a)) :
    freeBond l v ω a x ∨
      (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
      (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) := by
  by_cases hxy : x = y.val
  · exact Or.inr (Or.inl (by simpa only [hxy] using y.property))
  · by_cases hzy : x + ee a = y.val
    · exact Or.inr (Or.inr (by simpa only [hzy] using y.property))
    · exact Or.inl ((isolate_free_iff b l v Y ω y a x hx hz).mpr ⟨hxy, hzy⟩)

private lemma isolate_full_bond_eq (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ)
    (F : isolateSites b l v Y ω → Z3 → ℂ)
    (hb : 2 ≤ b) (hL : 8 * b + 4 ≤ L)
    (hF : ∀ y u, (∃ j, (b : ℤ) ≤ |u j|) →
      F y u = isolatePullback β y.val u)
    (y : isolateSites b l v Y ω) :
    (∑ a, ∑ x : T3 L,
      if Near b y.val x ∧ Near b y.val (x + ee a) then
        ‖isolatePatch b l v Y ω β F (x + ee a) -
          isolatePatch b l v Y ω β F x‖ ^ 2 else 0) =
      boxE b (F y) := by
  let M : T3 L → ℂ := isolatePatch b l v Y ω β F
  change (∑ a, ∑ x : T3 L,
    if Near b y.val x ∧ Near b y.val (x + ee a) then
      ‖M (x + ee a) - M x‖ ^ 2 else 0) = _
  unfold boxE
  apply Finset.sum_congr rfl
  intro a ha
  calc
    (∑ x : T3 L,
        if Near b y.val x ∧ Near b y.val (x + ee a) then
          ‖M (x + ee a) - M x‖ ^ 2 else 0) =
        ∑ x : T3 L, if Near b y.val x then
          (if Near b y.val (x + ee a) then
            ‖M (x + ee a) - M x‖ ^ 2 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hn : Near b y.val x <;> simp [hn]
    _ = ∑ u ∈ box b,
        if Near b y.val ((y.val + isolateCast u) + ee a) then
          ‖M ((y.val + isolateCast u) + ee a) -
            M (y.val + isolateCast u)‖ ^ 2 else 0 :=
      isolate_sum_near b (by omega) y.val
        (fun x => if Near b y.val (x + ee a) then
          ‖M (x + ee a) - M x‖ ^ 2 else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      have hnear :
          Near b y.val ((y.val + isolateCast u) + ee a) ↔
            u + ez a ∈ box b :=
        isolate_near_step_iff b (by omega) y.val u hu a
      rw [hnear]
      by_cases hs : u + ez a ∈ box b
      · simp only [if_pos hs]
        have hstep :
            y.val + isolateCast (u + ez a) =
              (y.val + isolateCast u) + ee a := by
          rw [isolate_cast_add, isolate_cast_ez, add_assoc]
        have hpu : M (y.val + isolateCast u) = F y u :=
          isolate_patch_on_cube b l v Y ω β F hb hL hF y u hu
        have hpv : M (y.val + isolateCast (u + ez a)) = F y (u + ez a) :=
          isolate_patch_on_cube b l v Y ω β F hb hL hF y (u + ez a) hs
        rw [← hstep, hpv, hpu]
      · simp only [if_neg hs]

private lemma isolate_star_ledger (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ)
    (F : isolateSites b l v Y ω → Z3 → ℂ)
    (hb : 2 ≤ b) (hL : 8 * b + 4 ≤ L)
    (hF : ∀ y u, (∃ j, (b : ℤ) ≤ |u j|) →
      F y u = isolatePullback β y.val u) :
    freeStarE b l v Y ω (isolatePatch b l v Y ω β F) =
      (∑ y : isolateSites b l v Y ω, boxE b (F y)) +
        isolateResidualE b l v Y ω β := by
  let M : T3 L → ℂ := isolatePatch b l v Y ω β F
  change freeStarE b l v Y ω M = _
  have hsplit :
      freeStarE b l v Y ω M =
        (∑ a, ∑ x : T3 L,
          if ∃ y : isolateSites b l v Y ω,
              Near b y.val x ∧ Near b y.val (x + ee a) then
            ‖M (x + ee a) - M x‖ ^ 2 else 0) +
          isolateResidualE b l v Y ω β := by
    unfold freeStarE isolateResidualE
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hc : ∃ y : isolateSites b l v Y ω,
        Near b y.val x ∧ Near b y.val (x + ee a)
    · have hs :
          freeBond l v ω a x ∨
            (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
            (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) := by
        obtain ⟨y, hyx, hyz⟩ := hc
        exact isolate_star_on_bond b l v Y ω y a x hyx hyz
      simp only [hs, hc, not_true_eq_false, and_false, if_true, if_false, add_zero]
    · have hM : M x = β x ∧ M (x + ee a) = β (x + ee a) :=
        isolate_patch_off_bond b l v Y ω β F hb a x hc
      have hs :
          (freeBond l v ω a x ∨
            (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
            (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) ↔
          freeBond l v ω a x := by
        constructor
        · rintro (hf | hf | hf)
          · exact hf
          · exact (hc (isolate_center_bond b l v Y ω hb a x (Or.inl hf))).elim
          · exact (hc (isolate_center_bond b l v Y ω hb a x (Or.inr hf))).elim
        · intro hf
          exact Or.inl hf
      simp only [hs, hc, not_false_eq_true, and_true, if_false, zero_add,
        hM.1, hM.2]
  rw [hsplit]
  apply congrArg (fun t : ℝ => t + isolateResidualE b l v Y ω β)
  calc
    (∑ a, ∑ x : T3 L,
        if ∃ y : isolateSites b l v Y ω,
            Near b y.val x ∧ Near b y.val (x + ee a) then
          ‖M (x + ee a) - M x‖ ^ 2 else 0) =
        ∑ a, ∑ x : T3 L, ∑ y : isolateSites b l v Y ω,
          if Near b y.val x ∧ Near b y.val (x + ee a) then
            ‖M (x + ee a) - M x‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro x hx
      simpa only [and_true] using
        (isolate_cube_sum b l v Y ω a x True
          (‖M (x + ee a) - M x‖ ^ 2)).symm
    _ = ∑ a, ∑ y : isolateSites b l v Y ω, ∑ x : T3 L,
          if Near b y.val x ∧ Near b y.val (x + ee a) then
            ‖M (x + ee a) - M x‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ y : isolateSites b l v Y ω, ∑ a, ∑ x : T3 L,
          if Near b y.val x ∧ Near b y.val (x + ee a) then
            ‖M (x + ee a) - M x‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ y : isolateSites b l v Y ω, boxE b (F y) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact isolate_full_bond_eq b l v Y ω β F hb hL hF y

private lemma isolate_energy_ledger (b l : ℕ) (v : T3 L)
    (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L))
    (β : T3 L → ℂ)
    (F : isolateSites b l v Y ω → Z3 → ℂ)
    (hb : 2 ≤ b) (hL : 8 * b + 4 ≤ L)
    (hF : ∀ y u, (∃ j, (b : ℤ) ≤ |u j|) →
      F y u = isolatePullback β y.val u) :
    freeStarE b l v Y ω (isolatePatch b l v Y ω β F) =
        (∑ y : isolateSites b l v Y ω, boxE b (F y)) +
          isolateResidualE b l v Y ω β ∧
    freeE l v ω β =
        (∑ y : isolateSites b l v Y ω,
          boxE' b (isolatePullback β y.val)) +
          isolateResidualE b l v Y ω β ∧
    ∀ y : isolateSites b l v Y ω,
      (∑ x : T3 L, if Near b y.val x then
        ‖isolatePatch b l v Y ω β F x - β x‖ ^ 2 else 0) =
          ∑ u ∈ box b, ‖F y u - isolatePullback β y.val u‖ ^ 2 ∧
      (∑ x : T3 L, if Near b y.val x then ‖β x‖ ^ 2 else 0) =
          ∑ u ∈ box b, ‖isolatePullback β y.val u‖ ^ 2 ∧
      (∑ a, ∑ x : T3 L,
        if Near b y.val x ∧ Near b y.val (x + ee a) ∧
            freeBond l v ω a x then
          ‖β (x + ee a) - β x‖ ^ 2 else 0) =
          boxE' b (isolatePullback β y.val) := by
  refine ⟨isolate_star_ledger b l v Y ω β F hb hL hF,
    isolate_free_ledger b l v Y ω β hL, ?_⟩
  intro y
  refine ⟨?_, ?_, ?_⟩
  · rw [isolate_sum_near b (by omega) y.val
      (fun x => ‖isolatePatch b l v Y ω β F x - β x‖ ^ 2)]
    apply Finset.sum_congr rfl
    intro u hu
    rw [isolate_patch_on_cube b l v Y ω β F hb hL hF y u hu]
    rfl
  · exact isolate_sum_near b (by omega) y.val (fun x => ‖β x‖ ^ 2)
  · exact isolate_local_bond_eq b l v Y ω β hL y

open Classical in
/-- **Lemma 4.3** for one label. `β` vanishes on the flipped sites. `M` differs from `β` only at distance less than `b` from an
isolated flipped site. -/
theorem lemma_4_3 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ),
      8 * b + 4 ≤ L → (∀ y, Flipped l v ω y → β y = 0) → ∃ M : T3 L → ℂ,
      (∀ x, M x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near (b - 1) y x) ∧
      (1 - δ) * freeStarE b l v Y ω M + (1 - δ) * kap0 * dipE b l v Y ω β ≤ freeE l v ω β ∧
      ∀ y, Flipped l v ω y → Isolated b l v Y ω y →
        ∑ x, (if Near b y x then ‖M x - β x‖ ^ 2 else 0) ≤ δ / b * ∑ x, (if Near b y x then ‖β x‖ ^ 2 else 0) +
          Cb * ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
  obtain ⟨b₁, hb₁⟩ := cube_lemma δ hδ hδ1
  refine ⟨max b₁ 2, ?_⟩
  intro b hb
  have hb2 : 2 ≤ b := (le_max_right b₁ 2).trans hb
  obtain ⟨Cb, hCb, hcube⟩ :=
    hb₁ b ((le_max_left b₁ 2).trans hb)
  refine ⟨Cb, hCb, ?_⟩
  intro L hL₀ l v Y ω β hL hβ
  letI : NeZero L := hL₀
  have hloc (y : isolateSites b l v Y ω) :
      ∃ F : Z3 → ℂ,
        (∀ u, (∃ j, (b : ℤ) ≤ |u j|) →
          F u = isolatePullback β y.val u) ∧
        (1 - δ) * boxE b F +
            (1 - δ) * kap0 * ∑ a,
              ‖isolatePullback β y.val (ez a) -
                isolatePullback β y.val (-ez a)‖ ^ 2 ≤
          boxE' b (isolatePullback β y.val) ∧
        ∑ u ∈ box b, ‖F u - isolatePullback β y.val u‖ ^ 2 ≤
          δ / b * ∑ u ∈ box b, ‖isolatePullback β y.val u‖ ^ 2 +
            Cb * boxE' b (isolatePullback β y.val) := by
    apply hcube (isolatePullback β y.val)
    simpa only [isolatePullback, isolate_cast_zero, add_zero] using
      hβ y.val y.property.1
  choose F hF using hloc
  rcases isolate_energy_ledger b l v Y ω β F hb2 hL
      (fun y u hu => (hF y).1 u hu) with
    ⟨hstar, hfree, htranslate⟩
  refine ⟨isolatePatch b l v Y ω β F, ?_, ?_, ?_⟩
  · exact isolate_patch_support b l v Y ω β F
  · have hsum :
        (1 - δ) *
            (∑ y : isolateSites b l v Y ω, boxE b (F y)) +
          (1 - δ) * kap0 *
            (∑ y : isolateSites b l v Y ω, ∑ a,
              ‖isolatePullback β y.val (ez a) -
                isolatePullback β y.val (-ez a)‖ ^ 2) ≤
          ∑ y : isolateSites b l v Y ω,
            boxE' b (isolatePullback β y.val) := by
      calc
        _ = ∑ y : isolateSites b l v Y ω,
            ((1 - δ) * boxE b (F y) +
              (1 - δ) * kap0 * ∑ a,
                ‖isolatePullback β y.val (ez a) -
                  isolatePullback β y.val (-ez a)‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun y _ => (hF y).2.1
    have hR := isolate_residual_nonneg b l v Y ω β
    rw [hstar, hfree, isolate_dip_eq b l v Y ω β]
    nlinarith only [hsum, mul_nonneg (le_of_lt hδ) hR]
  · intro y hy hi
    let s : isolateSites b l v Y ω := ⟨y, hy, hi⟩
    rcases htranslate s with ⟨hdiff, hmass, hbond⟩
    rw [hdiff, hmass, hbond]
    exact (hF s).2.2

end HubbardTexture
