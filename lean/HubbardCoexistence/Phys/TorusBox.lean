-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
public import HubbardCoexistence.Phys.Localize
import Mathlib

/-! # From the torus to an open cube with one vacancy (Section 6.3) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

namespace TorusBox

open Localize

/-! ### Relabelling the sites of the projected model -/

section Relabel

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-- Transport of a projected configuration along a relabelling of the sites. -/
def pushConf (e : V ≃ V') : TJConf V ≃ TJConf V' := e.arrowCongr (Equiv.refl _)

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
lemma pushConf_apply (e : V ≃ V') (η : TJConf V) (x : V) : pushConf e η (e x) = η x := by
  simp [pushConf]

omit [Fintype V] [Fintype V'] in
lemma pushConf_swapAt (e : V ≃ V') (x y : V) (η : TJConf V) :
    swapAt (e x) (e y) (pushConf e η) = pushConf e (swapAt x y η) := by
  funext v'
  obtain ⟨v, rfl⟩ := e.surjective v'
  rw [pushConf_apply]
  change pushConf e η (Equiv.swap (e x) (e y) (e v)) = η (Equiv.swap x y v)
  rw [← e.injective.map_swap, pushConf_apply]

omit [DecidableEq V] [DecidableEq V'] in
lemma holes_pushConf (e : V ≃ V') (η : TJConf V) :
    holes (pushConf e η) = (holes η).map e.toEmbedding := by
  ext v'
  obtain ⟨v, rfl⟩ := e.surjective v'
  rw [show e v = e.toEmbedding v from rfl, Finset.mem_map']
  simp [holes, pushConf_apply]

lemma holeSign_pushConf (e : V ≃ V') (s : SignRule V') (x y : V) (η : TJConf V) :
    holeSign s (e x) (e y) (pushConf e η) = holeSign (comapSign e s) x y η := by
  unfold holeSign
  rw [holes_pushConf, show e x = e.toEmbedding x from rfl, ← Finset.map_erase, Finset.prod_map]
  rfl

/-- Relabelling the sites does not change the projected bottoms. -/
theorem eTJ_congr (e : V ≃ V') (G : SimpleGraph V) [DecidableRel G.Adj] (G' : SimpleGraph V')
    [DecidableRel G'.Adj] (h : ∀ x y, G.Adj x y ↔ G'.Adj (e x) (e y)) (J : ℝ) (m : ℕ) :
    eTJ G J m = eTJ G' J m := by
  unfold eTJ
  rw [bot_tjMat_sign (stdSign V) (comapSign e (stdSign V'))]
  refine bot_congr (pushConf e) (fun _ => 1) (fun _ => one_mul 1) (fun η => ?_) fun η' η _ _ => ?_
  · rw [holes_pushConf, Finset.card_map]
  · rw [one_mul, one_mul]
    unfold tjMat
    congr 1
    · unfold tjHopMat
      rw [← e.sum_comp]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [← h x y, pushConf_apply, pushConf_swapAt, holeSign_pushConf,
        (pushConf e).injective.eq_iff]
    · unfold exchangeMat
      rw [← e.sum_comp]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold singletMat
      simp only [← h x y, pushConf_apply, pushConf_swapAt, (pushConf e).injective.eq_iff]

end Relabel

/-! ### The cube on the torus -/

section Cube

variable {d L : ℕ}

lemma cast_inj_of_lt {a b : ℤ} (ha : 0 ≤ a) (ha' : a < L) (hb : 0 ≤ b) (hb' : b < L)
    (h : (a : ZMod L) = b) : a = b := by
  have h1 := (ZMod.intCast_eq_intCast_iff a b L).mp h
  unfold Int.ModEq at h1
  rwa [Int.emod_eq_of_lt ha ha', Int.emod_eq_of_lt hb hb'] at h1

lemma mem_latBox_zero {m : ℕ} {v : Fin d → ℤ} :
    v ∈ latBox (0 : Fin d → ℤ) (fun _ => m) ↔ ∀ j, 0 ≤ v j ∧ v j < m := by
  simp [latBox, Fintype.mem_piFinset]

/-- The point of the torus with coordinates `v`, counted from the corner of the enlarged cube. -/
def cubePt (z : Site d L) (v : Fin d → ℤ) : Site d L := fun j => z j + (v j : ZMod L) - 1

lemma cubePt_mem {m : ℕ} (hm : 2 ≤ m) (z : Site d L) {v : Fin d → ℤ}
    (hv : v ∈ latBox (0 : Fin d → ℤ) (fun _ => m)) : cubePt z v ∈ wideBox (m - 2) z := by
  rw [mem_latBox_zero] at hv
  unfold wideBox
  rw [Fintype.mem_piFinset]
  intro j
  obtain ⟨h0, h1⟩ := hv j
  refine Finset.mem_image.mpr ⟨(v j).toNat, Finset.mem_range.mpr (by omega), ?_⟩
  have h2 : (((v j).toNat : ℤ) : ZMod L) = (v j : ZMod L) := by rw [Int.toNat_of_nonneg h0]
  rw [Int.cast_natCast] at h2
  simp only [cubePt, h2]

lemma exists_cubePt {m : ℕ} (hm : 2 ≤ m) (z : Site d L) {x : Site d L}
    (hx : x ∈ wideBox (m - 2) z) :
    ∃ v ∈ latBox (0 : Fin d → ℤ) (fun _ => m), cubePt z v = x := by
  unfold wideBox at hx
  rw [Fintype.mem_piFinset] at hx
  choose k hk he using fun j => Finset.mem_image.mp (hx j)
  refine ⟨fun j => (k j : ℤ), mem_latBox_zero.mpr fun j => ?_, ?_⟩
  · have := Finset.mem_range.mp (hk j)
    omega
  · funext j
    rw [← he j]
    simp [cubePt]

/-- Steps inside the cube are the same on the torus and on the infinite lattice. -/
lemma cubePt_step {m : ℕ} (hmL : m + 2 ≤ L) (z : Site d L) {v w : Fin d → ℤ}
    (hv : v ∈ latBox (0 : Fin d → ℤ) (fun _ => m)) (hw : w ∈ latBox (0 : Fin d → ℤ) (fun _ => m))
    (i : Fin d) : cubePt z w = cubePt z v + Pi.single i 1 ↔ w = v + Pi.single i 1 := by
  rw [mem_latBox_zero] at hv hw
  constructor
  · intro h
    funext j
    have h1 := congrFun h j
    have h2 : ((w j : ℤ) : ZMod L) = ((v j + (Pi.single i 1 : Fin d → ℤ) j : ℤ) : ZMod L) := by
      simp only [cubePt, Pi.add_apply] at h1
      by_cases hji : j = i
      · subst hji
        simp only [Pi.single_eq_same] at h1 ⊢
        push_cast
        linear_combination h1
      · simp only [Pi.single_eq_of_ne hji] at h1 ⊢
        push_cast
        linear_combination h1
    have hs : 0 ≤ (Pi.single i 1 : Fin d → ℤ) j ∧ (Pi.single i 1 : Fin d → ℤ) j ≤ 1 := by
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    have hvj := hv j
    have hwj := hw j
    rw [Pi.add_apply]
    exact cast_inj_of_lt (by omega) (by omega) (by omega) (by omega) h2
  · rintro rfl
    funext j
    by_cases hji : j = i
    · subst hji
      simp only [cubePt, Pi.add_apply, Pi.single_eq_same]
      push_cast
      ring
    · simp [cubePt, Pi.single_eq_of_ne hji]

lemma cubePt_inj {m : ℕ} (hmL : m + 2 ≤ L) (z : Site d L) {v w : Fin d → ℤ}
    (hv : v ∈ latBox (0 : Fin d → ℤ) (fun _ => m)) (hw : w ∈ latBox (0 : Fin d → ℤ) (fun _ => m))
    (h : cubePt z v = cubePt z w) : v = w := by
  rw [mem_latBox_zero] at hv hw
  funext j
  have h1 := congrFun h j
  simp only [cubePt] at h1
  have hvj := hv j
  have hwj := hw j
  have h2 : ((v j : ℤ) : ZMod L) = (w j : ZMod L) := by linear_combination h1
  exact cast_inj_of_lt (by omega) (by omega) (by omega) (by omega) h2

variable [NeZero L]

/-- The open cube seen inside the torus. -/
def cubeEquiv {m : ℕ} (hm : 2 ≤ m) (hmL : m + 2 ≤ L) (z : Site d L) (p : Site d L → Prop)
    (hp : ∀ x, p x ↔ x ∈ wideBox (m - 2) z) :
    {v // v ∈ latBox (0 : Fin d → ℤ) (fun _ => m)} ≃ {x // p x} :=
  Equiv.ofBijective (fun v => ⟨cubePt z v.1, (hp _).mpr (cubePt_mem hm z v.2)⟩) <| by
    constructor
    · intro v w h
      exact Subtype.ext (cubePt_inj hmL z v.2 w.2 (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨v, hv, he⟩ := exists_cubePt hm z ((hp x).mp hx)
      exact ⟨⟨v, hv⟩, Subtype.ext he⟩

/-- The induced graph of the cube on the torus is the open cube of the infinite lattice. -/
theorem eTJ_cube {m : ℕ} (hm : 2 ≤ m) (hmL : m + 2 ≤ L) (z : Site d L) (p : Site d L → Prop)
    [DecidablePred p] (hp : ∀ x, p x ↔ x ∈ wideBox (m - 2) z) (J : ℝ) (h : ℕ) :
    eTJ (subGraph (torusGraph d L) p) J h =
      eTJ (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)) J h := by
  refine (eTJ_congr (cubeEquiv hm hmL z p hp) _ _ (fun v w => ?_) J h).symm
  change (∃ j : Fin d, w.1 = v.1 + Pi.single j 1 ∨ v.1 = w.1 + Pi.single j 1) ↔
    cubePt z v.1 ≠ cubePt z w.1 ∧ ∃ j : Fin d, cubePt z w.1 = cubePt z v.1 + Pi.single j 1 ∨
      cubePt z v.1 = cubePt z w.1 + Pi.single j 1
  simp only [cubePt_step hmL z v.2 w.2, cubePt_step hmL z w.2 v.2]
  refine ⟨fun hvw => ⟨fun he => ?_, hvw⟩, fun hvw => hvw.2⟩
  have he' := cubePt_inj hmL z v.2 w.2 he
  rw [he'] at hvw
  exact (latGraph d).loopless.irrefl w.1 hvw

lemma cutSize_cube_le {m : ℕ} (hm : 2 ≤ m) (z : Site d L) :
    (cutSize (torusGraph d L) (fun x => x ∈ wideBox (m - 2) z) : ℝ) ≤
      8 * d ^ 2 * (m : ℝ) ^ (d - 1) := by
  have h1 := cutSize_region_le (torus_degLe d L) (m - 2) {z}
  have h2 : region (m - 2) {z} = wideBox (m - 2) z := Finset.singleton_biUnion
  simp only [h2, Finset.card_singleton, one_mul, Nat.sub_add_cancel hm] at h1
  calc (cutSize (torusGraph d L) (fun x => x ∈ wideBox (m - 2) z) : ℝ)
      ≤ ((2 * (d * (2 * m ^ (d - 1)) * (2 * d)) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = 8 * d ^ 2 * (m : ℝ) ^ (d - 1) := by push_cast; ring

omit [NeZero L] in
lemma wideBox_mono {k m : ℕ} (h : k ≤ m) (z : Site d L) : wideBox k z ⊆ wideBox m z := by
  unfold wideBox
  exact Fintype.piFinset_subset _ _ fun j =>
    Finset.image_subset_image (Finset.range_subset_range.mpr (by omega))

/-- Some cube carries a vacancy at a cost of order `ell⁻²`. -/
lemma exists_cube_localized {ell : ℕ} (h1 : 1 ≤ ell) (hL : 2 * ell < L) (J : ℝ) :
    ∃ z : Site d L,
      (∃ η : TJConf (Site d L), (holes η).card = 1 ∧ ∀ x ∈ holes η, x ∈ coreBox (2 * ell) z) ∧
      bot (tjMat (stdSign _) (torusGraph d L) J)
          (fun η => (holes η).card = 1 ∧ ∀ x ∈ holes η, x ∈ coreBox (2 * ell) z) ≤
        eTJ (torusGraph d L) J 1 + 18 * d / (ell : ℝ) ^ 2 := by
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_torus_multipliers d h1 hL
  obtain ⟨T, ⟨η, hη, hgη⟩, hloc⟩ := tj_localize (stdSign _) (torusGraph d L) (torus_degLe d L) J 1
    (by rw [card_site]; exact Nat.one_le_pow _ _ (NeZero.pos L)) g hg1 (by positivity) hg2
    (fun T x => ∃ z ∈ T, x ∈ coreBox (2 * ell) z) hg4
  have hT : T.card ≤ 1 := hη ▸ hg3 T (holes η) hgη
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (holes η).card)
  obtain ⟨z, hz, -⟩ := hg4 T (holes η) hgη x hx
  have hTz : ∀ x, (∃ z' ∈ T, x ∈ coreBox (2 * ell) z') ↔ x ∈ coreBox (2 * ell) z := by
    refine fun x => ⟨fun ⟨z', hz', h⟩ => ?_, fun h => ⟨z, hz, h⟩⟩
    rwa [Finset.card_le_one.mp hT z hz z' hz']
  simp only [hTz] at hloc
  refine ⟨z, ⟨η, hη, fun x hx => (hTz x).mp (hg4 T (holes η) hgη x hx)⟩, hloc.trans (le_of_eq ?_)⟩
  unfold eTJ
  push_cast
  ring

/-- Cutting the localized vacancy out of the torus. -/
lemma openExcess_le {ell m : ℕ} (h1 : 1 ≤ ell) (hm : 2 * ell + 2 ≤ m) (hmL : m + 2 ≤ L) {J : ℝ}
    (hJ : 0 ≤ J) :
    openExcess (latBox (0 : Fin d → ℤ) fun _ => m) J - 18 * d / (ell : ℝ) ^ 2 -
        J * (8 * d ^ 2 * (m : ℝ) ^ (d - 1)) ≤
      eTJ (torusGraph d L) J 1 - eTJ (torusGraph d L) J 0 + 2 * d := by
  obtain ⟨z, hne, hloc⟩ := exists_cube_localized (d := d) h1 (by omega : 2 * ell < L) J
  have hsub : wideBox (2 * ell) z ⊆ wideBox (m - 2) z := wideBox_mono (by omega) z
  have hcore : ∀ x, x ∈ coreBox (2 * ell) z → x ∈ wideBox (m - 2) z :=
    fun x hx => hsub (coreBox_subset_wideBox _ _ hx)
  have a1 := tj_cut (torusGraph d L) (fun x => x ∈ wideBox (m - 2) z) J hJ 1
    (fun x => x ∈ coreBox (2 * ell) z)
    (fun x y hx hxy => ⟨hcore x hx, hsub (wideBox_of_adj hx hxy)⟩) hne
  have a2 := tj_split_lower (torusGraph d L) (fun x => x ∈ wideBox (m - 2) z) J 1
    (fun x => x ∈ coreBox (2 * ell) z) hcore hne
  have a3 := tj_split_upper (torusGraph d L) (fun x => x ∈ wideBox (m - 2) z) J hJ 0 0
    (Nat.zero_le _) (Nat.zero_le _)
  have a4 := mul_le_mul_of_nonneg_left (cutSize_cube_le (by omega : 2 ≤ m) z) hJ
  rw [eTJ_cube (by omega) hmL z _ fun _ => Iff.rfl] at a2 a3
  rw [Nat.add_zero] at a3
  unfold openExcess
  linarith

end Cube

/-- Half of the side still controls the localization error. -/
lemma half_side_err {d m : ℕ} (hm : 4 ≤ m) :
    18 * (d : ℝ) / (((m - 2) / 2 : ℕ) : ℝ) ^ 2 ≤ 1152 * d / (m : ℝ) ^ 2 := by
  have h1 : (m : ℝ) ≤ 8 * (((m - 2) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m ≤ 8 * ((m - 2) / 2))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2 : (0 : ℝ) < (((m - 2) / 2 : ℕ) : ℝ) := by linarith
  have h3 : (m : ℝ) ^ 2 ≤ 64 * (((m - 2) / 2 : ℕ) : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

end TorusBox

open TorusBox in
/-- Localizing the vacancy in a cube of side `m`. -/
theorem one_hole_torus_box (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (J : ℝ) (m : ℕ), 3 ≤ L → Even L → 0 ≤ J → 4 ≤ m → m + 2 ≤ L →
      openExcess (latBox (0 : Fin d → ℤ) fun _ => m) J - C / (m : ℝ) ^ 2 -
          C * J * (m : ℝ) ^ (d - 1) ≤
        eTJ (torusGraph d L) J 1 - eTJ (torusGraph d L) J 0 + 2 * d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨1152 * d + 8 * d ^ 2, by positivity, ?_⟩
  intro L _ J m _ _ hJ hm hmL
  have key := openExcess_le (d := d) (L := L) (ell := (m - 2) / 2) (m := m) (by omega) (by omega)
    hmL hJ
  have h1 := half_side_err (d := d) hm
  have h2 : 1152 * (d : ℝ) / (m : ℝ) ^ 2 ≤ (1152 * d + 8 * d ^ 2) / (m : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h3 : J * (8 * d ^ 2 * (m : ℝ) ^ (d - 1)) ≤
      (1152 * d + 8 * d ^ 2) * J * (m : ℝ) ^ (d - 1) := by
    have : (0 : ℝ) ≤ 1152 * d * (J * (m : ℝ) ^ (d - 1)) := by positivity
    linarith
  linarith

end HubbardCoexistence.Phys
