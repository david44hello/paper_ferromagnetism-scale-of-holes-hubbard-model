-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.CubeTrial.Polarized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polarized states with one or two vacancies on a finite graph

A polarized configuration is determined by its set of vacancies. One vacancy carries an arbitrary real
amplitude. Two vacancies carry the antisymmetrized product of two orthonormal amplitudes times the sign of
the two sites. The vacancy sign then disappears from the hopping form, which becomes the free one-body form.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.BallTrial

open scoped BigOperators InnerProductSpace

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### Polarized configurations -/

/-- All spins up, vacancies exactly on `A`. -/
def upConf (A : Finset W) : TJConf W := fun x => if x ∈ A then none else some 0

theorem holes_upConf (A : Finset W) : holes (upConf A) = A := by
  ext x
  by_cases hx : x ∈ A <;> simp [holes, upConf, hx]

omit [Fintype W] in
theorem upConf_eq_none {A : Finset W} {x : W} : upConf A x = none ↔ x ∈ A := by
  by_cases hx : x ∈ A <;> simp [upConf, hx]

theorem upConf_injective : Function.Injective (upConf : Finset W → TJConf W) := fun A B h => by
  rw [← holes_upConf A, h, holes_upConf]

/-- The polarized state with amplitude `F A` on the vacancy set `A`. -/
def upState (F : Finset W → ℝ) (η : TJConf W) : ℝ := if η = upConf (holes η) then F (holes η) else 0

theorem upState_upConf (F : Finset W → ℝ) (A : Finset W) : upState F (upConf A) = F A := by
  unfold upState
  rw [holes_upConf, ite_eq_left rfl]

theorem upState_eq_zero (F : Finset W → ℝ) {η : TJConf W} (h : η ≠ upConf (holes η)) :
    upState F η = 0 := ite_eq_right h

omit [Fintype W] in
theorem swapAt_upConf {A : Finset W} {x y : W} (hx : x ∈ A) (hy : y ∉ A) :
    swapAt x y (upConf A) = upConf (insert y (A.erase x)) := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  funext z
  unfold swapAt upConf
  rw [Function.comp_apply]
  by_cases hzx : z = x
  · subst hzx
    simp [hy, hxy]
  · by_cases hzy : z = y
    · subst hzy
      simp [hx]
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      simp [hzx, hzy]

/-- Sums of functions carried by polarized configurations. -/
theorem sum_upConf (g : TJConf W → ℝ) (hg : ∀ η, η ≠ upConf (holes η) → g η = 0) :
    ∑ η, g η = ∑ A, g (upConf A) := by
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (g := upConf) upConf_injective.injOn]
  refine (Finset.sum_subset (Finset.subset_univ _) fun η _ hη => hg η fun h => hη ?_).symm
  rw [h]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem nsq_upState (F : Finset W → ℝ) : nsq (upState F) = ∑ A, F A ^ 2 := by
  unfold nsq
  rw [sum_upConf _ fun η hη => by rw [upState_eq_zero F hη]; simp]
  exact Finset.sum_congr rfl fun A _ => by rw [upState_upConf, Real.norm_eq_abs, sq_abs]

/-- The hopping form of a polarized state as a sum over vacancy moves. -/
theorem qf_hop_upState (s : SignRule W) (G : SimpleGraph W) [DecidableRel G.Adj] (F : Finset W → ℝ) :
    qf (tjHopMat s G) (upState F) = -∑ A, ∑ x, ∑ y,
      if G.Adj x y ∧ x ∈ A ∧ y ∉ A then
        (∏ z ∈ A.erase x, s.sgn z x * s.sgn z y) * (F (insert y (A.erase x)) * F A) else 0 := by
  rw [CubeTrial.qf_tjHopMat_eq, sum_upConf]
  · congr 1
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => ?_
    by_cases hc : G.Adj x y ∧ x ∈ A ∧ y ∉ A
    · rw [ite_eq_left hc, ite_eq_left
        ⟨hc.1, upConf_eq_none.mpr hc.2.1, fun h => hc.2.2 (upConf_eq_none.mp h)⟩,
        swapAt_upConf hc.2.1 hc.2.2, upState_upConf, upState_upConf]
      unfold holeSign
      rw [holes_upConf]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    · rw [ite_eq_right hc, ite_eq_right fun h =>
        hc ⟨h.1, upConf_eq_none.mp h.2.1, fun hy => h.2.2 (upConf_eq_none.mpr hy)⟩]
  · intro η hη
    rw [upState_eq_zero F hη]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rw [inner_zero_right, mul_zero, ite_self]

omit [Fintype W] in
theorem swapAt_upConf_self {A : Finset W} {x y : W} (hx : x ∉ A) (hy : y ∉ A) :
    swapAt x y (upConf A) = upConf A := by
  funext z
  unfold swapAt upConf
  rw [Function.comp_apply]
  by_cases hzx : z = x
  · subst hzx; simp [hx, hy]
  · by_cases hzy : z = y
    · subst hzy; simp [hx, hy]
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

/-- A polarized state has no singlets. -/
theorem qf_exchange_upState (G : SimpleGraph W) [DecidableRel G.Adj] (F : Finset W → ℝ) :
    qf (exchangeMat G) (upState F) = 0 := by
  unfold qf
  refine Finset.sum_eq_zero fun η' _ => Finset.sum_eq_zero fun η _ => ?_
  by_cases hη : η = upConf (holes η)
  · have hz : exchangeMat G η' η = 0 := by
      unfold exchangeMat
      rw [Finset.sum_eq_zero, mul_zero]
      intro x _
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : η x ≠ none ∧ η y ≠ none
      · have hs : swapAt x y η = η := by
          rw [hη] at h1 ⊢
          exact swapAt_upConf_self (fun h => h1.1 (upConf_eq_none.mpr h))
            fun h => h1.2 (upConf_eq_none.mpr h)
        simp [singletMat, hs]
      · unfold singletMat
        rw [ite_eq_right h1, ite_self]
    rw [hz, zero_mul]
  · rw [upState_eq_zero F hη, inner_zero_right, mul_zero]

theorem qf_tjMat_upState (s : SignRule W) (G : SimpleGraph W) [DecidableRel G.Adj] (J : ℝ)
    (F : Finset W → ℝ) : qf (tjMat s G J) (upState F) = qf (tjHopMat s G) (upState F) := by
  unfold tjMat
  rw [qf_sub_mat, qf_mul_mat, qf_exchange_upState, mul_zero, sub_zero]

theorem suppOn_upState {m : ℕ} {F : Finset W → ℝ} (hF : ∀ A, A.card ≠ m → F A = 0) :
    SuppOn (fun η : TJConf W => (holes η).card = m) (upState F) := fun η hη => by
  unfold upState
  rw [hF _ hη, ite_self]

/-- A normalized polarized state with `m` vacancies bounds the energy at `m` vacancies. -/
theorem eTJ_le_upState (G : SimpleGraph W) [DecidableRel G.Adj] (J : ℝ) {m : ℕ} {F : Finset W → ℝ}
    (hF : ∀ A, A.card ≠ m → F A = 0) (hn : ∑ A, F A ^ 2 = 1) :
    m ≤ Fintype.card W ∧ eTJ G J m ≤ qf (tjHopMat (stdSign W) G) (upState F) := by
  constructor
  · by_contra hlt
    have h0 : ∑ A, F A ^ 2 = 0 := Finset.sum_eq_zero fun A _ => by
      rw [hF A fun h => hlt (h ▸ Finset.card_le_univ A)]
      norm_num
    rw [h0] at hn
    exact zero_ne_one hn
  · have h := bot_mul_nsq_le_real (tjMat (stdSign W) G J) _ (suppOn_upState hF)
    rwa [nsq_upState, hn, mul_one, qf_tjMat_upState] at h

/-! ### One vacancy -/

section One

/-- One vacancy with amplitude `u`. -/
def oneAmp (u : W → ℝ) (A : Finset W) : ℝ := if A.card = 1 then ∑ x ∈ A, u x else 0

omit [Fintype W] [DecidableEq W] in
theorem oneAmp_singleton (u : W → ℝ) (x : W) : oneAmp u {x} = u x := by simp [oneAmp]

theorem sum_card_one (g : Finset W → ℝ) (hg : ∀ A, A.card ≠ 1 → g A = 0) :
    ∑ A, g A = ∑ x, g {x} := by
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (g := fun x : W => ({x} : Finset W))
    Finset.singleton_injective.injOn]
  refine (Finset.sum_subset (Finset.subset_univ _) fun A _ hA => hg A fun h => hA ?_).symm
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- Energy of one vacancy with normalized amplitude `u` in a polarized background. -/
theorem eTJ_one_le (G : SimpleGraph W) [DecidableRel G.Adj] (J : ℝ) (u : W → ℝ)
    (hu : ∑ x, u x ^ 2 = 1) :
    1 ≤ Fintype.card W ∧ eTJ G J 1 ≤ -∑ x, ∑ y, if G.Adj x y then u x * u y else 0 := by
  have hF : ∀ A : Finset W, A.card ≠ 1 → oneAmp u A = 0 := fun A hA => ite_eq_right hA
  have hn : ∑ A, oneAmp u A ^ 2 = 1 := by
    rw [sum_card_one _ fun A hA => by rw [hF A hA]; norm_num, ← hu]
    exact Finset.sum_congr rfl fun x _ => by rw [oneAmp_singleton]
  obtain ⟨h1, h2⟩ := eTJ_le_upState G J hF hn
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [qf_hop_upState, sum_card_one]
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases ha : G.Adj x y
      · have hyx : y ≠ x := (G.ne_of_adj ha).symm
        rw [ite_eq_left ha, ite_eq_left ⟨ha, Finset.mem_singleton_self x,
          fun h => hyx (Finset.mem_singleton.mp h)⟩]
        have he : ({x} : Finset W).erase x = ∅ := by simp
        rw [he, Finset.prod_empty, insert_empty_eq, oneAmp_singleton, oneAmp_singleton]
        ring
      · rw [ite_eq_right ha, ite_eq_right fun h => ha h.1]
    · intro z _ hz
      exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hz (Finset.mem_singleton.mp h.2.1)
    · intro h; exact absurd (Finset.mem_univ x) h
  · intro A hA
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rw [hF A hA, mul_zero, mul_zero, ite_self]

end One

/-! ### Two vacancies -/

section Two

/-- Antisymmetrized product. -/
def slater (u₁ u₂ : W → ℝ) (x z : W) : ℝ := u₁ x * u₂ z - u₁ z * u₂ x

omit [Fintype W] [DecidableEq W] in
theorem slater_self (u₁ u₂ : W → ℝ) (x : W) : slater u₁ u₂ x x = 0 := by unfold slater; ring

omit [DecidableEq W] in
/-- Partial overlap of two rows of the antisymmetrized product of orthonormal functions. -/
theorem sum_slater_mul {u₁ u₂ : W → ℝ} (h₁ : ∑ x, u₁ x ^ 2 = 1) (h₂ : ∑ x, u₂ x ^ 2 = 1)
    (h₁₂ : ∑ x, u₁ x * u₂ x = 0) (x y : W) :
    ∑ z, slater u₁ u₂ y z * slater u₁ u₂ x z = u₁ x * u₁ y + u₂ x * u₂ y := by
  have h : ∀ z, slater u₁ u₂ y z * slater u₁ u₂ x z =
      u₁ x * u₁ y * u₂ z ^ 2 + u₂ x * u₂ y * u₁ z ^ 2 -
        (u₁ y * u₂ x + u₂ y * u₁ x) * (u₁ z * u₂ z) := fun z => by unfold slater; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h₁, h₂, h₁₂]
  ring

/-- Two vacancies: the antisymmetrized product times the sign of the two sites. -/
def twoAmp (s : SignRule W) (u₁ u₂ : W → ℝ) (A : Finset W) : ℝ :=
  if A.card = 2 then ∑ x ∈ A, ∑ z ∈ A.erase x, s.sgn x z * (u₁ x * u₂ z) else 0

omit [Fintype W] in
theorem twoAmp_pair (s : SignRule W) (u₁ u₂ : W → ℝ) {x z : W} (hxz : x ≠ z) :
    twoAmp s u₁ u₂ {x, z} = s.sgn x z * slater u₁ u₂ x z := by
  have e1 : ({x, z} : Finset W).erase x = {z} := by
    ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨h ▸ hxz.symm, Or.inr h⟩⟩
  have e2 : ({x, z} : Finset W).erase z = {x} := by
    ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.2.resolve_right h.1, fun h => ⟨h ▸ hxz, Or.inl h⟩⟩
  unfold twoAmp
  rw [ite_eq_left (Finset.card_pair hxz), Finset.sum_pair hxz, e1, e2, Finset.sum_singleton,
    Finset.sum_singleton, s.anti x z hxz]
  unfold slater
  ring

/-- Sums over a two-element set with a chosen element. -/
theorem sum_card_two (g : Finset W → W → ℝ) (hg : ∀ A x, A.card ≠ 2 ∨ x ∉ A → g A x = 0) :
    ∑ A, ∑ x, g A x = ∑ x, ∑ z, if x ≠ z then g {x, z} x else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hinj : Set.InjOn (fun z : W => ({x, z} : Finset W))
      (Finset.univ.filter fun z : W => x ≠ z : Finset W) := by
    intro z hz w hw h
    have hz' : x ≠ z := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
    have hm : z ∈ ({x, w} : Finset W) := by
      rw [← show ({x, z} : Finset W) = {x, w} from h]
      simp
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left hz'.symm
  rw [← Finset.sum_filter, ← Finset.sum_image (f := fun A => g A x) hinj]
  refine (Finset.sum_subset (Finset.subset_univ _) fun A _ hA => hg A x ?_).symm
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  have h1 : (A.erase x).card = 1 := by rw [Finset.card_erase_of_mem hc.2, hc.1]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have hzm : z ∈ A.erase x := hz ▸ Finset.mem_singleton_self z
  refine hA (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.ne_of_mem_erase hzm).symm⟩, ?_⟩)
  rw [← hz, Finset.insert_erase hc.2]

theorem sum_twoAmp_sq (s : SignRule W) {u₁ u₂ : W → ℝ} (h₁ : ∑ x, u₁ x ^ 2 = 1)
    (h₂ : ∑ x, u₂ x ^ 2 = 1) (h₁₂ : ∑ x, u₁ x * u₂ x = 0) : ∑ A, twoAmp s u₁ u₂ A ^ 2 = 1 := by
  have hF : ∀ A : Finset W, A.card ≠ 2 → twoAmp s u₁ u₂ A = 0 := fun A hA => ite_eq_right hA
  have hd : ∑ A, ∑ x, (if x ∈ A then twoAmp s u₁ u₂ A ^ 2 else 0) =
      2 * ∑ A, twoAmp s u₁ u₂ A ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    by_cases hA : A.card = 2
    · rw [hA]; norm_num
    · rw [hF A hA]; ring
  have hs : ∑ A, ∑ x, (if x ∈ A then twoAmp s u₁ u₂ A ^ 2 else 0) = 2 := by
    rw [sum_card_two _ fun A x h => ?_]
    · have : ∀ x, (∑ z, if x ≠ z then
          (if x ∈ ({x, z} : Finset W) then twoAmp s u₁ u₂ {x, z} ^ 2 else 0) else 0) =
          u₁ x ^ 2 + u₂ x ^ 2 := by
        intro x
        rw [sq (u₁ x), sq (u₂ x), ← sum_slater_mul h₁ h₂ h₁₂ x x]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hxz : x = z
        · subst hxz
          rw [ite_eq_right fun h => h rfl, slater_self, mul_zero]
        · rw [ite_eq_left hxz, ite_eq_left (by simp), twoAmp_pair s u₁ u₂ hxz]
          linear_combination (slater u₁ u₂ x z * slater u₁ u₂ x z) * s.sq_one x z
      rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib, h₁, h₂]
      norm_num
    · rcases h with h | h
      · rw [hF A h]; simp
      · rw [ite_eq_right h]
  linarith

/-- Energy of two vacancies in the antisymmetrized product of two orthonormal amplitudes. -/
theorem eTJ_two_le (G : SimpleGraph W) [DecidableRel G.Adj] (J : ℝ) {u₁ u₂ : W → ℝ}
    (h₁ : ∑ x, u₁ x ^ 2 = 1) (h₂ : ∑ x, u₂ x ^ 2 = 1) (h₁₂ : ∑ x, u₁ x * u₂ x = 0) :
    2 ≤ Fintype.card W ∧ eTJ G J 2 ≤ -(∑ x, ∑ y, if G.Adj x y then u₁ x * u₁ y else 0) -
      ∑ x, ∑ y, if G.Adj x y then u₂ x * u₂ y else 0 := by
  set s := stdSign W
  have hF : ∀ A : Finset W, A.card ≠ 2 → twoAmp s u₁ u₂ A = 0 := fun A hA => ite_eq_right hA
  obtain ⟨hc, hq⟩ := eTJ_le_upState G J hF (sum_twoAmp_sq s h₁ h₂ h₁₂)
  refine ⟨hc, hq.trans (le_of_eq ?_)⟩
  rw [qf_hop_upState, sum_card_two]
  · rw [← neg_add', ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    calc _ = ∑ z, ∑ y, if G.Adj x y then slater u₁ u₂ y z * slater u₁ u₂ x z else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hxz : x = z
          · subst hxz
            rw [ite_eq_right fun h => h rfl]
            exact (Finset.sum_eq_zero fun y _ => by rw [slater_self, mul_zero, ite_self]).symm
          · rw [ite_eq_left hxz]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases ha : G.Adj x y
            · rw [ite_eq_left ha]
              by_cases hyz : y = z
              · subst hyz
                rw [ite_eq_right fun h => h.2.2 (by simp), slater_self, zero_mul]
              · have hyx : y ≠ x := (G.ne_of_adj ha).symm
                have he : ({x, z} : Finset W).erase x = {z} := by
                  rw [Finset.erase_insert (by simpa using hxz)]
                rw [ite_eq_left ⟨ha, by simp, by simp [hyx, hyz]⟩, he, Finset.prod_singleton,
                  twoAmp_pair s u₁ u₂ hxz, twoAmp_pair s u₁ u₂ hyz, s.anti z x (Ne.symm hxz),
                  s.anti z y (Ne.symm hyz)]
                linear_combination (slater u₁ u₂ y z * slater u₁ u₂ x z) *
                  (s.sgn z y * s.sgn z y * s.sq_one z x + s.sq_one z y)
            · rw [ite_eq_right ha, ite_eq_right fun h => ha h.1]
      _ = ∑ y, ∑ z, if G.Adj x y then slater u₁ u₂ y z * slater u₁ u₂ x z else 0 := Finset.sum_comm
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs
          · exact sum_slater_mul h₁ h₂ h₁₂ x y
          · simp
  · intro A x h
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases h with h | h
    · rw [hF A h, mul_zero, mul_zero, ite_self]
    · exact ite_eq_right fun hc => h hc.2.1

end Two

end HubbardCoexistence.Phys.BallTrial
