-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Singlet
public import HubbardCoexistence.Phys.PinnedHubbard.Trial
import Mathlib

/-!
# The droplet ensemble of a pinned ground vector on a finite graph
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Compare Tensor

section Lift

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X] (e : W ⊕ X ≃ V) {g : TJConf W → ℝ} (hg : ∀ η, g η * g η = 1)
  (u : TJConf W → EuclideanSpace ℝ (Reg X))

lemma sum_norm_cpx (v : EuclideanSpace ℝ (Reg X)) : ∑ T, ‖cpx v T‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← inner_cpx]
  exact Finset.sum_congr rfl fun T _ => (real_inner_self_eq_norm_sq _).symm

include hg in
/-- Diagonal sums over a lifted ensemble. -/
lemma sum_lift (w : Conf V → ℝ) (w' : TJConf W → ℝ)
    (h : ∀ η T, w (joinS (orb e) (emb η) T) = w' η) :
    ∑ S, w S * ‖lift e g u S‖ ^ 2 = ∑ η, w' η * ‖u η‖ ^ 2 := by
  rw [sum_proj e]
  · refine Finset.sum_congr rfl fun η _ => ?_
    rw [← sum_norm_cpx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [h, lift_emb, norm_gauge (hg η)]
  · intro S T hS
    rw [lift_off e g u T hS]; simp

include hg in
lemma nsq_lift : nsq (lift e g u) = nsq u := by
  simpa [nsq] using sum_lift e hg u (fun _ => 1) (fun _ => 1) fun _ _ => rfl

lemma cpx_smul (a : ℝ) (v : EuclideanSpace ℝ (Reg X)) (T : Conf X) : cpx (a • v) T = a • cpx v T := by
  apply Complex.ext <;> simp [cpx]

lemma lift_smul (a : ℝ) : lift e g (fun η => a • u η) = fun S => a • lift e g u S := by
  funext S
  unfold lift push
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · beta_reduce
    rw [cpx_smul, smul_comm]
  · rw [smul_zero]

lemma vac_emb (η : TJConf W) (x : W) : Vac x (emb η) ↔ η x = none := by
  unfold Vac
  rw [Phys.mem_emb, Phys.mem_emb]
  cases h : η x with
  | none => simp
  | some σ =>
    have := (by decide : ∀ σ : Fin 2, σ = 0 ∨ σ = 1) σ
    rcases this with rfl | rfl <;> simp

lemma occ_joinS (S : Conf W) (T : Conf X) (w : W) : occ (e (Sum.inl w)) (joinS (orb e) S T) = occ w S := by
  unfold occ
  refine Finset.sum_congr rfl fun σ _ => if_congr ?_ rfl rfl
  rw [orb_inl, inl_mem_joinS]

include hg in
lemma sum_vac_lift (x : W) :
    ∑ S, (if Vac (e (Sum.inl x)) S then 1 else 0) * ‖lift e g u S‖ ^ 2 = vacProb x u := by
  rw [sum_lift e hg u _ (fun η => if η x = none then 1 else 0) fun η T =>
    if_congr ((vac_joinS e _ _ _).trans (vac_emb η x)) rfl rfl]
  unfold vacProb
  exact Finset.sum_congr rfl fun η _ => by split_ifs <;> simp

include hg in
lemma sum_occ_lift (x : W) :
    ∑ S, (1 - occ (e (Sum.inl x)) S) * ‖lift e g u S‖ ^ 2 = vacProb x u := by
  rw [sum_lift e hg u _ (fun η => if η x = none then 1 else 0) fun η T => by
    rw [occ_joinS, occ_emb]; split_ifs <;> norm_num]
  unfold vacProb
  exact Finset.sum_congr rfl fun η _ => by split_ifs <;> simp

variable {u} (hu : SuppOn (fun η => (holes η).card = 1) u)

include hu in
lemma lift_two_defects {S : Conf V} (h : 2 ≤ dp (InW e) S) : lift e g u S = 0 := by
  obtain ⟨S₁, T, rfl⟩ := exists_joinS (orb e) S
  rw [dp_joinS] at h
  by_cases hS : S₁ ∈ Set.range (emb (V := W))
  · obtain ⟨η, rfl⟩ := hS
    rw [defects_emb] at h
    rw [lift_emb, hu η (by omega)]
    have : cpx (0 : EuclideanSpace ℝ (Reg X)) T = 0 := by apply Complex.ext <;> simp [cpx]
    rw [this, smul_zero]
  · exact lift_off e g u T hS

include hu in
lemma sum_vacProb : ∑ x, vacProb x u = nsq u := by
  unfold vacProb nsq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : (holes η).card = 1
  · rw [← Finset.sum_filter, Finset.sum_const]
    change (holes η).card • _ = _
    rw [h, one_smul]
  · rw [hu η h]; simp

lemma vacProb_nonneg (x : W) : 0 ≤ vacProb x u :=
  Finset.sum_nonneg fun η _ => by split_ifs <;> positivity

end Lift

/-! ### The pin and the defects -/

section Pin

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Prop} [DecidablePred p] {D : Finset V}
  (hD : ∀ x ∈ D, p x)

omit [Fintype V] in
lemma abs_one_sub_occ (x : V) (S : Conf V) : |1 - occ x S| ≤ if IsDefect S x then 1 else 0 := by
  rw [occ_eq]
  unfold IsDefect
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1] <;> norm_num

include hD in
lemma sum_defect_le (S : Conf V) : ∑ x ∈ D, (if IsDefect S x then (1 : ℝ) else 0) ≤ dp p S := by
  rw [Finset.sum_boole]
  unfold dp
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD x h1, h2⟩

include hD in
lemma abs_deficit_le (S : Conf V) : |∑ x ∈ D, (1 - occ x S)| ≤ dp p S :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun x _ => abs_one_sub_occ x S).trans (sum_defect_le hD S))

include hD in
/-- The mass without a vacancy in the pinned set. -/
lemma zMass_le (φ : Conf V → ℂ) (hn : nsq φ = 1) :
    zMass p (fun x => x ∈ D) φ ≤ 1 - ∑ S, (∑ x ∈ D, (1 - occ x S)) * ‖φ S‖ ^ 2 + qMass p φ := by
  have h : ∑ S, (∑ x ∈ D, (1 - occ x S)) * ‖φ S‖ ^ 2 + zMass p (fun x => x ∈ D) φ ≤
      nsq φ + qMass p φ := by
    unfold zMass qMass nsq
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have h1 := le_of_abs_le (abs_deficit_le hD S)
    have h2 : ∑ x ∈ D, (1 - occ x S) + (if dp p S ≤ 1 ∧ NoPin (fun x => x ∈ D) S then 1 else 0) ≤
        1 + if 2 ≤ dp p S then (dp p S : ℝ) else 0 := by
      by_cases h3 : 2 ≤ dp p S
      · rw [ite_eq_left h3, ite_eq_right (by omega)]; linarith
      · rw [ite_eq_right h3]
        have h4 : (dp p S : ℝ) ≤ 1 := by exact_mod_cast (by omega : dp p S ≤ 1)
        by_cases h5 : NoPin (fun x => x ∈ D) S
        · rw [ite_eq_left ⟨by omega, h5⟩]
          have : ∑ x ∈ D, (1 - occ x S) ≤ 0 :=
            Finset.sum_nonpos fun x hx => by linarith [one_le_occ (h5 x hx)]
          linarith
        · rw [ite_eq_right fun h => h5 h.2]; linarith
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ‖φ S‖ ^ 2)
    linarith
  linarith

end Pin

lemma ensErr_mono {Δ : ℕ} {r U l κ K C n cs q z q' z' : ℝ} (hU : 0 < U) (hl : 0 ≤ l) (hK : 0 ≤ K)
    (hq : q ≤ q') (hz : z ≤ z') :
    ensErr Δ r U l κ K C n cs q z ≤ ensErr Δ r U l κ K C n cs q' z' := by
  unfold ensErr
  gcongr

section Main

variable {V W X : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X] (e : W ⊕ X ≃ V)

/-- Sites of the first part as sites of the whole lattice. -/
def inlEmb : W ↪ V := ⟨fun w => e (Sum.inl w), e.injective.comp Sum.inl_injective⟩

/-- What the main step provides. All errors are explicit. -/
structure DropletData (G₁ : SimpleGraph W) [DecidableRel G₁.Adj] (D : Finset W) (U Y er ε τ q : ℝ)
    (ψ : Fock (V × Fin 2)) (u : TJConf W → EuclideanSpace ℝ (Reg X)) : Prop where
  supp : SuppOn (fun η => (holes η).card = 1) u
  norm : nsq u = 1
  energy : qf (tjMat (stdSign W) G₁ (4 / U)) u ≤ Y + 4 * er
  vac : ∑ x, |expect (vacancyOp (e (Sum.inl x))) ψ - vacProb x u| ≤ q + 3 * τ
  net : ∑ x, |expect (deficitOp {e (Sum.inl x)}) ψ - vacProb x u| ≤ q + 3 * τ
  outside : ∑ x ∈ Dᶜ, vacProb x u ≤ ε + q + 3 * τ
  spin : |expect (totalSpinSq (D.map (inlEmb e))) ψ / (D.card : ℝ) ^ 2 -
    (1 / 4 - (∑ x ∈ D, ∑ y ∈ D, if x = y then 0 else singletIn x y (fun _ => True) u) /
      (D.card : ℝ) ^ 2)| ≤ 24 * τ + 1 / D.card

variable {G : SimpleGraph V} [DecidableRel G.Adj] {G₁ : SimpleGraph W} [DecidableRel G₁.Adj]
  {G₂ : SimpleGraph X} [DecidableRel G₂.Adj]

lemma norm_sub_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E} (ha : ‖a‖ = 1)
    (hb : b ≠ 0) : ‖a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ := by
  have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have h1 : b - ‖b‖⁻¹ • b = (1 - ‖b‖⁻¹) • b := by rw [sub_smul, one_smul]
  have h2 : ‖b - ‖b‖⁻¹ • b‖ = |‖b‖ - ‖a‖| := by
    rw [h1, norm_smul, Real.norm_eq_abs, ha]
    calc |1 - ‖b‖⁻¹| * ‖b‖ = |1 - ‖b‖⁻¹| * |‖b‖| := by rw [abs_of_nonneg (norm_nonneg b)]
      _ = |(1 - ‖b‖⁻¹) * ‖b‖| := (abs_mul _ _).symm
      _ = |‖b‖ - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hb']
  have h3 : ‖a - ‖b‖⁻¹ • b‖ ≤ ‖a - b‖ + ‖b - ‖b‖⁻¹ • b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h4 := abs_norm_sub_norm_le b a
  rw [norm_sub_rev] at h4
  linarith

/-- The pinned expectation in terms of the pinned matrix. -/
lemma pinned_min {s : SignRule (V × Fin 2)} {γ : Conf V → ℝ} (hγ : ∀ S, γ S * γ S = 1)
    (hhop : ∀ a b S, b ∈ S → a ∉ S → hopAmp s a b S =
      γ (hopTo a b S) * γ S * hopAmp (stdSign (V × Fin 2)) a b S) (U l : ℝ) (D : Finset V) {m : ℕ}
    {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ electronSector (V × Fin 2) m) (f : Conf V → ℝ) :
    groundEnergy (hubbardOp G U + ((-l : ℝ) : ℂ) • deficitOp D) (electronSector (V × Fin 2) m) *
        nsq (fun S => f S • (γ S • ψ S)) ≤
      enF s G U (fun S => -l * ∑ x ∈ D, (1 - occ x S)) (fun S => f S • (γ S • ψ S)) := by
  have e1 : (fun S => f S • (γ S • ψ S)) = fun S => γ S • (f S • ψ S) := by
    funext S; rw [smul_comm]
  have e2 : nsq (fun S => γ S • (f S • ψ S)) = nsq (fun S => f S • ψ S) := by
    unfold nsq
    exact Finset.sum_congr rfl fun S _ => by rw [norm_gauge (hγ S)]
  rw [e1, enF_gauge hγ hhop, e2, groundEnergy_pinned, ← qf_pinned]
  refine bot_mul_nsq_le _ _ fun S hS => ?_
  rw [hψ S hS, smul_zero]

set_option maxHeartbeats 1000000 in
/-- The droplet ensemble of a pinned ground vector. -/
theorem exists_droplet {Δ : ℕ} (hG : DegLe G Δ) (hG₁ : DegLe G₁ Δ) (hb₁ : Bipartite G₁)
    (h₁ : ∀ x y, G.Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y)
    (h₂ : ∀ x y, G.Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔ G₂.Adj x y) {U : ℝ}
    (hU : 64 * ((Δ : ℝ) + 1) ≤ U) (hn : 1024 * ((Δ : ℝ) + 1) ^ 2 * Fintype.card W ≤ U ^ 2)
    (hUC : 2 * (Rot.rotC Δ / U) + 3 * Δ ≤ 5 * U / 8) (hW : 1 ≤ Fintype.card W)
    {D : Finset W} (hD : 1 ≤ D.card) {k : V → ℝ} {r : ℝ}
    (hk : Profile G (InW e) (fun x => x ∈ D.map (inlEmb e)) k r) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1)
    {κ K : ℝ} (hκ : 0 < κ) (hK : 1 / 2 ≤ K) (h4 : 1 ≤ 4 * κ * K)
    {ψ : Fock (V × Fin 2)} (hψ1 : ‖ψ‖ = 1) {m : ℕ} (hψs : ψ ∈ electronSector (V × Fin 2) m)
    (hmin : expect (hubbardOp G U + ((-l : ℝ) : ℂ) • deficitOp (D.map (inlEmb e))) ψ =
      groundEnergy (hubbardOp G U + ((-l : ℝ) : ℂ) • deficitOp (D.map (inlEmb e)))
        (electronSector (V × Fin 2) m)) {Y ε q τ : ℝ}
    (hE : expect (hubbardOp G U + ((-l : ℝ) : ℂ) • deficitOp (D.map (inlEmb e))) ψ ≤
      eFree G₂ U + U / 2 + Y - l) (hY : Y ≤ eTJ G₁ (4 / U) 1 + U / 4) (hY1 : Y ≤ 1)
    (hQ : 1 - ε ≤ expect (deficitOp (D.map (inlEmb e))) ψ)
    (hq : 2048 * ((Δ : ℝ) + 1) ^ 2 * Fintype.card W / U ^ 2 ≤ q) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hτ2 : 3 * (2 * q + (ε + q) + (4 * Δ * Fintype.card W / U) ^ 2) ≤ (τ / 2) ^ 2) :
    ∃ u, DropletData e G₁ D U Y (ensErr Δ r U l κ K (Rot.rotC Δ) (Fintype.card W)
      (cutSize G (InW e)) q (ε + q)) ε τ q ψ u := by
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hU0 : 0 < U := by linarith
  set D' := D.map (inlEmb e) with hD'
  set E := expect (hubbardOp G U + ((-l : ℝ) : ℂ) • deficitOp D') ψ with hEdef
  let t := stdSign W
  let s₂ := stdSign (X × Fin 2)
  obtain ⟨γ, hγ, hhop⟩ := hopAmp_gauge (stdSign (V × Fin 2)) (glue (orb e) (liftSign t) s₂)
  obtain ⟨g, hg, hgh⟩ := exists_liftGauge G₁ hb₁ t
  set P : Conf V → ℝ := fun S => -l * ∑ x ∈ D', (1 - occ x S) with hP
  set φ : Conf V → ℂ := fun S => γ S • ψ S with hφdef
  have hφn : ∀ S, ‖φ S‖ = ‖ψ S‖ := fun S => norm_gauge (hγ S) _
  have hφ1 : nsq φ = 1 := by
    have : nsq φ = nsq fun S => ψ S := by
      unfold nsq; exact Finset.sum_congr rfl fun S _ => by rw [hφn]
    rw [this, nsq_fock, hψ1, one_pow]
  have hφE : enF (glue (orb e) (liftSign t) s₂) G U P φ = E := by
    rw [hφdef, enF_gauge hγ hhop, hEdef, expect_pinned]
  have hmin' : ∀ f : Conf V → ℝ, E * nsq (fun S => f S • φ S) ≤
      enF (glue (orb e) (liftSign t) s₂) G U P fun S => f S • φ S := fun f => by
    rw [hmin]; exact pinned_min hγ hhop U l D' hψs f
  have hDp : ∀ x ∈ D', InW e x := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hx
    exact inW_inl e w
  have hPl : ∀ S, -(l * dp (InW e) S) ≤ P S := fun S => by
    have := mul_le_mul_of_nonneg_left (le_of_abs_le (abs_deficit_le hDp S)) hl
    simp only [hP]; linarith
  have hPabs : ∀ S, |P S| ≤ dp (InW e) S := fun S => by
    simp only [hP]
    rw [abs_mul, abs_neg, abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl1).trans (abs_deficit_le hDp S)
  have hcardW : ((Finset.univ.filter (InW e)).card : ℝ) = Fintype.card W := by
    rw [Finset.card_filter, Nat.cast_sum, sum_split e]
    simp
  -- few pairs of defects
  have hqm : qMass (InW e) φ ≤ q := by
    have hlo : (loPart (InW e) φ) = fun S => (if 2 ≤ dp (InW e) S then (0 : ℝ) else 1) • φ S := by
      funext S; unfold loPart; split_ifs <;> simp
    have := defect_bound (p := InW e) hG hU hPabs (outF_lower e h₂ (liftSign t) s₂ U) hφ1
      (by rw [hlo]; exact hmin' _) hφE (by linarith)
    rw [hcardW] at this
    exact this.trans hq
  have hqm0 : 0 ≤ qMass (InW e) φ := qMass_nonneg φ
  have hq0 : 0 ≤ q := hqm0.trans hqm
  have hdef : ∑ S, (∑ x ∈ D', (1 - occ x S)) * ‖φ S‖ ^ 2 = expect (deficitOp D') ψ := by
    rw [expect_deficit]
    exact Finset.sum_congr rfl fun S _ => by rw [hφn]
  have hzm : zMass (InW e) (fun x => x ∈ D') φ ≤ ε + q := by
    have := zMass_le hDp φ hφ1
    rw [hdef] at this
    linarith
  have hzm0 := zMass_nonneg (InW e) (fun x => x ∈ D') φ
  -- the ensemble
  have hR := rotData_rotE (liftSign t) hG₁ (by linarith : 1 ≤ U)
  have hC0 : 0 ≤ Rot.rotC Δ := by unfold Rot.rotC; positivity
  obtain ⟨hc1, hen⟩ := ens_energy e h₁ h₂ hG hG₁ hU hn hC0 hUC hW hk hg hR hl hPl hκ hK h4 hφ1 hφE
    (hmin' _) hE hY (by linarith)
  have hclose := lift_close e hk hG₁ hU0 hg hφ1
  set u₀ := ens (X := X) e k g (Rot.rotE (liftSign t) G₁ U) φ with hu₀
  set c := nsq u₀ with hc
  have hsupp0 : SuppOn (fun η => (holes η).card = 1) u₀ := ens_supp e φ
  have hd0 : nsq (fun S => φ S - lift e g u₀ S) ≤ (τ / 2) ^ 2 := by
    refine hclose.trans (le_trans ?_ hτ2)
    linarith
  -- normalization
  let a : EuclideanSpace ℂ (Conf V) := WithLp.toLp 2 φ
  let b : EuclideanSpace ℂ (Conf V) := WithLp.toLp 2 (lift e g u₀)
  have ha : ‖a‖ = 1 := by
    have : ‖a‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hφ1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have hb2 : ‖b‖ ^ 2 = c := by rw [EuclideanSpace.norm_sq_eq]; exact nsq_lift e hg.sq u₀
  have hab : ‖a - b‖ ≤ τ / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    exact hd0
  have hbhalf : 1 / 2 ≤ ‖b‖ := by
    have := norm_sub_norm_le a b
    linarith
  have hb0 : b ≠ 0 := by
    intro h; rw [h, norm_zero] at hbhalf; norm_num at hbhalf
  have hbpos : 0 < ‖b‖ := by linarith
  have hc4 : 1 / 4 ≤ c := by rw [← hb2]; nlinarith
  have hcpos : 0 < c := by linarith
  set u : TJConf W → EuclideanSpace ℝ (Reg X) := fun η => ‖b‖⁻¹ • u₀ η with hu
  have hus : SuppOn (fun η => (holes η).card = 1) u := fun η hη => by
    simp only [hu]; rw [hsupp0 η hη, smul_zero]
  have hun : nsq u = 1 := by
    simp only [hu]
    rw [nsq_smul, ← hc, ← hb2, ← mul_pow, inv_mul_cancel₀ hbpos.ne', one_pow]
  have hlu : lift e g u = fun S => ‖b‖⁻¹ • lift e g u₀ S := lift_smul e u₀ ‖b‖⁻¹
  have hln : nsq (lift e g u) = 1 := by rw [nsq_lift e hg.sq, hun]
  have hdn : nsq (fun S => φ S - lift e g u S) ≤ τ ^ 2 := by
    have h5 := norm_sub_normalize ha hb0
    have h6 : ‖a - ‖b‖⁻¹ • b‖ ≤ τ := by linarith
    have h7 : ‖a - ‖b‖⁻¹ • b‖ ^ 2 = nsq (fun S => φ S - lift e g u S) := by
      rw [EuclideanSpace.norm_sq_eq, hlu]
      unfold nsq
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 2
    rw [← h7]
    exact pow_le_pow_left₀ (norm_nonneg _) h6 2
  have htwo : ∀ S, 2 ≤ dp (InW e) S → lift e g u S = 0 := fun S h => lift_two_defects e hus h
  have hsumW : ∀ S : Conf V, ∑ x : W, (if IsDefect S (e (Sum.inl x)) then (1 : ℝ) else 0) ≤
      dp (InW e) S := by
    intro S
    have := sum_defect_le (p := InW e) (D := Finset.univ.map (inlEmb e)) (fun x hx => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hx
      exact inW_inl e w) S
    rwa [Finset.sum_map] at this
  have hvac : ∑ x : W, |expect (vacancyOp (e (Sum.inl x))) ψ - vacProb x u| ≤ q + 3 * τ := by
    have h5 := density_close (p := InW e) Finset.univ
      (fun (x : W) S => if Vac (e (Sum.inl x)) S then 1 else 0) (fun S => by
        refine (Finset.sum_le_sum fun x _ => ?_).trans (hsumW S)
        by_cases h : Vac (e (Sum.inl x)) S
        · rw [ite_eq_left h, ite_eq_left h.defect, abs_one]
        · rw [ite_eq_right h, abs_zero]; split_ifs <;> norm_num) hφ1 hln htwo hτ hdn
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (h5.trans (by linarith))
    rw [expect_vacancy, sum_vac_lift e hg.sq]
    simp_rw [hφn]
  have hnet : ∑ x : W, |expect (deficitOp {e (Sum.inl x)}) ψ - vacProb x u| ≤ q + 3 * τ := by
    have h5 := density_close (p := InW e) Finset.univ
      (fun (x : W) S => 1 - occ (e (Sum.inl x)) S) (fun S =>
        (Finset.sum_le_sum fun x _ => abs_one_sub_occ _ S).trans (hsumW S)) hφ1 hln htwo hτ hdn
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (h5.trans (by linarith))
    rw [expect_deficit, sum_occ_lift e hg.sq]
    simp_rw [hφn, Finset.sum_singleton]
  refine ⟨u, hus, hun, ?_, hvac, hnet, ?_, ?_⟩
  · -- energy
    have h5 : qf (tjMat (stdSign W) G₁ (4 / U)) u =
        c⁻¹ * qf (tjMat (stdSign W) G₁ (4 / U)) u₀ := by
      simp only [hu]
      rw [qf_smul, ← hb2, inv_pow]
    have h6 := ensErr_mono (Δ := Δ) (r := r) (κ := κ) (C := Rot.rotC Δ) (n := Fintype.card W)
      (cs := cutSize G (InW e)) hU0 hl (by linarith : 0 ≤ K) hqm hzm
    set er := ensErr Δ r U l κ K (Rot.rotC Δ) (Fintype.card W) (cutSize G (InW e)) q (ε + q) with her
    have her0 : 0 ≤ er := by
      rw [her]
      have : 0 ≤ ε + q := hzm0.trans hzm
      have hK0 : 0 ≤ K := by linarith
      unfold ensErr
      positivity
    rw [h5, inv_mul_le_iff₀ hcpos]
    have h7 : er ≤ c * (4 * er) := by nlinarith
    calc qf (tjMat (stdSign W) G₁ (4 / U)) u₀ ≤ Y * c + er := by linarith
      _ ≤ c * (Y + 4 * er) := by linarith
  · -- the vacancy outside the pinned set
    have h5 := sum_vacProb hus
    rw [hun, ← Finset.sum_add_sum_compl D] at h5
    have h6 : expect (deficitOp D') ψ = ∑ x ∈ D, expect (deficitOp {e (Sum.inl x)}) ψ := by
      have : deficitOp D' = ∑ x ∈ D, deficitOp {e (Sum.inl x)} := by
        unfold deficitOp
        rw [hD', Finset.sum_map]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_singleton]; rfl
      rw [this, expect_add_family]
    have h7 : ∑ x ∈ D, expect (deficitOp {e (Sum.inl x)}) ψ - ∑ x ∈ D, vacProb x u ≤ q + 3 * τ := by
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.sum_le_sum fun x _ => le_abs_self _) (le_trans ?_ hnet)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    linarith
  · -- the spin
    let ψ' : Fock (V × Fin 2) := WithLp.toLp 2 fun S => γ S • lift e g u S
    have hψ' : ∀ S, ψ' S = γ S • lift e g u S := fun S => rfl
    have hγψ : ∀ S, ψ S = γ S • φ S := fun S => by
      simp only [hφdef]; rw [smul_smul, hγ, one_smul]
    have n1 : ‖ψ'‖ = 1 := by
      have : ‖ψ'‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← hln]
        exact Finset.sum_congr rfl fun S _ => by rw [hψ', norm_gauge (hγ S)]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    have n2 : ‖ψ - ψ'‖ ≤ τ := by
      refine le_of_sq_le_sq ?_ hτ.le
      rw [EuclideanSpace.norm_sq_eq]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_)) hdn
      rw [PiLp.sub_apply, hψ', hγψ, ← smul_sub, norm_gauge (hγ S)]
    have h5 := spin_close D' hψ1 n1 n2
    have hDc : D'.card = D.card := Finset.card_map _
    have hDpos : (0 : ℝ) < D.card := by exact_mod_cast hD
    have hD2 : 0 < (D.card : ℝ) ^ 2 := pow_pos hDpos 2
    rw [hDc] at h5
    have h6 : expect (totalSpinSq D') ψ' = ∑ S, spinDiag D' S * ‖ψ' S‖ ^ 2 -
        ∑ x ∈ D, ∑ y ∈ D, if x = y then 0 else singletIn x y (fun _ => True) u := by
      rw [expect_totalSpinSq_eq]
      congr 1
      rw [hD', Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · rw [ite_eq_left hxy, ite_eq_left (by rw [hxy])]
      · rw [ite_eq_right hxy, ite_eq_right fun h => hxy ((inlEmb e).injective h)]
        exact expect_singlet_lift e hγ hhop hg.sq hgh hψ' hxy
    have h7 : |∑ S, spinDiag D' S * ‖ψ' S‖ ^ 2 / (D.card : ℝ) ^ 2 - 1 / 4| ≤ 1 / D.card := by
      have e1 : ∑ S, spinDiag D' S * ‖ψ' S‖ ^ 2 / (D.card : ℝ) ^ 2 - 1 / 4 =
          ∑ S, (spinDiag D' S / (D.card : ℝ) ^ 2 - 1 / 4) * ‖ψ' S‖ ^ 2 := by
        have : (1 : ℝ) / 4 = ∑ S, 1 / 4 * ‖ψ' S‖ ^ 2 := by
          rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, n1]; norm_num
        rw [this, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← this]; ring
      rw [e1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : (1 : ℝ) / D.card = ∑ S, 1 / D.card * ‖ψ' S‖ ^ 2 := by
        rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, n1]; norm_num
      rw [this]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ' S‖)]
      by_cases h : 2 ≤ dp (InW e) S
      · rw [hψ', htwo S h]; simp
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖ψ' S‖)
        rw [← hDc]
        refine spinDiag_close D' (by rw [hDc]; exact hD) (le_trans ?_ (by omega : dp (InW e) S ≤ 1))
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDp x a1, a2⟩
    rw [h6] at h5
    rw [← Finset.sum_div] at h7
    set A := ∑ S, spinDiag D' S * ‖ψ' S‖ ^ 2
    set B := ∑ x ∈ D, ∑ y ∈ D, if x = y then 0 else singletIn x y (fun _ => True) u
    have h8 : |expect (totalSpinSq D') ψ / (D.card : ℝ) ^ 2 - (A - B) / (D.card : ℝ) ^ 2| ≤ 24 * τ := by
      rw [← sub_div, abs_div, abs_of_pos hD2, div_le_iff₀ hD2]
      linarith
    have e2 : expect (totalSpinSq D') ψ / (D.card : ℝ) ^ 2 - (1 / 4 - B / (D.card : ℝ) ^ 2) =
        (expect (totalSpinSq D') ψ / (D.card : ℝ) ^ 2 - (A - B) / (D.card : ℝ) ^ 2) +
          (A / (D.card : ℝ) ^ 2 - 1 / 4) := by ring
    rw [e2]
    exact (abs_add_le _ _).trans (add_le_add h8 h7)

end Main

end HubbardCoexistence.Phys.Pin
