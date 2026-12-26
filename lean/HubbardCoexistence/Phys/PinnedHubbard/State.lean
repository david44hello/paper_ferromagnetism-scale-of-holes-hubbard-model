-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Cutoff
public import HubbardCoexistence.Phys.PinnedHubbard.Local
public import HubbardCoexistence.Phys.PinnedHubbard.Split
import Mathlib

/-!
# The local one-vacancy ensemble (Section 7.2)

From a pinned vector with small defect mass the cutoff, the restriction to one missing electron and the
rotation inside the region give a one-vacancy ensemble of the projected model. The configuration outside is
the register.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Compare Tensor

/-! ### Vectors on the region alone -/

section Region

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {s : SignRule (W × Fin 2)} {Δ : ℕ} {U : ℝ}

lemma dp_true (S : Conf W) : dp (fun _ => True) S = defects S := by simp [dp, defects]

/-- Two defects cost clearly more than one. -/
lemma two_defects_lower (hG : DegLe G Δ) (hU : 64 * ((Δ : ℝ) + 1) ≤ U)
    (hn : 1024 * ((Δ : ℝ) + 1) ^ 2 * Fintype.card W ≤ U ^ 2) {f : Conf W → ℝ}
    (hf : SuppOn (fun S => 2 ≤ defects S) f) : 5 * U / 8 * nsq f ≤ qf (hubMat s G U) f := by
  set D : ℝ := (Δ : ℝ) + 1 with hD
  set n : ℝ := (Fintype.card W : ℝ) with hndef
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hU0 : 0 < U := by linarith
  set K : ℝ := U / (128 * D) with hK
  set κ : ℝ := 32 * D / U with hκ
  have hκ0 : 0 < κ := by positivity
  have hKhalf : 1 / 2 ≤ K := by
    rw [hK, le_div_iff₀ (by positivity)]; linarith
  have h4 : 4 * κ * K = 1 := by rw [hκ, hK]; field_simp; norm_num
  have h1 := sum_pairs_le (p := fun _ : W => True) hG hκ0 hKhalf h4.ge (ETouch G fun _ => True) eTouch_rev
    (fun _ h => h) (card_touches_le hG) f
  have h2 : hopE s (fun b => G.Adj b.1.1 b.1.2) f ≤ _ := le_trans (hopE_le s _ f)
    (le_trans (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun S _ => by
      by_cases hc : G.Adj b.1.1 b.1.2 ∧ Ok b S
      · rw [ite_eq_left hc, ite_eq_left (show ETouch G (fun _ => True) b ∧ Ok b S from
          ⟨⟨hc.1, Or.inl trivial⟩, hc.2⟩)]
        by_cases h0 : f S = 0
        · simp [h0]
        · have : 2 ≤ defects S := by by_contra h; exact h0 (hf S h)
          rw [ite_eq_left (Or.inl (by rw [dp_true]; exact this))]
      · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1.1, h.2⟩]) h1)
  have hcard : ((Finset.univ.filter fun _ : W => True).card : ℝ) = n := by simp [hndef]
  rw [hcard] at h2
  set q := qMass (fun _ : W => True) f with hq
  have hq0 : 0 ≤ q := qMass_nonneg f
  have hqsum : q = ∑ S, (defects S : ℝ) * ‖f S‖ ^ 2 := by
    rw [hq]; unfold qMass
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [dp_true]
    by_cases h : 2 ≤ defects S
    · rw [ite_eq_left h]
    · rw [hf S h]; simp
  have h2q : 2 * nsq f ≤ q := by
    rw [hqsum]; unfold nsq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases h : 2 ≤ defects S
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    · rw [hf S h]; simp
  have hnf := nsq_nonneg f
  have h8 : 2 * (κ * (4 * Δ * n) * nsq f + K * (4 * Δ) * q) ≤ U / 4 * nsq f + U / 16 * q := by
    have a1 : κ * (4 * Δ * n) ≤ U / 8 := by
      calc 32 * D / U * (4 * Δ * n) ≤ 32 * D / U * (4 * D * n) := by gcongr; linarith
        _ = 128 * D ^ 2 * n / U := by ring
        _ ≤ U / 8 := by rw [div_le_div_iff₀ hU0 (by norm_num)]; linarith
    have a2 : K * (4 * Δ) * q ≤ U / 32 * q := by
      refine mul_le_mul_of_nonneg_right ?_ hq0
      calc K * (4 * Δ) ≤ K * (4 * D) := by gcongr; linarith
        _ = U / 32 := by rw [hK]; field_simp; norm_num
    have := mul_le_mul_of_nonneg_right a1 hnf
    linarith
  have h9 : ∑ S, U / 2 * (defects S : ℝ) * ‖f S‖ ^ 2 = U / 2 * q := by
    rw [hqsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [qf_hubMat, h9]
  have := h2.trans h8
  have h10 : 7 * U / 16 * (2 * nsq f) ≤ 7 * U / 16 * q := mul_le_mul_of_nonneg_left h2q (by positivity)
  linarith

lemma hubMat_card (s : SignRule (W × Fin 2)) (G : SimpleGraph W) [DecidableRel G.Adj] (U : ℝ)
    {S' S : Conf W} (h : S'.card ≠ S.card) : hubMat s G U S' S = 0 := by
  have h0 : S' ≠ S := fun e => h (by rw [e])
  unfold hubMat
  rw [ite_eq_right h0, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun σ _ =>
    ite_eq_right ?_
  rintro ⟨-, hy, hx, rfl⟩
  refine h ?_
  have h1 : (x, σ) ∉ S.erase (y, σ) := fun h => hx (Finset.mem_of_mem_erase h)
  rw [hopTo, Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hy]
  have := Finset.card_pos.mpr ⟨_, hy⟩
  omega

instance : DecidablePred (OneOut (V := W)) := fun S => by unfold OneOut; infer_instance

/-- The part with one missing electron. -/
def onePart (f : Conf W → ℝ) (S : Conf W) : ℝ := if OneOut S then f S else 0

/-- The rest. -/
def restPart (f : Conf W → ℝ) (S : Conf W) : ℝ := if OneOut S then 0 else f S

lemma onePart_supp (f : Conf W → ℝ) : SuppOn OneOut (onePart f) := fun _ h => ite_eq_right h

lemma nsq_one_rest (f : Conf W → ℝ) : nsq f = nsq (onePart f) + nsq (restPart f) := by
  unfold nsq onePart restPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

lemma vac_mem_empties {S : Conf W} {w : W} (h : Vac w S) : w ∈ empties S :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

/-- With a vacancy and at most one defect, exactly one electron is missing and no site is doubly
occupied. -/
lemma oneOut_of_vac {S : Conf W} {w : W} (h : Vac w S) (hd : defects S ≤ 1) :
    OneOut S ∧ doublons S = 0 := by
  have h1 := Finset.card_pos.mpr ⟨w, vac_mem_empties h⟩
  have h2 := defects_physical S
  have h3 := card_add_empties S
  unfold OneOut
  constructor <;> omega

variable {t : SignRule W} {g : TJConf W → ℝ} {C : ℝ} {R : (TagConf W → ℝ) ≃ₗ[ℝ] (TagConf W → ℝ)}

/-- Lower bound for a vector all of whose configurations contain a vacancy. -/
lemma vac_lower (hg : VacGauge s t G g) (hG : DegLe G Δ) (hR : RotData s G U C R)
    (hU : 64 * ((Δ : ℝ) + 1) ≤ U) (hn : 1024 * ((Δ : ℝ) + 1) ^ 2 * Fintype.card W ≤ U ^ 2)
    (hUC : 2 * (C / U) + 3 * Δ ≤ 5 * U / 8) (h1 : 1 ≤ Fintype.card W) {f : Conf W → ℝ}
    (hf : ∀ S, f S ≠ 0 → ∃ w, Vac w S) :
    U / 2 * nsq (onePart f) + qf (tjMat t G (4 / U)) (oneVac g R (onePart f)) +
        (bot (tjMat t G (4 / U)) (fun η => (holes η).card = 1) + U / 4) *
          (nsq (onePart f) - nsq (oneVac g R (onePart f))) -
        (C / U + C * Fintype.card W / U ^ 2) * nsq (onePart f) + 5 * U / 8 * nsq (restPart f) ≤
      qf (hubMat s G U) f := by
  have hU0 : 0 < U := by have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ; linarith
  have h2 := (local_lower hg hG hR hU0 hUC h1 (onePart_supp f)).2
  have h3 : 5 * U / 8 * nsq (restPart f) ≤ qf (hubMat s G U) (restPart f) := by
    refine two_defects_lower hG hU hn fun S hS => ?_
    unfold restPart
    split_ifs with ho
    · rfl
    · by_contra h0
      obtain ⟨w, hw⟩ := hf S h0
      exact ho (oneOut_of_vac hw (by omega)).1
  have h4 : qf (hubMat s G U) f = qf (hubMat s G U) (onePart f) + qf (hubMat s G U) (restPart f) := by
    refine qf_split _ OneOut (fun S S' h => hubMat_card s G U fun e => h ?_) f
    unfold OneOut
    rw [e]
  linarith

end Region

/-! ### Vectors on the whole lattice -/

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X] (e : W ⊕ X ≃ V)

/-- Register: the configuration outside and the real or imaginary part. -/
abbrev Reg (X : Type*) : Type _ := Conf X × Fin 2

/-- A register vector as a complex function of the configuration outside. -/
def cpx (v : EuclideanSpace ℝ (Reg X)) (T : Conf X) : ℂ := ⟨v (T, 0), v (T, 1)⟩

lemma part_cpx (v : EuclideanSpace ℝ (Reg X)) (T : Conf X) (c : Fin 2) : part c (cpx v T) = v (T, c) := by
  fin_cases c <;> simp [part, cpx]

/-- The ensemble as a vector on the whole lattice. -/
def lift (g : TJConf W → ℝ) (u : TJConf W → EuclideanSpace ℝ (Reg X)) : Conf V → ℂ :=
  push (fun q : TJConf W × Conf X => joinS (orb e) (emb q.1) q.2) fun q => g q.1 • cpx (u q.1) q.2

lemma joinS_emb_injective :
    Function.Injective fun q : TJConf W × Conf X => joinS (orb e) (emb q.1) q.2 := by
  rintro ⟨η, T⟩ ⟨η', T'⟩ h
  obtain ⟨h1, h2⟩ := (joinS_inj (orb e)).mp h
  exact Prod.ext (emb_injective h1) h2

lemma lift_emb (g : TJConf W → ℝ) (u : TJConf W → EuclideanSpace ℝ (Reg X)) (η : TJConf W) (T : Conf X) :
    lift e g u (joinS (orb e) (emb η) T) = g η • cpx (u η) T := by
  unfold lift push
  rw [Finset.sum_eq_single (η, T)]
  · simp
  · intro q _ hq
    exact ite_eq_right fun h => hq (joinS_emb_injective e h)
  · simp

lemma lift_off (g : TJConf W → ℝ) (u : TJConf W → EuclideanSpace ℝ (Reg X)) {S : Conf W} (T : Conf X)
    (hS : S ∉ Set.range (emb (V := W))) : lift e g u (joinS (orb e) S T) = 0 := by
  unfold lift push
  refine Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hS ⟨q.1, ?_⟩
  exact ((joinS_inj (orb e)).mp h).1

/-- A sum over configurations of a function that vanishes off the projected ones inside. -/
lemma sum_proj (F : Conf V → ℝ)
    (hF : ∀ (S : Conf W) (T : Conf X), S ∉ Set.range (emb (V := W)) → F (joinS (orb e) S T) = 0) :
    ∑ S, F S = ∑ η : TJConf W, ∑ T : Conf X, F (joinS (orb e) (emb η) T) := by
  rw [sum_conf e]
  symm
  exact Fintype.sum_of_injective emb emb_injective _ _
    (fun S hS => Finset.sum_eq_zero fun T _ => hF S T hS) fun η => rfl

lemma vac_joinS (S : Conf W) (T : Conf X) (w : W) :
    Vac (e (Sum.inl w)) (joinS (orb e) S T) ↔ Vac w S := by
  simp only [Vac, orb_inl, inl_mem_joinS]

lemma nsq_euclid {κ ι : Type*} [Fintype κ] [Fintype ι] (u : κ → EuclideanSpace ℝ ι) :
    nsq u = ∑ i, nsq fun x => u x i := by
  unfold nsq
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => EuclideanSpace.norm_sq_eq _

lemma qf_euclid {κ ι : Type*} [Fintype κ] [Fintype ι] (A : κ → κ → ℝ) (u : κ → EuclideanSpace ℝ ι) :
    qf A u = ∑ i, qf A fun x => u x i := by
  unfold qf
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [PiLp.inner_apply, Finset.mul_sum]

instance (D : V → Prop) [DecidablePred D] : DecidablePred (NoPin D) := fun S => by
  unfold NoPin; infer_instance

/-- Mass on configurations with at most one defect in the region and no vacancy in the pinned set. -/
def zMass (p D : V → Prop) [DecidablePred p] [DecidablePred D] (φ : Conf V → ℂ) : ℝ :=
  ∑ S, (if dp p S ≤ 1 ∧ NoPin D S then 1 else 0) * ‖φ S‖ ^ 2

lemma zMass_nonneg (p D : V → Prop) [DecidablePred p] [DecidablePred D] (φ : Conf V → ℂ) :
    0 ≤ zMass p D φ :=
  Finset.sum_nonneg fun S _ => mul_nonneg (by split_ifs <;> norm_num) (by positivity)

section Ensemble

variable {G : SimpleGraph V} [DecidableRel G.Adj] {G₁ : SimpleGraph W} [DecidableRel G₁.Adj]
  {G₂ : SimpleGraph X} [DecidableRel G₂.Adj]
  {s₁ : SignRule (W × Fin 2)} {s₂ : SignRule (X × Fin 2)} {t : SignRule W} {U : ℝ} {Δ : ℕ}
  {D : V → Prop} [DecidablePred D] {k : V → ℝ} {r : ℝ} {g : TJConf W → ℝ} {C : ℝ}
  {R : (TagConf W → ℝ) ≃ₗ[ℝ] (TagConf W → ℝ)}

/-- The localized vector. -/
def loc (k : V → ℝ) (φ : Conf V → ℂ) (S : Conf V) : ℂ := cut₁ k S • φ S

/-- Component of the localized vector at a register value. -/
def comp (k : V → ℝ) (φ : Conf V → ℂ) (i : Reg X) (S : Conf W) : ℝ :=
  part i.2 (loc k φ (joinS (orb e) S i.1))

/-- The ensemble before normalization. -/
def ens (k : V → ℝ) (g : TJConf W → ℝ) (R : (TagConf W → ℝ) ≃ₗ[ℝ] (TagConf W → ℝ)) (φ : Conf V → ℂ)
    (η : TJConf W) : EuclideanSpace ℝ (Reg X) :=
  WithLp.toLp 2 fun i => oneVac g R (onePart (comp e k φ i)) η

lemma ens_supp (φ : Conf V → ℂ) : SuppOn (fun η => (holes η).card = 1) (ens (X := X) e k g R φ) := by
  intro η hη
  ext i
  exact ite_eq_right hη

lemma norm_loc_le (φ : Conf V → ℂ) (S : Conf V) : ‖loc k φ S‖ ≤ ‖φ S‖ := by
  unfold loc
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cut₁_mem k S).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut₁_mem k S).2

lemma nsq_loc_le (φ : Conf V → ℂ) : nsq (loc k φ) ≤ nsq φ :=
  Finset.sum_le_sum fun S _ => pow_le_pow_left₀ (norm_nonneg _) (norm_loc_le φ S) 2

lemma nsq_comp (φ : Conf V → ℂ) : nsq (loc k φ) = ∑ i : Reg X, nsq (comp e k φ i) := by
  rw [nsq_conf e, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun T _ => nsq_part _

lemma comp_vac (hk : Profile G (InW e) D k r) (φ : Conf V → ℂ) (i : Reg X) (S : Conf W)
    (h : comp e k φ i S ≠ 0) : ∃ w, Vac w S := by
  have h1 : loc k φ (joinS (orb e) S i.1) ≠ 0 := fun h0 => h (by
    unfold comp; rw [h0]; simp [part])
  have h2 : cut₁ k (joinS (orb e) S i.1) ≠ 0 := fun h0 => h1 (by unfold loc; rw [h0, zero_smul])
  obtain ⟨z, hz, -, hv⟩ := exists_vac hk h2
  obtain ⟨z, rfl⟩ := e.surjective z
  rcases z with w | x
  · exact ⟨w, (vac_joinS e S i.1 w).mp hv⟩
  · exact absurd hz (not_inW_inr e x)

/-- The multiplier changes the vector little. -/
lemma loc_close (hk : Profile G (InW e) D k r) (φ : Conf V → ℂ) :
    ∑ S, ‖φ S - loc k φ S‖ ^ 2 ≤ qMass (InW e) φ + zMass (InW e) D φ := by
  unfold qMass zMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have h1 : φ S - loc k φ S = (1 - cut₁ k S) • φ S := by unfold loc; rw [sub_smul, one_smul]
  rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨c1, c2⟩ := cut₁_mem k S
  have h2 : (1 - cut₁ k S) ^ 2 ≤ 1 := by nlinarith
  by_cases h3 : 2 ≤ dp (InW e) S
  · rw [ite_eq_left h3, ite_eq_right (by omega), add_zero]
    have : (2 : ℝ) ≤ dp (InW e) S := by exact_mod_cast h3
    linarith
  · rw [ite_eq_right h3, zero_add]
    by_cases h4 : NoPin D S
    · rw [ite_eq_left ⟨by omega, h4⟩]; exact h2
    · unfold NoPin at h4
      push Not at h4
      obtain ⟨x, hx, hv⟩ := h4
      rw [cut₁_eq_one hk (by omega) hx hv]
      split_ifs <;> norm_num

/-- The ensemble is close to the vector. -/
lemma ens_close (hk : Profile G (InW e) D k r) (hG₁ : DegLe G₁ Δ) (hU : 0 < U)
    (hg : VacGauge s₁ t G₁ g) (φ : Conf V → ℂ) :
    ∑ S, ‖loPart (InW e) (loc k φ) S - lift e g (ens e k g (Rot.rotE s₁ G₁ U) φ) S‖ ^ 2 ≤
      (4 * Δ * Fintype.card W / U) ^ 2 * nsq (loc k φ) := by
  have hgn : ∀ η, ‖g η‖ = 1 := fun η => by
    have := hg.sq η
    rw [Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow, sq, this]
  have hvac : ∀ (S : Conf W) (T : Conf X), loc k φ (joinS (orb e) S T) ≠ 0 → ∃ w, Vac w S := by
    intro S T h
    have : ∃ c, part c (loc k φ (joinS (orb e) S T)) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply h
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_part]
      exact Finset.sum_eq_zero fun c _ => by rw [hc c]; norm_num
    obtain ⟨c, hc⟩ := this
    exact comp_vac e hk φ (T, c) S hc
  rw [sum_proj e]
  · have key : ∀ (η : TJConf W) (T : Conf X),
        ‖loPart (InW e) (loc k φ) (joinS (orb e) (emb η) T) -
          lift e g (ens e k g (Rot.rotE s₁ G₁ U) φ) (joinS (orb e) (emb η) T)‖ ^ 2 =
        ∑ c, (oneVac g (Rot.rotE s₁ G₁ U) (onePart (comp e k φ (T, c))) η -
          g η * onePart (comp e k φ (T, c)) (emb η)) ^ 2 := by
      intro η T
      have h1 : ∀ c, part c (loPart (InW e) (loc k φ) (joinS (orb e) (emb η) T)) =
          onePart (comp e k φ (T, c)) (emb η) := by
        intro c
        unfold loPart onePart
        rw [dp_joinS, defects_emb]
        have hcard := Compare.card_emb η
        by_cases ho : OneOut (emb η)
        · have h2 : (holes η).card = 1 := by unfold OneOut at ho; omega
          rw [ite_eq_left ho, ite_eq_right (by omega)]
          rfl
        · rw [ite_eq_right ho]
          split_ifs with h2
          · simp [part]
          · have h0 : loc k φ (joinS (orb e) (emb η) T) = 0 := by
              by_contra h0
              obtain ⟨w, hw⟩ := hvac _ _ h0
              exact ho (oneOut_of_vac hw (by rw [defects_emb]; omega)).1
            rw [h0]; simp [part]
      rw [lift_emb]
      have h2 : loPart (InW e) (loc k φ) (joinS (orb e) (emb η) T) -
          g η • cpx (ens e k g (Rot.rotE s₁ G₁ U) φ η) T =
          -(g η • (cpx (ens e k g (Rot.rotE s₁ G₁ U) φ η) T -
            g η • loPart (InW e) (loc k φ) (joinS (orb e) (emb η) T))) := by
        rw [smul_sub, smul_smul, hg.sq, one_smul, neg_sub]
      rw [h2, norm_neg, norm_smul, hgn, one_mul, norm_part]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h3 : ∀ (z w : ℂ) (a : ℝ), part c (z - a • w) = part c z - a * part c w := by
        intro z w a; unfold part; split_ifs <;> simp
      rw [h3, part_cpx, h1]
      rfl
    simp_rw [key]
    rw [nsq_comp e, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    refine (oneVac_close hg hG₁ hU (onePart_supp _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := nsq_one_rest (comp e k φ (T, c))
    have h2 := nsq_nonneg (restPart (comp e k φ (T, c)))
    linarith
  · intro S T hS
    rw [lift_off e g _ T hS, sub_zero]
    unfold loPart
    rw [dp_joinS]
    split_ifs with h
    · simp
    · by_cases h0 : loc k φ (joinS (orb e) S T) = 0
      · rw [h0]; simp
      · obtain ⟨w, hw⟩ := hvac _ _ h0
        obtain ⟨η, hη⟩ := doublons_eq_zero (oneOut_of_vac hw (by omega)).2
        exact absurd ⟨η, hη⟩ hS

lemma sq_add_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- The ensemble is close to the vector. -/
theorem lift_close (hk : Profile G (InW e) D k r) (hG₁ : DegLe G₁ Δ) (hU : 0 < U)
    (hg : VacGauge s₁ t G₁ g) {φ : Conf V → ℂ} (hn : nsq φ = 1) :
    nsq (fun S => φ S - lift e g (ens e k g (Rot.rotE s₁ G₁ U) φ) S) ≤
      3 * (2 * qMass (InW e) φ + zMass (InW e) D φ + (4 * Δ * Fintype.card W / U) ^ 2) := by
  have h1 := loc_close e hk φ
  have h2 := ens_close (s₁ := s₁) e hk hG₁ hU hg φ
  have h3 : ∑ S, ‖loc k φ S - loPart (InW e) (loc k φ) S‖ ^ 2 ≤ qMass (InW e) φ := by
    have e1 : ∀ S, loc k φ S - loPart (InW e) (loc k φ) S = hiPart (InW e) (loc k φ) S := fun S => by
      unfold loPart hiPart; split_ifs <;> simp
    simp_rw [e1]
    have a1 := two_mul_nsq_hi_le (p := InW e) (loc k φ)
    have a2 := qMass_mono (p := InW e) (norm_loc_le (k := k) φ)
    have a3 := nsq_nonneg (hiPart (InW e) (loc k φ))
    unfold nsq at a1 a3
    linarith
  have h4 : (4 * Δ * Fintype.card W / U) ^ 2 * nsq (loc k φ) ≤ (4 * Δ * Fintype.card W / U) ^ 2 := by
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← hn]; exact nsq_loc_le φ
  have h5 : nsq (fun S => φ S - lift e g (ens e k g (Rot.rotE s₁ G₁ U) φ) S) ≤
      3 * (∑ S, ‖φ S - loc k φ S‖ ^ 2 + ∑ S, ‖loc k φ S - loPart (InW e) (loc k φ) S‖ ^ 2 +
        ∑ S, ‖loPart (InW e) (loc k φ) S - lift e g (ens e k g (Rot.rotE s₁ G₁ U) φ) S‖ ^ 2) := by
    unfold nsq
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    refine le_trans ?_ (sq_add_three _ _ _)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (loPart (InW e) (loc k φ) S) _).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (loc k φ S) _) le_rfl)
  linarith

variable (h₁ : ∀ x y, G.Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y)
  (h₂ : ∀ x y, G.Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔ G₂.Adj x y)

include h₁ in
lemma inF_comp (φ : Conf V → ℂ) : inF (glue (orb e) s₁ s₂) G (InW e) U (loc k φ) =
    ∑ i : Reg X, qf (hubMat s₁ G₁ U) (comp e k φ i) := by
  rw [inF_eq e h₁ s₁ s₂ U, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [qf_part]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1

/-- The energy error of the ensemble. -/
def ensErr (Δ : ℕ) (r U l κ K C n cs q z : ℝ) : ℝ :=
  4 * Δ * (3 * r ^ 2) * (n / U + U / 4 * q + z) + l * q + 2 * (κ * (2 * cs) + K * (4 * Δ) * q) +
    (C / U + C * n / U ^ 2)

set_option maxHeartbeats 600000 in
include h₁ h₂ in
/-- The ensemble has almost the energy allowed by the pinned vector. -/
theorem ens_energy (hG : DegLe G Δ) (hG₁ : DegLe G₁ Δ) (hU : 64 * ((Δ : ℝ) + 1) ≤ U)
    (hn : 1024 * ((Δ : ℝ) + 1) ^ 2 * Fintype.card W ≤ U ^ 2) (hC : 0 ≤ C)
    (hUC : 2 * (C / U) + 3 * Δ ≤ 5 * U / 8) (hW : 1 ≤ Fintype.card W)
    (hk : Profile G (InW e) D k r) (hg : VacGauge s₁ t G₁ g) (hR : RotData s₁ G₁ U C R)
    {P : Conf V → ℝ} {l : ℝ} (hl : 0 ≤ l) (hP : ∀ S, -(l * dp (InW e) S) ≤ P S)
    {κ K : ℝ} (hκ : 0 < κ) (hK : 1 / 2 ≤ K) (h4 : 1 ≤ 4 * κ * K)
    {φ : Conf V → ℂ} (hφ1 : nsq φ = 1) {E Y : ℝ}
    (hφ : enF (glue (orb e) s₁ s₂) G U P φ = E)
    (hmin : E * nsq (fun S => cut₂ k S • φ S) ≤
      enF (glue (orb e) s₁ s₂) G U P (fun S => cut₂ k S • φ S))
    (hE : E ≤ eFree G₂ U + U / 2 + Y - l)
    (hY : Y ≤ bot (tjMat t G₁ (4 / U)) (fun η => (holes η).card = 1) + U / 4) (hY' : Y ≤ U / 8) :
    nsq (ens (X := X) e k g R φ) ≤ 1 ∧
    qf (tjMat t G₁ (4 / U)) (ens (X := X) e k g R φ) ≤ Y * nsq (ens (X := X) e k g R φ) +
      ensErr Δ r U l κ K C (Fintype.card W) (cutSize G (InW e)) (qMass (InW e) φ)
        (zMass (InW e) D φ) := by
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hU0 : 0 < U := by linarith
  set s := glue (orb e) s₁ s₂ with hs
  set q := qMass (InW e) φ with hq
  set z := zMass (InW e) D φ with hz
  set χ := loc k φ with hχ
  have hq0 : 0 ≤ q := qMass_nonneg φ
  have hz0 : 0 ≤ z := zMass_nonneg _ _ φ
  have hω1 : nsq χ ≤ 1 := by rw [← hφ1]; exact nsq_loc_le φ
  have hω0 : 0 ≤ nsq χ := nsq_nonneg _
  have hqχ : qMass (InW e) χ ≤ q := qMass_mono (norm_loc_le φ)
  have hqχ0 : 0 ≤ qMass (InW e) χ := qMass_nonneg χ
  -- localization
  have hloc : enF s G U P χ ≤ E * nsq χ + 4 * Δ * (3 * r ^ 2) *
      (((Finset.univ.filter (InW e)).card : ℝ) / U * nsq φ + U / 4 * q + z) := by
    refine localized_energy (p := InW e) hG (by linarith) (by positivity) (cut₁ k) (cut₂ k) (cut_sq k)
      (NoPin D) ?_ ?_ (by rw [hφ, hφ1, mul_one]) hmin
    · intro b S hb hS
      refine (cut_change k (G.ne_of_adj hb) hS).trans ?_
      split_ifs with ht
      · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have := hk.step _ _ hb.symm
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      · have e1 : k b.1.1 = 0 := by by_contra h; exact ht (Or.inl (hk.supp _ h))
        have e2 : k b.1.2 = 0 := by by_contra h; exact ht (Or.inr (hk.supp _ h))
        rw [e1, e2]; norm_num
    · intro b S hb hS a1 a2 a3
      exact cut_moves hk hb hS a1 a2 a3
  have hcardW : ((Finset.univ.filter (InW e)).card : ℝ) = Fintype.card W := by
    rw [Finset.card_filter, Nat.cast_sum, sum_split e]
    simp
  rw [hcardW, hφ1, mul_one] at hloc
  -- the energy inside
  have hcross : hopE s (ECross G (InW e)) χ ≤ 2 * (κ * (2 * cutSize G (InW e)) + K * (4 * Δ) * q) := by
    refine (cross_le hG hκ hK h4 ?_).trans ?_
    · intro b S hb hS c1 c2
      refine cut_cross hk hb hS ?_ ?_
      · intro h0; exact c1 (by rw [hχ]; unfold loc; rw [h0, zero_smul])
      · intro h0; exact c2 (by rw [hχ]; unfold loc; rw [h0, zero_smul])
    · have a1 : κ * (2 * cutSize G (InW e)) * nsq χ ≤ κ * (2 * cutSize G (InW e)) :=
        mul_le_of_le_one_right (by positivity) hω1
      have a2 : K * (4 * Δ) * qMass (InW e) χ ≤ K * (4 * Δ) * q :=
        mul_le_mul_of_nonneg_left hqχ (by have : 0 ≤ K := by linarith
                                          positivity)
      linarith
  have hin := inF_le (s := s) (G := G) (U := U) (P := P) (outF_lower e h₂ s₁ s₂ U) hl hP χ
  -- lower bound inside, component by component
  have hlow : ∑ i : Reg X, qf (hubMat s₁ G₁ U) (comp e k φ i) = inF s G (InW e) U χ :=
    (inF_comp e h₁ φ).symm
  have hterm := fun i : Reg X => vac_lower hg hG₁ hR hU hn hUC hW (comp_vac e hk φ i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [hlow] at hsum
  set T := bot (tjMat t G₁ (4 / U)) (fun η => (holes η).card = 1) with hT
  set a := ∑ i : Reg X, nsq (onePart (comp e k φ i)) with ha
  set b := ∑ i : Reg X, nsq (restPart (comp e k φ i)) with hb
  have hu : nsq (ens (X := X) e k g R φ) = ∑ i : Reg X, nsq (oneVac g R (onePart (comp e k φ i))) :=
    nsq_euclid _
  have hqu : qf (tjMat t G₁ (4 / U)) (ens (X := X) e k g R φ) =
      ∑ i : Reg X, qf (tjMat t G₁ (4 / U)) (oneVac g R (onePart (comp e k φ i))) := qf_euclid _ _
  set c := nsq (ens (X := X) e k g R φ) with hc
  have hab : nsq χ = a + b := by
    rw [hχ, nsq_comp e, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => nsq_one_rest _
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => nsq_nonneg _
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => nsq_nonneg _
  have hca : c ≤ a := by
    rw [hu, ha]
    exact Finset.sum_le_sum fun i _ => (local_lower hg hG₁ hR hU0 hUC hW (onePart_supp _)).1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [← hqu, ← ha, ← hb, ← hu] at hsum
  refine ⟨by linarith, ?_⟩
  set er := C / U + C * Fintype.card W / U ^ 2 with her
  have her0 : 0 ≤ er := by positivity
  have k1 : E * nsq χ ≤ (eFree G₂ U + U / 2 + Y - l) * nsq χ := mul_le_mul_of_nonneg_right hE hω0
  have k2 : l * qMass (InW e) χ ≤ l * q := mul_le_mul_of_nonneg_left hqχ hl
  have k3 : er * a ≤ er := mul_le_of_le_one_right her0 (by linarith)
  have k4 : 0 ≤ (T + U / 4 - Y) * (a - c) := mul_nonneg (by linarith) (by linarith)
  have k5 : 0 ≤ (U / 8 - Y) * b := mul_nonneg (by linarith) hb0
  unfold ensErr
  rw [← her]
  rw [hab] at hin k1 hloc
  linarith

end Ensemble

end HubbardCoexistence.Phys.Pin
