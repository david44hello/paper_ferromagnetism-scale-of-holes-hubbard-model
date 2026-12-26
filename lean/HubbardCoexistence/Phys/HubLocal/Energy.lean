-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.HubLocal.Ensemble
import Mathlib

/-!
# Energies of the projected ensemble of a Hubbard ground vector

The lower bound of Lemma 4.1 for a given state instead of the minimal energy.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.HubLocal

open Compare
open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : TJConf V → ℝ}

/-- The rotation has the rotated form of Lemma 4.1. -/
theorem rotData_rotE (s : SignRule (V × Fin 2)) {Δ : ℕ} (hG : DegLe G Δ) {U : ℝ} (hU : 1 ≤ U) :
    RotData s G U (Rot.rotC Δ) (Rot.rotE s G U) := by
  refine ⟨Rot.nsq_rotE s G U, fun m n ψ => ?_, fun m ψ hψ => ?_⟩
  · refine Rot.suppOn_rotE s G U _ (fun ε b c h => ?_) ψ
    rw [Rot.tagValid_hopMap_iff h, Rot.card_electrons_hopMap h]
  · have hφ : SuppOn (TagValid m) (Rot.rotE s G U ψ) :=
      (Rot.suppOn_rotE s G U _ (fun ε b c h => Rot.tagValid_hopMap_iff h) ψ).mp hψ
    have h1 : qf (tagMat s G U) (Rot.rotE s G U ψ) = _ :=
      Rot.qf_congr_on (fun c' c hc => Rot.tagMat_eq s G U c' c hc.2) hφ
    have h2 : qf (tagV0 s G) ψ = Rot.bf (Rot.Vop s G 0) ψ ψ :=
      Rot.qf_congr_on (fun c' c hc => Rot.tagV0_eq s G c' c hc.2) hψ
    have h3 : Rot.bf (Rot.exchM s G) ψ ψ = 4 * qf (fockExchange s G) ψ := by
      rw [← Rot.qf_eq_bf, ← qf_mul_mat]
      unfold qf
      exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by rw [Rot.exchM_eq]
    have h4 := Rot.rotated_form s hG hU ψ
    have h5 : ∀ c : TagConf V, ((Finset.univ.filter fun z => Rot.Dbl z c).card : ℝ) = doublons c.2 := by
      intro c
      unfold doublons Rot.Dbl
      congr!
    have h6 : (4 / U * qf (fockExchange s G) ψ : ℝ) = U⁻¹ * (4 * qf (fockExchange s G) ψ) := by
      ring
    rw [h1, h2, h6, ← h3, ← Rot.bf_onsite]
    simp only [Rot.udef_eq, ← h5]
    exact h4

/-- The projected energy of the pullback of a vector without marks. -/
lemma qf_pull_le (hg : IsLocalGauge G g) {J : ℝ} (hJ : 0 ≤ J) {χ : TagConf V → ℝ}
    (hχ : SuppOn (fun c => c.1 = ∅) χ) :
    qf (pullM g (tjMat (stdSign V) G J)) χ ≤
      qf (fun c' c => tagMark (stdSign (V × Fin 2)) G (markAll c') (markAll c)) χ -
        J * qf (fockExchange (stdSign (V × Fin 2)) G) χ := by
  have h := qf_tj_pullVec (vacGauge_of_local hg) hJ (χ := push markAll χ)
    (suppOn_push fun c _ => marksOK_markAll c)
  rw [qf_push, qf_push, ← qf_fockExchange_hub hχ] at h
  refine le_trans (le_of_eq ?_) h
  unfold pullVec
  rw [qf_push_reg, qf_push]
  rfl

lemma card_empties_of {h : ℕ} (hh : h ≤ Fintype.card V) {c : TagConf V}
    (hc : c.2.card = Fintype.card V - h) : (empties c.2).card = h + doublons c.2 := by
  have := card_add_empties c.2
  omega

/-- The lower bound for the energy of a rotated real vector. -/
lemma state_lower (hg : IsLocalGauge G g) {Δ : ℕ} (hG : DegLe G Δ) {U C : ℝ} (hU : 0 < U)
    {W : (TagConf V → ℝ) ≃ₗ[ℝ] (TagConf V → ℝ)} (hW : RotData (stdSign (V × Fin 2)) G U C W) {h : ℕ}
    (hh : h ≤ Fintype.card V) {χ : TagConf V → ℝ}
    (hs : SuppOn (fun c : TagConf V => TagValid 0 c ∧ c.2.card = Fintype.card V - h) χ) :
    qf (pullM g (tjMat (stdSign V) G (4 / U))) χ +
        (7 * U / 8 - 2 * Δ - 2 * (C / U)) * ∑ c, (doublons c.2 : ℝ) * χ c ^ 2 ≤
      qf (tagMat (stdSign (V × Fin 2)) G U) (W χ) - U * h / 2 * nsq χ +
        (C / U * h + C * Fintype.card V / U ^ 2) * nsq χ := by
  have hs0 : SuppOn (fun c : TagConf V => c.1 = ∅) χ :=
    suppOn_mono hs fun c hc => Finset.card_eq_zero.mp hc.1.1
  have hf := (abs_le.mp (hW.form 0 χ (suppOn_mono hs fun c hc => hc.1))).1
  have hV := (abs_le.mp (qf_tagV0_hub (s := stdSign (V × Fin 2)) hG hs0)).1
  have hT := qf_pull_le hg (J := 4 / U) (by positivity) hs0
  set M := ∑ c, (doublons c.2 : ℝ) * χ c ^ 2 with hMdef
  have hdef : ∑ c, (defects c.2 : ℝ) * χ c ^ 2 = h * nsq χ + 2 * M := by
    rw [sum_congr_supp (w' := fun c => (h : ℝ) + 2 * doublons c.2) hs
      (fun c hc => by rw [defects_physical, card_empties_of hh hc.2]; push_cast; ring)]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← nsq_real, hMdef, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring
  have hu : ∑ c, (udef c : ℝ) * χ c ^ 2 = h * nsq χ + 2 * M := by
    rw [← hdef]
    exact sum_congr_supp hs0 fun c hc => by rw [udef_unmarked hc]
  have he : ∑ c, U / 2 * defects c.2 * χ c ^ 2 = U / 2 * (h * nsq χ + 2 * M) := by
    rw [← hdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [he, hu] at hf
  have e : (C / U * h + C * Fintype.card V / U ^ 2) * nsq χ =
      C / U * (h * nsq χ) + C * Fintype.card V / U ^ 2 * nsq χ := by ring
  rw [e]
  linarith

/-! ### The energy and the norm of a Fock vector on tagged configurations -/

lemma nsq_lift (ψ : Fock (V × Fin 2)) : nsq (lift ψ) = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold nsq
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ∅]
  · exact Finset.sum_congr rfl fun S _ => by simp [lift]
  · intro Y _ hY
    exact Finset.sum_eq_zero fun S _ => by simp [lift, hY]
  · simp

lemma qf_tagMat_lift (U : ℝ) (ψ : Fock (V × Fin 2)) :
    qf (tagMat (stdSign (V × Fin 2)) G U) (lift ψ) = expect (hubbardOp G U) ψ := by
  have h1 : ⟪ψ, hubbardOp G U ψ⟫_ℂ = cf (tagMat (stdSign (V × Fin 2)) G U) (lift ψ) := by
    have h2 : cf (tagMat (stdSign (V × Fin 2)) G U) (lift ψ) =
        ∑ c', starRingEnd ℂ (lift ψ c') *
          ∑ c, (tagMat (stdSign (V × Fin 2)) G U c' c : ℂ) * lift ψ c := by
      unfold cf
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h2, sum_lift (fun c' a => starRingEnd ℂ a *
      ∑ c, (tagMat (stdSign (V × Fin 2)) G U c' c : ℂ) * lift ψ c) fun c => by simp, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [sum_lift (fun c a => (tagMat (stdSign (V × Fin 2)) G U (∅, S') c : ℂ) * a) fun c => by simp,
      RCLike.inner_apply, mul_comm, hubbardOp_apply]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hubMat_eq]
    rfl
  unfold expect
  rw [h1]
  exact (cf_re _ _).symm

/-! ### The ensemble of a ground vector -/

/-- What the pullback of a rotated vector provides. -/
structure IsPull (g : TJConf V → ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (U : ℝ) (h : ℕ)
    (err : ℝ) (ψ : Fock (V × Fin 2)) (X : TagConf V → ℂ) : Prop where
  marks : SuppOn (fun c => c.1 = ∅) X
  re_eq : reV (lift ψ) = Rot.rotE (stdSign (V × Fin 2)) G U (reV X)
  im_eq : imV (lift ψ) = Rot.rotE (stdSign (V × Fin 2)) G U (imV X)
  norm : nsq X = 1
  supp : ∀ T, SuppOn (fun η => (holes η).card = h + T.card) (ens g X T)
  total : ∑ T, nsq (ens g X T) = 1
  dbl : ∑ T : Conf V, (T.card : ℝ) * nsq (ens g X T) = ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2
  low : (∑ T, qf (tjMat (stdSign V) G (4 / U)) (ens g X T)) ≤
    ∑ T : Conf V, eTJ G (4 / U) (h + T.card) * nsq (ens g X T) + err
  high : (∑ T : Conf V, (qf (tjMat (stdSign V) G (4 / U)) (ens g X T) + Δ * T.card * nsq (ens g X T))) ≤
    eTJ G (4 / U) h + err
  few : (∑ T : Conf V, (T.card : ℝ) * nsq (ens g X T)) ≤ err

theorem exists_pull (hg : IsLocalGauge G g) {Δ : ℕ} (hG : DegLe G Δ) {U : ℝ} (hU : 1 ≤ U)
    (hUC : 3 * Δ + 1 + 2 * (Rot.rotC Δ / U) ≤ 7 * U / 8) {h : ℕ} (hh : h ≤ Fintype.card V) {B : ℝ}
    {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ electronSector (V × Fin 2) (Fintype.card V - h)) (hn : ‖ψ‖ = 1)
    (hE : expect (hubbardOp G U) ψ ≤ U * h / 2 + eTJ G (4 / U) h + B) :
    ∃ X, IsPull g G Δ U h (Rot.rotC Δ / U * h + Rot.rotC Δ * Fintype.card V / U ^ 2 + B) ψ X := by
  have hU0 : 0 < U := by linarith
  set s := stdSign (V × Fin 2) with hs
  set C := Rot.rotC Δ with hC
  set W := Rot.rotE s G U with hWdef
  have hW : RotData s G U C W := rotData_rotE s hG hU
  set P : TagConf V → Prop := fun c => TagValid 0 c ∧ c.2.card = Fintype.card V - h with hP
  have hP0 : ∀ c, P c → c.1 = ∅ := fun c hc => Finset.card_eq_zero.mp hc.1.1
  have hlift : SuppOn P (lift ψ) := by
    intro c hc
    unfold lift
    split_ifs with h0
    · refine hψ c.2 fun h1 => hc ⟨⟨by rw [h0]; rfl, by simp [h0]⟩, h1⟩
    · rfl
  let X : TagConf V → ℂ := fun c => ⟨W.symm (reV (lift ψ)) c, W.symm (imV (lift ψ)) c⟩
  have hre : reV X = W.symm (reV (lift ψ)) := rfl
  have him : imV X = W.symm (imV (lift ψ)) := rfl
  have hre' : reV (lift ψ) = W (reV X) := by rw [hre, LinearEquiv.apply_symm_apply]
  have him' : imV (lift ψ) = W (imV X) := by rw [him, LinearEquiv.apply_symm_apply]
  have hsr : SuppOn P (reV X) :=
    (hW.supp 0 _ _).mpr (by rw [← hre']; exact fun c hc => by simp [reV, hlift c hc])
  have hsi : SuppOn P (imV X) :=
    (hW.supp 0 _ _).mpr (by rw [← him']; exact fun c hc => by simp [imV, hlift c hc])
  have hsX : SuppOn P X := fun c hc => Complex.ext (hsr c hc) (hsi c hc)
  have hX0 : SuppOn (fun c => c.1 = ∅) X := fun c hc => hsX c fun h => hc (hP0 c h)
  have hnX : nsq X = 1 := by
    rw [nsq_reim, ← hW.norm (reV X), ← hW.norm (imV X), ← hre', ← him', ← nsq_reim, nsq_lift, hn, one_pow]
  have hsupp : ∀ T, ∀ η, ens g X T η ≠ 0 → (holes η).card = h + T.card ∧ h + T.card ≤ Fintype.card V := by
    intro T η hη
    obtain ⟨c, rfl, rfl, h3⟩ := ens_support hη
    have hc : P c := by
      by_contra hc; exact h3 (hsX c hc)
    have h4 := card_empties_of hh hc.2
    rw [holes_fillC, card_regC, h4]
    refine ⟨rfl, ?_⟩
    rw [← h4]
    exact Finset.card_le_univ _
  have hsuppT : ∀ T, SuppOn (fun η => (holes η).card = h + T.card) (ens g X T) := fun T η hη => by
    by_contra h0; exact hη (hsupp T η h0).1
  have htot : ∑ T, nsq (ens g X T) = 1 := by
    have := sum_weight_ens hg (fun _ => 1) hX0
    simp only [one_mul] at this
    exact this.trans hnX
  set M := ∑ c, (doublons c.2 : ℝ) * ‖X c‖ ^ 2 with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => by positivity
  have hdbl : ∑ T : Conf V, (T.card : ℝ) * nsq (ens g X T) = M := by
    have h1 := sum_weight_ens hg (fun η => ((holes η).card : ℝ) - h) hX0
    have h2 : ∑ T : Conf V, (T.card : ℝ) * nsq (ens g X T) =
        ∑ T, ∑ η, (((holes η).card : ℝ) - h) * ‖ens g X T η‖ ^ 2 := by
      refine Finset.sum_congr rfl fun T _ => ?_
      unfold nsq
      rw [Finset.mul_sum]
      refine sum_weight_congr (hsuppT T) fun η hη => ?_
      rw [hη]; push_cast; ring
    rw [h2, h1]
    refine sum_weight_congr hsX fun c hc => ?_
    rw [holes_fillC, card_empties_of hh hc.2]
    push_cast; ring
  -- the energy
  have h1 := state_lower hg hG hU0 hW hh hsr
  have h2 := state_lower hg hG hU0 hW hh hsi
  rw [← hre'] at h1
  rw [← him'] at h2
  have hMsplit : M = ∑ c, (doublons c.2 : ℝ) * reV X c ^ 2 + ∑ c, (doublons c.2 : ℝ) * imV X c ^ 2 :=
    sum_weight_reim _ _
  have hEsplit : expect (hubbardOp G U) ψ = qf (tagMat s G U) (reV (lift ψ)) +
      qf (tagMat s G U) (imV (lift ψ)) := by rw [← qf_tagMat_lift, qf_reim]
  have hnsplit : nsq (reV X) + nsq (imV X) = 1 := by rw [← nsq_reim, hnX]
  set κ : ℝ := 7 * U / 8 - 2 * Δ - 2 * (C / U) with hκ
  set A : ℝ := C / U * h + C * Fintype.card V / U ^ 2 with hA
  have hmain : ∑ T, qf (tjMat (stdSign V) G (4 / U)) (ens g X T) + κ * M ≤ eTJ G (4 / U) h + (A + B) := by
    rw [sum_qf_ens, hMsplit]
    have e1 : U * h / 2 * nsq (reV X) + U * h / 2 * nsq (imV X) = U * h / 2 := by
      rw [← mul_add, hnsplit, mul_one]
    have e2 : A * nsq (reV X) + A * nsq (imV X) = A := by rw [← mul_add, hnsplit, mul_one]
    rw [mul_add]
    linarith
  have hκ1 : (Δ : ℝ) + 1 ≤ κ := by rw [hκ]; linarith
  have hκM : (Δ + 1) * M ≤ κ * M := mul_le_mul_of_nonneg_right hκ1 hM0
  have hfill : eTJ G (4 / U) h ≤ ∑ T : Conf V, eTJ G (4 / U) (h + T.card) * nsq (ens g X T) + Δ * M := by
    rw [← hdbl, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc eTJ G (4 / U) h = ∑ T, eTJ G (4 / U) h * nsq (ens g X T) := by
          rw [← Finset.mul_sum, htot, mul_one]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun T _ => ?_
          by_cases h0 : ens g X T = 0
          · simp [h0, nsq]
          · obtain ⟨η, hη⟩ := Function.ne_iff.mp h0
            have h3 := tj_fill_many (G := G) (stdSign V) hG (J := 4 / U) (by positivity) h T.card
              (hsupp T η hη).2
            have h4 := mul_le_mul_of_nonneg_right h3 (nsq_nonneg (ens g X T))
            unfold eTJ
            linarith
  have hbot : ∑ T : Conf V, eTJ G (4 / U) (h + T.card) * nsq (ens g X T) ≤
      ∑ T, qf (tjMat (stdSign V) G (4 / U)) (ens g X T) :=
    Finset.sum_le_sum fun T _ => bot_mul_nsq_le _ _ (hsuppT T)
  refine ⟨X, hX0, hre', him', hnX, hsuppT, htot, hdbl, ?_, ?_, ?_⟩
  · linarith
  · rw [Finset.sum_add_distrib]
    have : ∑ T : Conf V, (Δ : ℝ) * T.card * nsq (ens g X T) = Δ * M := by
      rw [← hdbl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [this]
    linarith
  · rw [hdbl]
    linarith

end HubbardCoexistence.Phys.HubLocal
