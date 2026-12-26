-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Observables
public import HubbardCoexistence.Phys.Localize
public import HubbardCoexistence.Phys.BallTrial
import Mathlib

/-!
# A trial state for the pinned Hubbard model (Sections 6.3 and 7.1)

One vacancy in the pinned set `D`, no doubly occupied site there, and a half-filled ground state outside. The
pin has its full strength on this state.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Compare Tensor

section Matrix

variable {W : Type*} [Fintype W] [DecidableEq W] {s : SignRule (W × Fin 2)} {t : SignRule W}
  {G : SimpleGraph W} [DecidableRel G.Adj] {g : TJConf W → ℝ}

/-- The Hubbard matrix on one-vacancy configurations without doubly occupied sites. -/
lemma hubMat_emb (hg : VacGauge s t G g) (U : ℝ) {η' η : TJConf W} (h' : (holes η').card = 1)
    (h : (holes η).card = 1) : hubMat s G U (emb η') (emb η) =
      (if η' = η then U / 2 else 0) + g η' * g η * tjHopMat t G η' η := by
  have hu : ∀ ζ : TJConf W, udef (unmarked (emb ζ)) = (holes ζ).card := fun ζ => by
    rw [udef_unmarked rfl]; exact defects_emb ζ
  have h1 : tagMat s G U (unmarked (emb η')) (unmarked (emb η)) =
      (if unmarked (emb η') = unmarked (emb η) then U / 2 * (defects (emb η) : ℝ) else 0) +
        tagHop s G (unmarked (emb η')) (unmarked (emb η)) := by
    rw [tagMat, tagHop, sub_eq_add_neg]
    rfl
  have h2 : tagHop s G (unmarked (emb η')) (unmarked (emb η)) =
      tagV0 s G (unmarked (emb η')) (unmarked (emb η)) := by
    unfold tagV0
    rw [ite_eq_left (by rw [hu, hu, h', h])]
  have h3 : stepMat s G DoubStep (unmarked (emb η')) (unmarked (emb η)) = 0 := by
    unfold stepMat
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun σ _ =>
      ite_eq_right ?_
    rintro ⟨-, h4, -, -, -, h5, -⟩
    have a1 := (Phys.mem_emb _ _ _).mp h4
    have a2 := (Phys.mem_emb _ _ _).mp h5
    rw [a1] at a2
    exact fin2_ne σ (Option.some.inj a2).symm
  rw [hubMat_eq, h1, h2, tagV0_hub s G rfl rfl, h3, add_zero, markAll_unmarked_emb, markAll_unmarked_emb,
    tagMark_pull hg (marksOK_markHoles η) (marksOK_markHoles η'), tagReg_markHoles, tagReg_markHoles,
    ite_eq_left rfl, pullSign_markHoles, pullSign_markHoles, tagFill_markHoles, tagFill_markHoles,
    defects_emb, h]
  congr 1
  refine if_congr ⟨fun e => unmarked_emb_injective e, fun e => by rw [e]⟩ (by norm_num) rfl

/-- One vacancy and no doubly occupied site. -/
def OneVacConf (S : Conf W) : Prop := ∃ η : TJConf W, (holes η).card = 1 ∧ emb η = S

/-- Energy of one vacancy without doubly occupied sites. -/
lemma bot_oneVac_le (hb : Bipartite G) (s : SignRule (W × Fin 2)) (U c : ℝ) (hW : 1 ≤ Fintype.card W) :
    bot (fun S' S => hubMat s G U S' S + if S' = S then c else 0) OneVacConf ≤
      U / 2 + c + eTJ G 0 1 := by
  obtain ⟨g, hg⟩ := exists_vacGauge G hb s (stdSign W)
  obtain ⟨w, h1, h2, h3⟩ := exists_minimizer (tjMat (stdSign W) G 0) (exists_holes hW)
  have hinj : ∀ a b : TJConf W, a ≠ b → emb a = emb b → ⟪g a * w a, g b * w b⟫_ℝ = 0 :=
    fun a b hab he => absurd (emb_injective he) hab
  have hs : SuppOn (OneVacConf (W := W)) (push emb fun η => g η * w η) := by
    refine suppOn_push fun η hη => ⟨η, ?_, rfl⟩
    by_contra hc
    exact hη (by rw [h1 η hc, mul_zero])
  have hn : nsq (push emb fun η => g η * w η) = 1 := by
    rw [nsq_push _ _ hinj, ← h2, nsq_real, nsq_real]
    exact Finset.sum_congr rfl fun η _ => by rw [mul_pow, sq (g η), hg.sq, one_mul]
  have hq : qf (fun S' S => hubMat s G U S' S + if S' = S then c else 0) (push emb fun η => g η * w η) =
      U / 2 + c + eTJ G 0 1 := by
    rw [qf_push]
    have hsupp : SuppOn (fun η => (holes η).card = 1) fun η => g η * w η := fun η hη => by
      beta_reduce
      rw [h1 η hη, mul_zero]
    rw [qf_congr_supp (B := fun η' η => (if η' = η then U / 2 + c else 0) +
      g η' * g η * tjHopMat (stdSign W) G η' η) hsupp fun η' η a' a => by
        rw [hubMat_emb hg U a' a]
        by_cases e : η' = η
        · subst e; simp; ring
        · have : emb η' ≠ emb η := fun h => e (emb_injective h)
          simp [e, this]]
    rw [qf_add_mat, qf_gauge (tjHopMat (stdSign W) G) g fun η => g η * w η]
    have e1 : (fun η => g η * (g η * w η)) = w := by
      funext η; rw [← mul_assoc, hg.sq, one_mul]
    have e2 : tjMat (stdSign W) G 0 = tjHopMat (stdSign W) G := by
      funext η' η; unfold tjMat; ring
    rw [e1, ← e2, h3]
    congr 1
    rw [qf_diag (fun _ => U / 2 + c), ← Finset.mul_sum]
    have : ∑ η, ‖g η * w η‖ ^ 2 = 1 := by
      rw [← h2, nsq_real]
      exact Finset.sum_congr rfl fun η _ => by
        rw [Real.norm_eq_abs, sq_abs, mul_pow, sq (g η), hg.sq, one_mul]
    rw [this, mul_one]
  have := bot_mul_nsq_le_real (fun S' S => hubMat s G U S' S + if S' = S then c else 0) _ hs
  rwa [hn, mul_one, hq] at this

omit [Fintype W] in
lemma occ_emb [Fintype W] (η : TJConf W) (w : W) : occ w (emb η) = if η w = none then 0 else 1 := by
  unfold occ
  simp_rw [Phys.mem_emb]
  cases h : η w with
  | none => simp
  | some σ => simp

lemma sum_deficit_emb (η : TJConf W) : ∑ w, (1 - occ w (emb η)) = (holes η).card := by
  unfold holes
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [occ_emb]
  split_ifs <;> norm_num

end Matrix

section Graph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The pinned Hubbard matrix. -/
def pinMat (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U l : ℝ) (D : Finset V)
    (S' S : Conf V) : ℝ :=
  hubMat s G U S' S + if S' = S then -l * ∑ x ∈ D, (1 - occ x S) else 0

lemma bot_pinMat_sign (s s' : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U l : ℝ)
    (D : Finset V) (P : Conf V → Prop) : bot (pinMat s G U l D) P = bot (pinMat s' G U l D) P := by
  obtain ⟨γ, hγ, hhop⟩ := hopAmp_gauge s s'
  refine bot_congr (Equiv.refl _) γ hγ (fun _ => Iff.rfl) fun S' S _ _ => ?_
  change pinMat s' G U l D S' S = γ S' * γ S * pinMat s G U l D S' S
  unfold pinMat
  rw [hubMat_gauge hγ hhop, mul_add]
  congr 1
  split_ifs with h
  · subst h; rw [hγ, one_mul]
  · rw [mul_zero]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop) [DecidablePred p]

/-- Product trial: one vacancy in `p` and a half-filled exterior. -/
lemma pinned_split_upper (hb : Bipartite G) (U l : ℝ) (D : Finset V) (hD : ∀ x, x ∈ D ↔ p x)
    (h1 : 1 ≤ Fintype.card {x // p x}) :
    bot (pinMat (stdSign (V × Fin 2)) G U l D) (fun S => S.card = Fintype.card V - 1) ≤
      U / 2 - l + eTJ (subGraph G p) 0 1 +
        eHub (subGraph G fun x => ¬p x) U (Fintype.card {x // ¬p x}) := by
  let E := Equiv.sumCompl p
  have hone := bot_oneVac_le (subGraph_bipartite G p hb) (stdSign _) U (-l) h1
  refine le_trans ?_ (add_le_add (hone.trans (le_of_eq (by ring))) le_rfl)
  unfold eHub
  rw [bot_pinMat_sign (stdSign (V × Fin 2)) (glue (orb E) (stdSign _) (stdSign _))]
  have hcV := Localize.card_split p
  refine bot_le_bot_add (joinS (orb E)) (fun _ _ _ _ h => (joinS_inj (orb E)).mp h) ?_ ?_
    (fun ψ => le_rfl) ?_ ?_
  · obtain ⟨η, hη⟩ := exists_holes h1
    exact ⟨emb η, η, hη, rfl⟩
  · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset ({x // ¬p x} × Fin 2))) (n := Fintype.card {x // ¬p x})
      (by simp; omega)
    exact ⟨S, hS⟩
  · rintro S' T' S T ⟨η', hη', rfl⟩ hT' ⟨η, hη, rfl⟩ hT
    unfold pinMat
    have c1 := Phys.card_emb η'
    have c2 := Phys.card_emb η
    rw [hubMat_joinS E (G₁ := subGraph G p) (G₂ := subGraph G fun x => ¬p x) (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) _ _ U (by omega) (hT'.trans hT.symm)]
    have hdef : ∑ x ∈ D, (1 - occ x (joinS (orb E) (emb η) T)) = 1 := by
      have e1 : ∑ x ∈ D, (1 - occ x (joinS (orb E) (emb η) T)) =
          ∑ x : V, if p x then 1 - occ x (joinS (orb E) (emb η) T) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp [hD]
      rw [e1, sum_split E]
      have e2 : ∀ w : {x // p x}, (if p (E (Sum.inl w)) then
          1 - occ (E (Sum.inl w)) (joinS (orb E) (emb η) T) else 0) = 1 - occ w (emb η) := by
        intro w
        rw [ite_eq_left (by simpa [E] using w.2)]
        congr 1
        unfold occ
        refine Finset.sum_congr rfl fun σ _ => if_congr ?_ rfl rfl
        rw [orb_inl, inl_mem_joinS]
      have e3 : ∀ x : {x // ¬p x}, (if p (E (Sum.inr x)) then
          1 - occ (E (Sum.inr x)) (joinS (orb E) (emb η) T) else 0) = 0 := by
        intro x
        exact ite_eq_right (by simpa [E] using x.2)
      simp_rw [e2, e3]
      rw [sum_deficit_emb, hη]; simp
    rw [hdef]
    unfold prodMat
    by_cases a1 : emb η' = emb η <;> by_cases a2 : T' = T
    · simp [a1, a2]; ring
    · simp [a1, a2, joinS_inj]
    · simp [a1, a2, joinS_inj]
    · simp [a1, a2, joinS_inj]
  · rintro S T ⟨η, hη, rfl⟩ hT
    have c2 := Phys.card_emb η
    rw [card_joinS, hT]
    omega

/-- Upper bound for the pinned energy with one missing electron. -/
theorem pinned_trial (Δ K : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (p : V → Prop) [DecidablePred p] (D : Finset V) (U l : ℝ),
      DegLe G Δ → Bipartite G → StepCover G K → U₀ ≤ U → (∀ x, x ∈ D ↔ p x) →
      1 ≤ Fintype.card {x // p x} →
      bot (pinMat (stdSign (V × Fin 2)) G U l D) (fun S => S.card = Fintype.card V - 1) ≤
        eFree G U + U / 2 - l + eTJ (subGraph G p) 0 1 + 4 / U * exMax (subGraph G p) +
          C * (cutSize G p / U + Fintype.card {x // p x} / U ^ 2) := by
  obtain ⟨C₁, hC₁, hfree⟩ := Localize.eFree_split Δ
  obtain ⟨U₁, C₂, hU₁, hC₂, hdens⟩ := density_tag Δ
  obtain ⟨U₂, hU₂, hhalf⟩ := free_eq_half Δ K
  refine ⟨max U₁ U₂, C₁ + C₂, lt_max_of_lt_left hU₁, by positivity, ?_⟩
  intro V _ _ G _ p _ D U l hG hb hK hU hD h1
  have hU1 : U₁ ≤ U := (le_max_left _ _).trans hU
  have hU2 : U₂ ≤ U := (le_max_right _ _).trans hU
  have hU0 : 0 < U := hU₁.trans_le hU1
  have a1 := pinned_split_upper G p hb U l D hD h1
  have a2 := hhalf _ (subGraph G fun x => ¬p x) U (subGraph_degLe G _ hG)
    (subGraph_stepCover G _ hK) (subGraph_bipartite G _ hb) hU2
  have a3 := hfree V G p U hG hU0
  have a4 := (abs_le.mp (hdens _ (subGraph G p) U 0 (subGraph_degLe G p hG)
    (subGraph_bipartite G p hb) hU1 (Nat.zero_le _))).1
  have a5 := BallTrial.neg_exMax_le (subGraph G p) (J := 4 / U) (by positivity)
  rw [eTag_zero] at a4
  rw [← a2] at a1
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero] at a4
  have e1 : C₁ * cutSize G p / U = C₁ * (cutSize G p / U) := by ring
  have e3 : C₂ * Fintype.card {x // p x} / U ^ 2 = C₂ * (Fintype.card {x // p x} / U ^ 2) := by ring
  have p1 : (0 : ℝ) ≤ cutSize G p / U := by positivity
  have p2 : (0 : ℝ) ≤ Fintype.card {x // p x} / U ^ 2 := by positivity
  rw [e1] at a3
  rw [e3] at a4
  nlinarith [mul_nonneg hC₁.le p2, mul_nonneg hC₂.le p1]

end Graph

end HubbardCoexistence.Phys.Pin
