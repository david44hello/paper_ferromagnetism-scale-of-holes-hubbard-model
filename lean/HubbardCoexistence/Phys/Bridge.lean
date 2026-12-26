-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Gauge
public import HubbardCoexistence.Phys.Bridge.Operators
public import HubbardCoexistence.Phys.Bridge.Lattice
public import HubbardCoexistence.Phys.Bridge.Projected
public import HubbardCoexistence.Phys.Bridge.Torus

/-! # The operator ground energies are the matrix bottoms -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem hubbardEnergy_eq (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (n : ℕ) :
    hubbardEnergy G U n = eHub G U n := by
  refine groundEnergy_eq_bot id Function.injective_id (fun _ => 1) (fun _ => one_mul 1)
    (fun ψ => ?_) fun ψ _ S' _ => ?_
  · constructor
    · intro h S hS
      exact h S fun hn => hS S hn rfl
    · intro h S hS
      refine h S ?_
      rintro T hT rfl
      exact hS hT
  · simp only [id, one_mul]
    exact hubbardOp_apply G U ψ S'

theorem tJEnergy_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hb : Bipartite G) (J : ℝ) (h : ℕ)
    (hh : h ≤ Fintype.card V) : tJEnergy G J (Fintype.card V - h) = eTJ G J h := by
  obtain ⟨g, hg1, hg2, hg3⟩ := vacancy_gauge G hb (stdSign (V × Fin 2)) (stdSign V)
  have hg : IsVacancyGauge G g := ⟨hg1, hg2, hg3⟩
  refine groundEnergy_eq_bot emb emb_injective g hg1 (fun ψ => ?_) fun ψ hψ η' _ =>
    tJOp_apply hg J (Submodule.mem_inf.mp hψ).1 η'
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩ S hS
    by_cases hd : NoDouble S
    · obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hd
      refine h2 _ fun hc => hS η ?_ rfl
      have := card_emb η
      omega
    · exact h1 S hd
  · intro h0
    constructor
    · intro S hd
      refine h0 S ?_
      rintro η _ rfl
      exact hd (noDouble_emb η)
    · intro S hc
      refine h0 S ?_
      rintro η hη rfl
      have := card_emb η
      omega

theorem torus_bipartite (d L : ℕ) [NeZero L] (hL : Even L) : Bipartite (torusGraph d L) :=
  torus_bipartite_aux d L hL

theorem torus_degLe (d L : ℕ) [NeZero L] : DegLe (torusGraph d L) (2 * d) :=
  torus_degLe_aux d L

theorem torus_degree (d L : ℕ) [NeZero L] (hL : 3 ≤ L) (x : Site d L) :
    (Finset.univ.filter fun y => (torusGraph d L).Adj x y).card = 2 * d :=
  torus_degree_aux d L hL x

end HubbardCoexistence.Phys
