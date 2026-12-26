-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Continuum
public import HubbardCoexistence.Phys.Tensor
public import HubbardCoexistence.Phys.Exclusion

/-! # Open boxes and finite regions of the lattice: definitions -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

/-- Largest exchange sum of a finite graph with one spin on every site. -/
def exMax {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -bot (fun η' η => -exchangeMat G η' η) fun η : TJConf V => (holes η).card = 0

/-- Nearest-neighbour graph on the infinite lattice. -/
def latGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => h.imp fun _ hj => hj.symm⟩
  loopless := ⟨fun x ⟨j, hj⟩ => by
    have h : x j = x j + 1 := by
      rcases hj with h | h <;> · have := congrFun h j; simpa using this
    omega⟩

instance (d : ℕ) : DecidableRel (latGraph d).Adj := fun x y => by unfold latGraph; infer_instance

/-- The induced graph on a finite set of lattice sites. -/
def regionGraph {d : ℕ} (S : Finset (Fin d → ℤ)) : SimpleGraph {x // x ∈ S} where
  Adj x y := (latGraph d).Adj x.1 y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => (latGraph d).loopless.irrefl x.1 h⟩

instance {d : ℕ} (S : Finset (Fin d → ℤ)) : DecidableRel (regionGraph S).Adj := fun x y => by
  unfold regionGraph; infer_instance

/-- The box `c + ∏ [0, ℓ_j)`. -/
def latBox {d : ℕ} (c : Fin d → ℤ) (ℓ : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => Finset.Ico (c j) (c j + ℓ j)

/-- Number of ordered bonds from `S` to its complement. -/
def latBoundary {d : ℕ} (S : Finset (Fin d → ℤ)) : ℕ :=
  ∑ x ∈ S, ∑ j : Fin d, ((if x + Pi.single j 1 ∉ S then 1 else 0) +
    if x - Pi.single j 1 ∉ S then 1 else 0)

/-- Lattice Dirichlet energy of a finitely supported function, one difference per positive direction. -/
def latEnergy {d : ℕ} (v : (Fin d → ℤ) →₀ ℝ) : ℝ :=
  ∑' x : Fin d → ℤ, ∑ j : Fin d, (v (x + Pi.single j 1) - v x) ^ 2

/-- Shifted one-hole excess of an open region, every missing neighbour costing one unit. -/
def openExcess {d : ℕ} (S : Finset (Fin d → ℤ)) (J : ℝ) : ℝ :=
  eTJ (regionGraph S) J 1 - eTJ (regionGraph S) J 0 + 2 * d

end HubbardCoexistence.Phys
