-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Fock

/-!
# Real matrices on occupation configurations

The proofs work with real matrices indexed by occupation configurations. `Bridge` identifies the
operator ground energies of `Defs.Fock` with the variational bottoms used here.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

/-! ### Variational bottoms -/

section Bottom

variable {κ : Type*} [Fintype κ]

/-- Quadratic form of a real matrix on functions with values in a real inner product space.
Values in a larger space describe ensembles (mixed states). -/
def qf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : κ → κ → ℝ) (ψ : κ → H) : ℝ :=
  ∑ s, ∑ t, A s t * ⟪ψ s, ψ t⟫_ℝ

/-- Squared norm. -/
def nsq {H : Type*} [NormedAddCommGroup H] (ψ : κ → H) : ℝ := ∑ s, ‖ψ s‖ ^ 2

/-- `ψ` vanishes off `P`. -/
def SuppOn {H : Type*} [NormedAddCommGroup H] (P : κ → Prop) (ψ : κ → H) : Prop :=
  ∀ s, ¬P s → ψ s = 0

/-- Bottom of the quadratic form of `A` over real unit vectors supported on `P`. -/
def bot (A : κ → κ → ℝ) (P : κ → Prop) : ℝ :=
  sInf {r : ℝ | ∃ ψ : κ → ℝ, SuppOn P ψ ∧ nsq ψ = 1 ∧ r = qf A ψ}

end Bottom

/-! ### Signs -/

/-- A sign rule on orbitals (or on sites): `s k i = ± 1`, antisymmetric off the diagonal.
Every enumeration gives one, see `stdSign`, but a sign rule need not come from an enumeration. All sign rules
give unitarily equivalent hopping matrices. -/
structure SignRule (ι : Type*) where
  sgn : ι → ι → ℝ
  sq_one : ∀ k i, sgn k i * sgn k i = 1
  anti : ∀ k i, k ≠ i → sgn i k = -sgn k i

variable {ι : Type*} [DecidableEq ι]

/-- Amplitude of `c†_a c_b` on the basis vector `S` when `b ∈ S` and `a ∉ S`, with the signs of `s`. -/
def hopAmp (s : SignRule ι) (a b : ι) (S : Finset ι) : ℝ :=
  ∏ k ∈ S.erase b, s.sgn k a * s.sgn k b

/-- Occupation set after one electron moves from `b` to `a`. -/
def hopTo (a b : ι) (S : Finset ι) : Finset ι := insert a (S.erase b)

/-! ### The Hubbard matrix -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Occupation configurations of the lattice `V`. -/
abbrev Conf (V : Type*) : Type _ := Finset (V × Fin 2)

/-- A site is a defect when it is empty or doubly occupied. -/
def IsDefect (S : Conf V) (x : V) : Prop := ((x, 0) ∈ S ↔ (x, 1) ∈ S)

instance (S : Conf V) : DecidablePred (IsDefect S) := fun x => by unfold IsDefect; infer_instance

/-- Number of defects, `∑_x (n_x - 1)^2`. -/
def defects (S : Conf V) : ℕ := (Finset.univ.filter fun x => IsDefect S x).card

/-- Matrix of the centered Hubbard Hamiltonian. -/
def hubMat (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (S' S : Conf V) : ℝ :=
  (if S' = S then U / 2 * defects S else 0) -
    ∑ x : V, ∑ y : V, ∑ σ : Fin 2,
      if G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
      then hopAmp s (x, σ) (y, σ) S else 0

/-! ### The tagged matrix (Section 4) -/

/-- Tagged configurations: a set of marked sites and an occupation set. -/
abbrev TagConf (V : Type*) : Type _ := Finset V × Conf V

/-- Exactly `m` marks, each on an empty site. -/
def TagValid (m : ℕ) (c : TagConf V) : Prop :=
  c.1.card = m ∧ ∀ x ∈ c.1, ∀ σ : Fin 2, (x, σ) ∉ c.2

/-- How the marks change when an electron with spin `σ` hops from `y` to `x`: a mark at `x` moves to
`y`, which is allowed only if `y` was singly occupied; otherwise the marks stay. -/
def TagMove (x y : V) (σ : Fin 2) (Y' Y : Finset V) (S : Conf V) : Prop :=
  (x ∉ Y ∧ Y' = Y) ∨ (x ∈ Y ∧ (y, 1 - σ) ∉ S ∧ Y' = insert y (Y.erase x))

instance (x y : V) (σ : Fin 2) (Y' Y : Finset V) (S : Conf V) :
    Decidable (TagMove x y σ Y' Y S) := by unfold TagMove; infer_instance

/-- Matrix of the auxiliary tagged Hamiltonian. On valid configurations (`TagValid`), the only ones in `eTag`,
each mark is an empty site, so the on-site term `U/2 * defects` contains its compulsory cost `U/2`. -/
def tagMat (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ)
    (c' c : TagConf V) : ℝ :=
  (if c' = c then U / 2 * defects c.2 else 0) -
    ∑ x : V, ∑ y : V, ∑ σ : Fin 2,
      if G.Adj x y ∧ (y, σ) ∈ c.2 ∧ (x, σ) ∉ c.2 ∧ c'.2 = hopTo (x, σ) (y, σ) c.2 ∧
          TagMove x y σ c'.1 c.1 c.2
      then hopAmp s (x, σ) (y, σ) c.2 else 0

/-! ### The projected `t-J` matrix in the vacancy gauge (Section 2) -/

/-- Projected configurations: `none` is a vacancy and `some σ` a single electron of spin `σ`. -/
abbrev TJConf (V : Type*) : Type _ := V → Option (Fin 2)

/-- Vacancies of a projected configuration. -/
def holes (η : TJConf V) : Finset V := Finset.univ.filter fun x => η x = none

/-- Exchange the contents of two sites. -/
def swapAt (x y : V) (η : TJConf V) : TJConf V := η ∘ Equiv.swap x y

/-- Sign of a vacancy move from `x` to `y`: a product over the other vacancies. For `stdSign` it is `(-1)^b`,
where `b` counts the other vacancies between `x` and `y` in the enumeration. -/
def holeSign (s : SignRule V) (x y : V) (η : TJConf V) : ℝ :=
  ∏ z ∈ (holes η).erase x, s.sgn z x * s.sgn z y

/-- Matrix of the projected hopping `Π V_hop Π` in the vacancy gauge. -/
def tjHopMat (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (η' η : TJConf V) : ℝ :=
  -∑ x : V, ∑ y : V,
    if G.Adj x y ∧ η x = none ∧ η y ≠ none ∧ η' = swapAt x y η then holeSign s x y η else 0

/-- Matrix of the singlet projection on two sites. -/
def singletMat (x y : V) (η' η : TJConf V) : ℝ :=
  if η x ≠ none ∧ η y ≠ none then
    ((if η' = η then 1 else 0) - (if η' = swapAt x y η then 1 else 0)) / 2 else 0

/-- Sum of the singlet projections over unoriented bonds. -/
def exchangeMat (G : SimpleGraph V) [DecidableRel G.Adj] (η' η : TJConf V) : ℝ :=
  (1 / 2) * ∑ x : V, ∑ y : V, if G.Adj x y then singletMat x y η' η else 0

/-- Matrix of the projected `t-J` Hamiltonian. -/
def tjMat (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (η' η : TJConf V) : ℝ :=
  tjHopMat s G η' η - J * exchangeMat G η' η

/-! ### The standard sign rules and the ground energies -/

/-- The sign rule of the fixed enumeration used in `Defs.Fock`. -/
def stdSign (ι : Type*) [Fintype ι] : SignRule ι where
  sgn k i := if Fintype.equivFin ι k < Fintype.equivFin ι i then -1 else 1
  sq_one k i := by split_ifs <;> norm_num
  anti k i h := by
    have hne : Fintype.equivFin ι k ≠ Fintype.equivFin ι i := fun e => h ((Fintype.equivFin ι).injective e)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Hubbard bottom at `n` electrons. -/
def eHub (U : ℝ) (n : ℕ) : ℝ := bot (hubMat (stdSign (V × Fin 2)) G U) fun S => S.card = n

/-- Unrestricted Hubbard bottom `G`. -/
def eFree (U : ℝ) : ℝ := bot (hubMat (stdSign (V × Fin 2)) G U) fun _ => True

/-- Tagged bottom `T_m`. -/
def eTag (U : ℝ) (m : ℕ) : ℝ := bot (tagMat (stdSign (V × Fin 2)) G U) (TagValid m)

/-- Projected `t-J` bottom `F_h` at `h` vacancies. -/
def eTJ (J : ℝ) (h : ℕ) : ℝ := bot (tjMat (stdSign V) G J) fun η => (holes η).card = h

/-- Every site has at most `Δ` neighbours. -/
def DegLe (Δ : ℕ) : Prop := ∀ x : V, (Finset.univ.filter fun y => G.Adj x y).card ≤ Δ

/-- A proper two-colouring of the sites. -/
def Bipartite : Prop := ∃ ε : V → Bool, ∀ x y : V, G.Adj x y → ε x ≠ ε y

end HubbardCoexistence.Phys
