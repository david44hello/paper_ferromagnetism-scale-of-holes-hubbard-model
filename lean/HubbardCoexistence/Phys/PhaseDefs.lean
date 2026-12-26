-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.SpinStates
public import HubbardCoexistence.Phys.Crossover
public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.Measurement.Defs

/-! # Definitions for Section 8 -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

variable {d L : ℕ}

/-- The cell of a torus site: the cell of its representative in `[0, L)^d`. For `1 ≤ l ≤ L` the
nonempty cells are boxes with sides between `l` and `2l`. -/
def torCell (l : ℕ) (x : Site d L) : Fin d → Fin (L + 1) := cellOf l L fun j => ((x j).val : ℤ)

/-- Dirichlet energy of a function on the torus. -/
def torEnergy [NeZero L] (v : Site d L → ℝ) : ℝ := ∑ x, ∑ j : Fin d, (v (x + Pi.single j 1) - v x) ^ 2

/-- Number of sites of the cell `i`. -/
def cellCard (d L l : ℕ) [NeZero L] (i : Fin d → Fin (L + 1)) : ℕ :=
  (Finset.univ.filter fun x : Site d L => torCell l x = i).card

/-- Singlet number of the bonds inside the cell `i`. -/
def cellSinglets [NeZero L] (l : ℕ) (i : Fin d → Fin (L + 1)) (φ : TJConf (Site d L) → ℂ) : ℝ :=
  1 / 2 * ∑ x, ∑ y, if (torusGraph d L).Adj x y ∧ torCell l x = i ∧ torCell l y = i then
    Crossover.sngl x y φ else 0

/-- Square root of the vacancy density. -/
def vacAmp [NeZero L] (φ : TJConf (Site d L) → ℂ) (x : Site d L) : ℝ := Real.sqrt (vacProb x φ)

/-- The configuration `η` with the spins `τ` written on the sites `x + i`, `i ∈ W`, for a window that embeds into the
torus. If two sites of `W` coincide on the torus, one of the two spins is chosen. -/
def placeWindow (x : Site d L) (W : Window d) (τ : W → Fin 2) (η : TJConf (Site d L)) :
    TJConf (Site d L) := by
  classical
  exact fun y => if h : ∃ i : W, x + toTorus L i.1 = y then some (τ h.choose) else η y

/-- Spin matrix of the translated window `x + W` in the vector `φ`, for a window that embeds into the torus. -/
def windowMat [NeZero L] (φ : TJConf (Site d L) → ℂ) (x : Site d L) (W : Window d)
    (σ τ : W → Fin 2) : ℂ :=
  ∑ η, if ∀ i : W, η (x + toTorus L i.1) = some (σ i) then
    starRingEnd ℂ (φ (placeWindow x W τ η)) * φ η else 0

/-- The density operator of a unit vector. -/
def pureOp {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : Fock ι) : Module.End ℂ (Fock ι) where
  toFun χ := inner ℂ ψ χ • ψ
  map_add' χ χ' := by simp [inner_add_right, add_smul]
  map_smul' z χ := by simp [inner_smul_right, mul_smul]

/-- A projected ensemble that represents the family `fam` at `h` holes: finitely many vectors with `h + k ω`
vacancies, such that the total energy is almost minimal, the mean number of additional vacancies is small, and the
averaged spin matrices of windows that embed into the torus are almost those of `fam`. -/
def HasEnsemble (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) (C : ℝ)
    (fam : LocalFamily d.toNat) : Prop :=
  let G := torusGraph d.toNat L
  let err := C * ((torusSites d L : ℝ) / U ^ 2 + h / U)
  ∃ (n : ℕ) (Φ : Fin n → TJConf (Site d.toNat L) → ℂ) (k : Fin n → ℕ),
    (∀ ω, SuppOn (fun η => (holes η).card = h + k ω) (Φ ω)) ∧ ∑ ω, nsq (Φ ω) = 1 ∧
    (∑ ω, qf (tjMat (stdSign _) G (exchangeJ U)) (Φ ω)) ≤
      ∑ ω, eTJ G (exchangeJ U) (h + k ω) * nsq (Φ ω) + err ∧
    (∑ ω, (qf (tjMat (stdSign _) G (exchangeJ U)) (Φ ω) + 2 * d.toNat * k ω * nsq (Φ ω))) ≤
      eTJ G (exchangeJ U) h + err ∧
    (∑ ω, k ω * nsq (Φ ω)) ≤ err ∧
    ∀ (W : Window d.toNat) (σ τ : W → Fin 2), (Function.Injective fun x : W => toTorus L x.1) →
      ‖fam W σ τ - ((L : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ ω, windowMat (Φ ω) x W σ τ‖ ≤ C * W.card / U

/-- A two-phase ensemble on the torus with cells of side about `l`: unit total weight, few vacancies, a set
`low ω` of cells for every member, of mean volume fraction `p`. Summed over the cells and the members, there are
almost no singlets in the cells `low ω`, and in the other cells the singlets are close to the maximal density. -/
structure IsPhaseSplit (d L : ℕ) [NeZero L] (l : ℕ) (η p : ℝ) {n : ℕ}
    (Ψ : Fin n → TJConf (Site d L) → ℂ) (low : Fin n → Finset (Fin d → Fin (L + 1))) : Prop where
  norm : ∑ ω, nsq (Ψ ω) = 1
  vac : ∑ ω, ∑ x, vacProb x (Ψ ω) ≤ η * (L : ℝ) ^ d
  frac : (∑ ω, ∑ x : Site d L, if torCell l x ∈ low ω then nsq (Ψ ω) else 0) = p * (L : ℝ) ^ d
  low_singlets : (∑ ω, ∑ i ∈ low ω, cellSinglets l i (Ψ ω)) ≤ η * (L : ℝ) ^ d
  high_singlets : |∑ ω, ∑ i ∈ (low ω)ᶜ,
    (exchangeDensity d * cellCard d L l i * nsq (Ψ ω) - cellSinglets l i (Ψ ω))| ≤ η * (L : ℝ) ^ d

end HubbardCoexistence.Phys
