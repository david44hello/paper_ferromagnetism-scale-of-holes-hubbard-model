-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Model

/-! # Auxiliary definitions for the energy and pair estimates -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

/-- Projection of the lattice onto the torus. -/
def toTorus {d : ℕ} (L : ℕ) (x : Fin d → ℤ) : Site d L := fun j => (x j : ZMod L)

/-! ## Local spin states on `ℤ^d` and translation-averaged limits (Section 1.2) -/

section SpinStatesPart

open scoped BigOperators InnerProductSpace ComplexOrder
open Filter

variable {d : ℕ}

/-- Finite windows of `ℤ^d`. -/
abbrev Window (d : ℕ) : Type := Finset (Fin d → ℤ)

/-- A matrix on the spin configurations of every finite window. -/
abbrev LocalFamily (d : ℕ) : Type :=
  ∀ W : Window d, Matrix (W → Fin 2) (W → Fin 2) ℂ

/-- A state of spins `1/2` on `ℤ^d`: consistent density matrices on all finite windows. -/
def IsSpinState (ω : LocalFamily d) : Prop :=
  (∀ W, (ω W).PosSemidef ∧ (ω W).trace = 1) ∧
    ∀ (W W' : Window d) (hW : W ⊆ W') (σ τ : W → Fin 2),
      ω W σ τ = ∑ σ' : W' → Fin 2, ∑ τ' : W' → Fin 2,
        if (∀ x : W, σ' ⟨x.1, hW x.2⟩ = σ x) ∧ (∀ x : W, τ' ⟨x.1, hW x.2⟩ = τ x) ∧
            (∀ x : W', x.1 ∉ W → σ' x = τ' x) then ω W' σ' τ' else 0

/-- Translation of a window. -/
def shiftWindow (v : Fin d → ℤ) (W : Window d) : Window d := W.image fun x => x + v

/-- Invariance under all lattice translations. -/
def IsTranslationInvariant (ω : LocalFamily d) : Prop :=
  ∀ (v : Fin d → ℤ) (W : Window d) (σ τ : shiftWindow v W → Fin 2),
    ω (shiftWindow v W) σ τ =
      ω W (fun x => σ ⟨x.1 + v, Finset.mem_image_of_mem _ x.2⟩)
        fun x => τ ⟨x.1 + v, Finset.mem_image_of_mem _ x.2⟩

/-- Saturated, for a spin state `ω`: on every window it is supported on the totally symmetric spin subspace. -/
def IsSaturated (ω : LocalFamily d) : Prop :=
  ∀ (W : Window d) (π : Equiv.Perm W) (σ τ : W → Fin 2), ω W (σ ∘ π) τ = ω W σ τ

/-- The bond `{0, e_j}`. -/
def unitBond (j : Fin d) : Window d := {0, Pi.single j 1}

/-- Singlet expectation `⟨P_{0,e_j}⟩ = (1 - ⟨T⟩)/2` of a spin state `ω`, `T` the exchange of the two spins. -/
def bondSinglet (ω : LocalFamily d) (j : Fin d) : ℝ :=
  (1 - (∑ σ : unitBond j → Fin 2, ω (unitBond j)
    (fun x => σ ⟨Pi.single j 1 - x.1, (Finset.mem_insert.mp x.2).elim
      (fun h => Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (h ▸ sub_zero _))))
      (fun h => Finset.mem_insert.mpr (.inl (sub_eq_zero.mpr (Finset.mem_singleton.mp h).symm)))⟩) σ).re) / 2

/-- Antiferromagnetic energy minimizer, for a spin state `ω`, defined by its singlet density: translation invariant
with `∑_j ⟨P_{0,e_j}⟩ = a`. For `d = 2` and `d = 3` this is the largest value
(`section_1_3_minimal_energy`), so the Heisenberg energy density is minimal. -/
def IsAFMinimizer (ω : LocalFamily d) : Prop :=
  IsTranslationInvariant ω ∧ ∑ j, bondSinglet ω j = exchangeDensity d

/-- The matrix unit `|s⟩⟨t|` of the spin at a singly occupied site, zero otherwise. -/
def spinUnit {V : Type*} [Fintype V] [DecidableEq V] (x : V) (s t : Fin 2) :
    Module.End ℂ (Fock (V × Fin 2)) := singleOp x * (create (x, s) * annihilate (x, t))

/-- Translation-averaged spin matrix of a state on the torus: the average over `x` of the expectations
`tr (∏_{i ∈ W} |τ_i⟩⟨σ_i| ρ)`, the matrix units acting at the sites `x + i`. This is the spin matrix when
the sites of `W` stay distinct modulo `L`, which holds for every fixed `W` and all large `L`. Only such `L` matter in
the limits. Its trace is the averaged probability that all sites `x + i` carry one electron. -/
def torusFamily {L : ℕ} [NeZero L] (ρ : Module.End ℂ (Fock (Site d L × Fin 2))) : LocalFamily d :=
  fun W σ τ => ((L : ℂ) ^ d)⁻¹ * ∑ x : Site d L, LinearMap.trace ℂ (Fock (Site d L × Fin 2))
    ((W.attach.toList.map fun i => spinUnit (x + toTorus L i.1) (τ i) (σ i)).prod * ρ)

/-- Convergence on every window. -/
def LocalTendsto (seq : ℕ → LocalFamily d) (ω : LocalFamily d) : Prop :=
  ∀ W σ τ, Tendsto (fun n => seq n W σ τ) atTop (nhds (ω W σ τ))

/-- Ground states, pure or mixed, of the Hubbard or the projected `t-J` model on the torus with `N - h`
electrons. For `h ≤ N` these are the states with `h` holes. (For `h > N` the truncated subtraction gives zero
electrons.) -/
def IsTorusGround (d : Dim) (L : ℕ) [NeZero L] (m : Model) (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  match m with
  | .hubbard => IsGroundState (hubbardOp (torusGraph d.toNat L) U)
      (electronSector _ (torusSites d L - h)) ρ
  | .tJ => IsGroundState (tJOp (torusGraph d.toNat L) (exchangeJ U))
      (projectedSpace _ ⊓ electronSector _ (torusSites d L - h)) ρ

/-- Finite-volume data along a sequence: even tori, couplings, hole numbers and ground states. -/
structure GroundSequence (d : Dim) (m : Model) where
  L : ℕ → ℕ
  ne : ∀ n, NeZero (L n)
  even_size : ∀ n, IsEvenTorusSize (L n)
  U : ℕ → ℝ
  U_pos : ∀ n, 0 < U n
  h : ℕ → ℕ
  h_le : ∀ n, h n ≤ torusSites d (L n)
  ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2))
  ground : ∀ n, IsTorusGround d (L n) m (U n) (h n) (ρ n)

/-- The averaged spin matrices along a sequence. -/
def GroundSequence.family {d : Dim} {m : Model} (S : GroundSequence d m) (n : ℕ) :
    LocalFamily d.toNat :=
  haveI := S.ne n
  torusFamily (S.ρ n)

/-- `ω` is a translation-averaged local spin limit of ground states along some sequence of even tori with `L → ∞` and
`h / N → δ`, at the fixed coupling `U > 0`. -/
def IsThermoLimit (d : Dim) (m : Model) (δ U : ℝ) (ω : LocalFamily d.toNat) : Prop :=
  ∃ S : GroundSequence d m, (∀ n, S.U n = U) ∧ Tendsto S.L atTop atTop ∧
    Tendsto (fun n => holeDensity d (S.L n) (S.h n)) atTop (nhds δ) ∧ LocalTendsto S.family ω

/-- The mixture `p ω_sat + (1 - p) ω_AF` of a translation invariant saturated state and an antiferromagnetic energy
minimizer, both of them spin states. It is a mixture for `0 ≤ p ≤ 1`, as in the theorems. -/
def IsCoexistenceMixture (d : Dim) (p : ℝ) (ω : LocalFamily d.toNat) : Prop :=
  ∃ ωsat ωAF : LocalFamily d.toNat, IsSpinState ωsat ∧ IsSpinState ωAF ∧
    IsTranslationInvariant ωsat ∧ IsSaturated ωsat ∧ IsAFMinimizer ωAF ∧
    ∀ W, ω W = (p : ℂ) • ωsat W + ((1 - p : ℝ) : ℂ) • ωAF W

end SpinStatesPart

end HubbardCoexistence

namespace HubbardDoping

/-! ## The doping energy, Theorems 1.1 and 1.2 -/

section DopingPart

/-- `K_d = (d / (d + 2)) (2 π)^2 |B_1|^{-2/d}`, for `d ≥ 1`. -/
def Weyl.weylK (d : ℕ) : ℝ := (d : ℝ) / (d + 2) * (2 * Real.pi) ^ 2 * Weyl.ballVol d ^ (-(2 : ℝ) / d)

open Filter Topology HubbardCoexistence
open HubbardDoping.Weyl (weylK)

/-- The smallest value of `⟨K⟩`, `K = Π V_hop Π + 2 d h`, over all states with `h` holes on `(ℤ/Lℤ)^d`, for `h ≤ N`.
It is the ground energy of the projected model at `J = 0` plus `2 d h`. Mixed states give the same minimum. -/
def kineticMin (d : Dim) (L : ℕ) [NeZero L] (h : ℕ) : ℝ :=
  tJEnergy (torusGraph d.toNat L) 0 (torusSites d L - h) + 2 * d.toReal * h

/-- The limit `L → ∞`, `h / N → ρ` along the even tori `L = 2 n + 4`, as a filter on the pairs `(n, h)`. For `ρ < 1` one
has `h ≤ N` eventually. The filter is nontrivial for `ρ ≥ 0` and trivial for `ρ < 0`. -/
def densityLimit (d : Dim) (ρ : ℝ) : Filter (ℕ × ℕ) :=
  (atTop ×ˢ ⊤) ⊓ comap (fun p : ℕ × ℕ => holeDensity d (2 * p.1 + 4) p.2) (𝓝 ρ)

/-- `e_∞(ρ)` for `0 < ρ < 1`: the lower limit, as `L → ∞` along the even tori `L ≥ 4` and `h / N → ρ`, of the smallest
value of `⟨K⟩ / N` over all states with `h` holes. -/
def eInfty (d : Dim) (ρ : ℝ) : ℝ :=
  liminf (fun p : ℕ × ℕ => kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4)) (densityLimit d ρ)

/-- `ρ_* = (a d / (2 K_d))^{d/(d+2)}`, with the exchange density `a`. -/
def rhoStar (d : Dim) : ℝ :=
  (exchangeDensity d.toNat * d.toReal / (2 * weylK d.toNat)) ^ (d.toReal / (d.toReal + 2))

/-- `κ_d = (1 + 2/d) K_d ρ_*^{2/d}`. -/
def kappa (d : Dim) : ℝ := (1 + 2 / d.toReal) * weylK d.toNat * rhoStar d ^ (2 / d.toReal)

/-- The doping energy of either model: `X_h = E_h - E_0 - h (U/2 - 2d)` or `Y_h = F_h - F_0 + 2 d h`. -/
def dopingEnergy (m : Model) (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) : ℝ :=
  match m with
  | .hubbard => torusX d L U h
  | .tJ => torusY d L U h

/-- Even tori with `L ≥ 4`, couplings `U > 0` and hole numbers `h ≤ N` along the limit `R → ∞`, `L / R → ∞`, `δ R^d → c`. -/
structure ScalingSequence (d : Dim) (c : ℝ) where
  L : ℕ → ℕ
  ne : ∀ n, NeZero (L n)
  even_size : ∀ n, IsEvenTorusSize (L n)
  U : ℕ → ℝ
  U_pos : ∀ n, 0 < U n
  h : ℕ → ℕ
  h_le : ∀ n, h n ≤ torusSites d (L n)
  R_tendsto : Tendsto (fun n => polaronR d (U n)) atTop atTop
  LR_tendsto : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop
  density_tendsto : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c)

/-- `R² Z_h / h` along the sequence, for `Z = X` or `Z = Y` and `h ≥ 1`. If `c > 0`, then `h ≥ 1` for all large `n`. -/
def ScalingSequence.scaledEnergy {d : Dim} {c : ℝ} (S : ScalingSequence d c) (m : Model) (n : ℕ) : ℝ :=
  haveI := S.ne n
  polaronR d (S.U n) ^ 2 * dopingEnergy m d (S.L n) (S.U n) (S.h n) / S.h n

end DopingPart

end HubbardDoping

namespace HubbardTexture

/-! ## Fourier transforms on `ℝ^d` and `ℤ^d`, and frames (Section 5) -/

section PairPart

open MeasureTheory
open scoped ENNReal Matrix InnerProductSpace

section Kernels

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M]

/-- `Re tr Γ(p, p') M̂(p' - p)` for a function `M̂` of the momentum with values in the matrices, where
`Γ(p, p') = ∑_j ψ̂_j(p) ψ̂_j(p')^*`. The arguments are `Ph = M̂` and the Fourier transforms `ψ = (ψ̂_j)`. In `pairSN`
it is used for `M̂ = 𝔫̂`. -/
def pairX {m n : ℕ} (Ph : M → Matrix (Fin m) (Fin m) ℂ) (ψ : Fin n → M → Fin m → ℂ) (p p' : M) : ℝ :=
  (∑ j, star (ψ j p') ⬝ᵥ Ph (p' - p) *ᵥ ψ j p).re

/-- `tr |M̂(k)|²`, the sum of the squares of the entries. In Theorem 5.3 it is `tr |𝔫̂(K)|²`. -/
def pairZsq {m : ℕ} (Ph : M → Matrix (Fin m) (Fin m) ℂ) (k : M) : ℝ := ∑ a, ∑ b, ‖Ph k a b‖ ^ 2

end Kernels

section Frames

variable {d m n : ℕ}

/-- `P(x)` is an orthogonal projection of `ℂ^m`. -/
def IsProj (A : Matrix (Fin m) (Fin m) ℂ) : Prop := Aᴴ = A ∧ A * A = A

/-- `f̂(p) = ∫ e^{-i p·x} f(x) dx`, for integrable `f`. In Theorem 5.3 it is used for functions that vanish almost
everywhere outside of a set of finite volume, and these are integrable. -/
def hatC (f : Mom d → ℂ) (p : Mom d) : ℂ := ∫ x, Complex.exp (-(Complex.I * (⟪p, x⟫_ℝ : ℂ))) * f x

/-- The Fourier transform `P̂(k)` of a function with values in the matrices, entry by entry. -/
def hatMat (P : Mom d → Matrix (Fin m) (Fin m) ℂ) (k : Mom d) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => hatC (fun x => P x a b) k

/-- The Fourier transform of a function with values in `ℂ^m`. -/
def hatVec (ψ : Mom d → Fin m → ℂ) (p : Mom d) (a : Fin m) : ℂ := hatC (fun x => ψ x a) p

/-- `ψ̂` decreases faster than every power, for integrable `ψ`. -/
def RapidDecay (ψ : Mom d → Fin m → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ p a, (1 + ‖p‖) ^ k * ‖hatVec ψ p a‖ ≤ C

/-- An orthonormal basis `ψ_1, …, ψ_n` of the range of a projection `Γ ≤ P` of finite rank on `L²(ℝ^d; ℂ^m)`, with
rapidly decreasing Fourier transforms (for integrable `ψ_j`, as in Theorem 5.3). -/
structure IsFrame (P : Mom d → Matrix (Fin m) (Fin m) ℂ) (ψ : Fin n → Mom d → Fin m → ℂ) : Prop where
  measurable : ∀ j, Measurable (ψ j)
  square_integrable : ∀ j a, Integrable (fun x => ‖ψ j x a‖ ^ 2)
  orthonormal : ∀ i j, ∫ x, star (ψ i x) ⬝ᵥ ψ j x = if i = j then 1 else 0
  carried : ∀ j, ∀ᵐ x, P x *ᵥ ψ j x = ψ j x
  decay : ∀ j, RapidDecay (ψ j)

/-- Momentum space of `ℤ^d`: the point `t` of the torus `(ℝ/ℤ)^d` stands for the momentum `p = 2π t`, and the invariant
probability measure for `dp / (2π)^d`. -/
abbrev TorMom (d : ℕ) : Type := UnitAddTorus (Fin d)

/-- `f̂(p) = ∑_x e^{-i p·x} f(x)`, for summable `f`. In Theorem 5.3 it is used for functions that vanish outside of a
finite set. -/
def latHat (f : (Fin d → ℤ) → ℂ) (p : TorMom d) : ℂ := ∑' x, UnitAddTorus.mFourier (-x) p * f x

/-- The Fourier transform `P̂(k)` of a function with values in the matrices, entry by entry. -/
def latHatMat (P : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ) (k : TorMom d) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => latHat (fun x => P x a b) k

/-- The Fourier transform of a function with values in `ℂ^m`. -/
def latHatVec (ψ : (Fin d → ℤ) → Fin m → ℂ) (p : TorMom d) (a : Fin m) : ℂ := latHat (fun x => ψ x a) p

/-- An orthonormal basis `ψ_1, …, ψ_n` of the range of a projection `Γ ≤ P` of finite rank on `ℓ²(ℤ^d; ℂ^m)`. -/
structure IsLatFrame (P : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ) (ψ : Fin n → (Fin d → ℤ) → Fin m → ℂ) : Prop where
  square_summable : ∀ j a, Summable fun x => ‖ψ j x a‖ ^ 2
  orthonormal : ∀ i j, ∑' x, star (ψ i x) ⬝ᵥ ψ j x = if i = j then 1 else 0
  carried : ∀ j x, P x *ᵥ ψ j x = ψ j x

end Frames

end PairPart

/-! ## Textures (Section 1.4) -/

section TexturePart

open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

variable {d m : ℕ}

/-- The partial derivative `∂_a g`, where `g` is differentiable. -/
def partialD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Fin d) (g : Mom d → E) (x : Mom d) : E :=
  fderiv ℝ g x (EuclideanSpace.single a 1)

/-- `χ : Ω → ℂ^m` is smooth with `|χ(x)| = 1`. Values outside of the open set `Ω` play no role. -/
def IsTexture (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m)) : Prop :=
  ContDiffOn ℝ ∞ χ Ω ∧ ∀ x ∈ Ω, ‖χ x‖ = 1

/-- `i A_a = ⟨χ, ∂_a χ⟩` with the Berry connection `A = -i ⟨χ, ∇χ⟩`. -/
def berry (χ : Mom d → EuclideanSpace ℂ (Fin m)) (a : Fin d) (x : Mom d) : ℂ := ⟪χ x, partialD a χ x⟫_ℂ

/-- `W = |∇χ|² - |⟨χ, ∇χ⟩|²`. -/
def texW (χ : Mom d → EuclideanSpace ℂ (Fin m)) (x : Mom d) : ℝ :=
  ∑ a, (‖partialD a χ x‖ ^ 2 - ‖berry χ a x‖ ^ 2)

/-- The test functions `C_c^∞(Ω)`. -/
def testSpace (Ω : Set (Mom d)) : Submodule ℂ (Mom d → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add _ _).trans (Set.union_subset hf.2.2 hg.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' c f hf := ⟨contDiff_const.smul hf.1, hf.2.1.smul_left (f := fun _ => c),
    (closure_mono (Function.support_const_smul_subset c f)).trans hf.2.2⟩

/-- The quadratic form `∫_Ω |(∇ + iA) f|² + α W |f|²` of the operator `-(∇ + iA)² + α W`, for `f ∈ C_c^∞(Ω)`. -/
def texForm (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m)) (α : ℝ) (f : Mom d → ℂ) : ℝ :=
  ∫ x in Ω, ((∑ a, ‖partialD a f x + berry χ a x * f x‖ ^ 2) + α * texW χ x * ‖f x‖ ^ 2)

/-- The value `λ_j`, `j ≥ 1`, that the variational principle gives for `-(∇ + iA)² + α W` in `Ω` with Dirichlet
conditions, for `α ≥ 0`, open `Ω` and a texture `χ`: the infimum over the `j`-dimensional spaces `V ⊂ C_c^∞(Ω)` of the
largest value of the form on the unit vectors of `V`. For `Ω = ∅` and `j ≥ 1` it is `∞`, because then there is no such
space. -/
def texLambda (Ω : Set (Mom d)) (χ : Mom d → EuclideanSpace ℂ (Fin m)) (α : ℝ) (j : ℕ) : ℝ≥0∞ :=
  sInf {Λ : ℝ≥0∞ | ∃ V : Submodule ℂ (Mom d → ℂ), V ≤ testSpace Ω ∧ FiniteDimensional ℂ V ∧ Module.finrank ℂ V = j ∧
    ∀ f ∈ V, ENNReal.ofReal (texForm Ω χ α f) ≤ Λ * ENNReal.ofReal (∫ x, ‖f x‖ ^ 2)}

end TexturePart

end HubbardTexture

namespace HubbardPlane

export HubbardTexture (Mom)

/-! ## The pair function (Section 5) -/

section PairPart

open MeasureTheory
open scoped ENNReal Matrix ComplexConjugate

section General

variable {M : Type*} [AddCommGroup M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The negative part `e_-(p) = (w(p) - μ)_-` of `e(p) = w(p) - μ`. -/
def negE (w : M → ℝ) (μ : ℝ) (p : M) : ℝ := max 0 (μ - w p)

/-- `𝓕 = ½ (e_- + e'_-)` of equation (5.4), where `e = w(p) - μ` and `e' = w(p') - μ`. -/
def pairF (w : M → ℝ) (μ : ℝ) (p p' : M) : ℝ := (negE w μ p + negE w μ p') / 2

/-- `𝓑 = (θ / 8) w(p - p')` of equation (5.4). -/
def pairB (θ : ℝ) (w : M → ℝ) (p p' : M) : ℝ := θ / 8 * w (p - p')

/-- `𝓖 = ½ ‖Φ(p) - Φ(p')‖²` of equation (5.4). -/
def pairG (Φ : M → F) (p p' : M) : ℝ := ‖Φ p - Φ p'‖ ^ 2 / 2

/-- `𝓓 = ½ (|e| + |e'|) - ‖Φ(p)‖² - ‖Φ(p')‖² + ⟨Φ(p), Φ(p')⟩` of equation (5.4), where `e = w(p) - μ` and
`e' = w(p') - μ`. The inner product is real. (For a complex space it is the real part.) -/
def pairD (w : M → ℝ) (μ : ℝ) (Φ : M → F) (p p' : M) : ℝ :=
  (|w p - μ| + |w p' - μ|) / 2 - ‖Φ p‖ ^ 2 - ‖Φ p'‖ ^ 2 + inner ℝ (Φ p) (Φ p')

/-- `β = 𝓕 / 2 - (2 𝓕 + 2 𝓑 - 𝓖)² / (8 𝓓)` of equation (5.5) as a real number, for `𝓓 ≠ 0`. (For `𝓓 = 0` Lean's
division by zero drops the last term. In Theorem 5.3 and Proposition 5.6 this occurs only on sets of measure zero.) -/
def pairBeta (θ : ℝ) (w : M → ℝ) (μ : ℝ) (Φ : M → F) (p p' : M) : ℝ :=
  pairF w μ p p' / 2 - (2 * pairF w μ p p' + 2 * pairB θ w p p' - pairG Φ p p') ^ 2 / (8 * pairD w μ Φ p p')

end General

/-! ### The form with time reversal, and the pair function as an integral -/

section Time

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M]

/-- The time reversal `Θ v = i σ_y v̄` on `ℂ²`, an antiunitary map (Section 5.2). -/
def trev (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![conj (v 1), -conj (v 0)]

/-- The Fourier transform of `Θ ψ` in terms of `ψ̂`: `(Θ ψ)^(p) = Θ (ψ̂(-p))`. -/
def trevHat (ψ : M → Fin 2 → ℂ) (p : M) : Fin 2 → ℂ := trev (ψ (-p))

/-- `𝔫(x) = 2 P(x) - tr P(x)`. For a projection `P(x)` of rank one this is `2 P(x) - 1 = 𝐧(x)·σ`, and for `P(x) = 0`
it is zero. -/
def signN (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • P - P.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- `S · 𝔫 (p, p') = Re tr S(p, p') 𝔫̂(p' - p)` with `S = Γ - Θ Γ Θ⁻¹` of equation (5.2). The arguments are `Nh = 𝔫̂`
and the Fourier transforms `ψ = (ψ̂_j)` of an orthonormal basis of the range of `Γ`. -/
def pairSN {n : ℕ} (Nh : M → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin n → M → Fin 2 → ℂ) (p p' : M) : ℝ :=
  HubbardTexture.pairX Nh ψ p p' - HubbardTexture.pairX Nh (fun j => trevHat (ψ j)) p p'

/-- The form of equation (5.3): `𝒬_θ(Γ) = Tr w Γ - (θ / 8) ∬ w(p - p') S · 𝔫 dp dp'`, for integrable integrands. In
Theorem 5.3 both are integrable. -/
def timeQ {n : ℕ} (ν : Measure M) (θ : ℝ) (w : M → ℝ) (Nh : M → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin n → M → Fin 2 → ℂ) : ℝ :=
  ∫ p, w p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν - θ / 8 * ∫ z : M × M, w (z.1 - z.2) * pairSN Nh ψ z.1 z.2 ∂ν.prod ν

/-- The integral of a measurable function with values in `[-∞, ∞]`: the integral of its positive part minus that of
its negative part. In Theorem 5.3 the first one is finite, so that no difference `∞ - ∞` occurs. -/
def eintegral {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → EReal) : EReal :=
  ((∫⁻ a, (f a).toENNReal ∂ν : ℝ≥0∞) : EReal) - ((∫⁻ a, (-f a).toENNReal ∂ν : ℝ≥0∞) : EReal)

/-- The pair function `Ξ(K) = ∫ β(p, p + K) dp` of equation (5.5). For `K ≠ 0`, if `e_-` is integrable and `𝓓 > 0`
almost everywhere, as in Theorem 5.3, then `β ≤ 𝓕 / 2` almost everywhere, and the value lies in `[-∞, ∞)`. -/
def pairJ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ν : Measure M) (θ : ℝ) (w : M → ℝ) (μ : ℝ) (Φ : M → F)
    (K : M) : EReal :=
  eintegral ν fun p => (pairBeta θ w μ Φ p (p + K) : EReal)

end Time

/-- The identities of equation (5.1) for a map `q` on a momentum space `M`: `q(0) = 0` and
`‖q(p) - q(p')‖² = w(p - p')`. So `w(p) = ‖q(p)‖²`. -/
def IsMomentumMap {M : Type*} [AddCommGroup M] {F : Type*} [NormedAddCommGroup F] (q : M → F) (w : M → ℝ) : Prop :=
  q 0 = 0 ∧ ∀ p p', ‖q p - q p'‖ ^ 2 = w (p - p')

/-! ### The choice in two dimensions (Section 5.5) -/

/-- `θ = 0.534`, the value of Section 5.5. -/
def theta0 : ℝ := 0.534

open Classical in
/-- `Φ₀(p) = 0` for `|p| ≤ 1` and `Φ₀(p) = (θ / 2)^{1/2} p (1 - |p|⁻⁴)` for `|p| ≥ 1`, equation (5.6), `θ ≥ 0`. -/
def Phi0 (θ : ℝ) (p : Mom 2) : Mom 2 := if 1 ≤ ‖p‖ then (Real.sqrt (θ / 2) * (1 - 1 / ‖p‖ ^ 4)) • p else 0

/-- The weight `w(p) = |p|²`. -/
def wSq {d : ℕ} (p : Mom d) : ℝ := ‖p‖ ^ 2

/-- The integrand `β₀(p, p + K)` of `Ξ₀(K)`: the function `β` for `w(p) = |p|²`, `μ = 1` and `Φ = Φ₀`. -/
def beta0 (θ : ℝ) (K p : Mom 2) : ℝ := pairBeta θ wSq 1 (Phi0 θ) p (p + K)

/-- `Ξ₀(K) = ∫ β₀(p, p + K) dp` with `dp / (2π)²`. For `θ = 0.534` the integral converges for every `K ≠ 0`
(Proposition 5.6). -/
def J0 (θ : ℝ) (K : Mom 2) : ℝ := ∫ p, beta0 θ K p ∂momMeasure 2

/-- `Ξ̄(K) = 8 Ξ₀(K) / (ρ₀ |K|²)` for `K ≠ 0`, with the density `ρ₀ = 1 / (4π)` of the filled disk. -/
def Hfun (θ : ℝ) (K : Mom 2) : ℝ := 8 * J0 θ K / (1 / (4 * Real.pi) * ‖K‖ ^ 2)

end PairPart

/-! ## Holes in the plane: Theorem 1.1 and Theorem 2.1 -/

section StatesPart

open Filter HubbardCoexistence HubbardDoping
open scoped InnerProductSpace

/-- `L_{1,2} = 1 / (8π)`. -/
def L12 : ℝ := 1 / (8 * Real.pi)

/-- For `0 < ρ < 1`: the upper limit, as `L → ∞` along the even tori `L ≥ 4` and `h / N → ρ`, of the smallest value of
`⟨K⟩ / N`, `K = Π V_hop Π + 2 d h`, over all states with `h` holes. -/
def eInftySup (d : Dim) (ρ : ℝ) : ℝ :=
  limsup (fun p : ℕ × ℕ => kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4)) (densityLimit d ρ)

/-- The constant `2π`. To leading order at low density `ρ`, free spinless fermions in the plane have the kinetic
energy `2π ρ²` per site. -/
def K2 : ℝ := 2 * Real.pi

/-- The kinetic energy of `h` holes, `K = Π V_hop Π + 4 h`, on the torus `(ℤ/Lℤ)²`. It is measured from the bottom of
the band: 4 is added for each hole. -/
def kineticOp (L : ℕ) [NeZero L] (h : ℕ) : Module.End ℂ (Fock (Site 2 L × Fin 2)) :=
  projectionOp (Site 2 L) * hoppingOp (torusGraph 2 L) * projectionOp (Site 2 L) + ((4 * h : ℝ) : ℂ) • 1

/-- The projection `p_x` onto the event that there is a hole at `x`: no electron with either spin. -/
def holeOp {L : ℕ} [NeZero L] (x : Site 2 L) : Module.End ℂ (Fock (Site 2 L × Fin 2)) :=
  (1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) * (1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))

/-- States, pure or mixed, with `h` holes and no doubly occupied site, for `h ≤ N`: positive operators of trace one
that are carried by this subspace. -/
def IsHoleState (L : ℕ) [NeZero L] (h : ℕ) (ρ : Module.End ℂ (Fock (Site 2 L × Fin 2))) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock (Site 2 L × Fin 2)) ρ = 1 ∧
    LinearMap.range ρ ≤ projectedSpace (Site 2 L) ⊓ electronSector (Site 2 L × Fin 2) (torusSites .d2 L - h)

end StatesPart

end HubbardPlane
