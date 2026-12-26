-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Notation

/-! # The checker of the certificate in two dimensions

Everything here is a computation with natural numbers. Let `O = 2³²`. The variables are `A = |p|² = a / O`,
`B = |p + K|² = b / O` and `k = |K|²`, and the certificate treats an interval `k₁ / O ≤ k ≤ k₂ / O`. The number `θ` is
`tn / 1000`. The plane is divided into columns `a₀ ≤ O A < a₁`, and a column into cells `b₀ ≤ O B < b₁`.

In a column the function `-4 β` (plus a known function) is bounded from above by
`r = (bilinear function of A, B) - z + g W²` with `W² = 4 A B - (A + B - k)²`. The integral of `r` over the column is `π` times a
polynomial. From this we subtract a lower bound of the integral of the difference over the cells in the interior.

Values of functions are in units of `2⁻⁹⁶`, integrals in units of `2⁻¹²⁸`. The kernel evaluates these definitions. So the
operations are those that it computes with big numbers directly. -/

@[expose] public section

namespace HubbardFerro.Cert2D.Cert

local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:75 (priority := high) " ^ " => Nat.pow
local infix:50 (priority := high) " ≤? " => Nat.ble
local infix:50 (priority := high) " <? " => Nat.blt

/-- The maximum. -/
def mx (x y : ℕ) : ℕ := bif x ≤? y then y else x

/-- The distance of two numbers. -/
def dist (x y : ℕ) : ℕ := (x - y) + (y - x)

/-- `1 - 1 / A²` for `A ≥ 1`, and `0` for `A ≤ 1`, rounded up, in units of `1 / O`. -/
def uN (a : ℕ) : ℕ := bif a ≤? 4294967296 then 0 else 4294967296 - 2 ^ 96 / (a * a)

/-- `(x₁ - x₀)² / (4 x₀³)` for an interval outside of the disk, and `0` inside, in units of `2⁻⁹⁶`. -/
def eN (x₀ x₁ : ℕ) : ℕ := bif x₁ ≤? 4294967296 then 0 else (x₁ - x₀) ^ 2 * 2 ^ 126 / x₀ ^ 3 + 1

/-- The bound of `T² / (8 D)` at a corner, for `T` and `D` in units of `2⁻⁹⁶ / 1000`. Here `u, v` are the values of `uN`, `M` is
`4 (1 - A)₊` if exactly one point is inside, and `ET, ED` are the errors. If `D` is not positive, the value is `2⁶⁰⁰`. -/
def phiN (tn k a b u v M ET ED : ℕ) : ℕ :=
  let c := u * v
  let p := a * u ^ 2
  let q := b * v ^ 2
  let P := p + q + k * c
  let N := (a + b) * c
  let D := 2000 * (dist a 4294967296 + dist b 4294967296) * 2 ^ 64 + tn * N
  let E := tn * (P + p + q) + ED
  bif E <? D then (dist (M + tn * (k * 2 ^ 64 + N)) (tn * P) + ET) ^ 2 / (8000 * (D - E)) + 1 else 2 ^ 600

/-- Thirty-six times the integral of the product of two bilinear functions over the unit square, from the corner values. -/
def dot (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℕ) : ℕ :=
  (4 * x₀₀ + 2 * x₀₁ + (2 * x₁₀ + x₁₁)) * y₀₀ + (2 * x₀₀ + 4 * x₀₁ + (x₁₀ + 2 * x₁₁)) * y₀₁
    + ((2 * x₀₀ + x₀₁ + (4 * x₁₀ + 2 * x₁₁)) * y₁₀ + (x₀₀ + 2 * x₀₁ + (2 * x₁₀ + 4 * x₁₁)) * y₁₁)

/-- The data of a column: the upper end `a₁`, the number `n` of cells, the first and the last node, the four values that
determine the bilinear function, `g`, the numbers `z` for `k₁` and for `k₂`, and the packed list of the cells. -/
structure Col where
  /-- the upper end -/
  a₁ : ℕ
  /-- the number of cells -/
  n : ℕ
  /-- the first node -/
  lo : ℕ
  /-- the last node -/
  hi : ℕ
  /-- the bilinear function at `(a₀, lo)` divided by `hi - lo` -/
  s₀₀ : ℕ
  /-- the bilinear function at `(a₀, hi)` divided by `hi - lo` -/
  s₀₁ : ℕ
  /-- the bilinear function at `(a₁, lo)` divided by `hi - lo` -/
  s₁₀ : ℕ
  /-- the bilinear function at `(a₁, hi)` divided by `hi - lo` -/
  s₁₁ : ℕ
  /-- the coefficient of `W²` -/
  g : ℕ
  /-- the constant for `k₁` -/
  z₁ : ℕ
  /-- the constant for `k₂` -/
  z₂ : ℕ
  /-- the cells, 96 bits for each -/
  cells : ℕ

/-- The factor of the pair term: a column inside counts the cells outside twice; a column outside counts the cells above the
column twice, the cells below the column not at all. -/
def fac (a₀ a₁ b₁ : ℕ) : ℕ :=
  bif a₁ ≤? 4294967296 then (bif b₁ ≤? 4294967296 then 1 else 2)
  else bif b₁ ≤? a₀ then 0 else bif b₁ ≤? a₁ then 1 else 2

/-- The ends of the cell do not enclose a value where the formula changes. -/
def sideOK (a₀ a₁ b₀ b₁ : ℕ) : Bool :=
  (b₀ <? b₁) && bif a₁ ≤? 4294967296 then (b₁ ≤? 4294967296) || (4294967296 ≤? b₀) else (b₁ ≤? a₀) || (a₀ ≤? b₀)

/-- The known function that was added: `2 + θ k / 2` if both points are inside, `2 A` if only `p` is inside. -/
def posN (tn a₁ b₁ k a : ℕ) : ℕ :=
  bif a₁ ≤? 4294967296 then (bif b₁ ≤? 4294967296 then 2 ^ 97 + tn * k * 2 ^ 64 / 2000 + 1 else a * 2 ^ 65) else 0

/-- `(A + B - k)²`. -/
def vN (a b k : ℕ) : ℕ := dist (a + b) k ^ 2

/-- The error of the function `|Φ₀(p) - Φ₀(p + K)|²` on the cell, in units of `2⁻⁹⁶`. -/
def errN (k₁ k₂ a₀ a₁ b₀ b₁ eA eB : ℕ) : ℕ :=
  4 * (eA + eB) + (a₁ + b₁ + k₂) * 2 ^ 35 + bif a₁ ≤? 4294967296 then 0 else
    eA + eB + 3 * (eA * mx (b₁ - k₁) (k₂ - b₀) + eB * mx (a₁ - k₁) (k₂ - a₀)) / 2 ^ 32 + 1

/-- `4 (1 - A)` if exactly one point is inside of the disk. -/
def mixN (a₁ b₁ a : ℕ) : ℕ :=
  bif (a₁ ≤? 4294967296) && !(b₁ ≤? 4294967296) then 4000 * (4294967296 - a) * 2 ^ 64 else 0

/-- The pair term at a corner, with its factor. -/
def pairN (tn F k a b u v M E Ew : ℕ) : ℕ :=
  bif Nat.beq F 0 then 0 else F * phiN tn k a b u v M (tn * E) (tn * (E + Ew))

/-- The bilinear part and the positive part of `g W²` of the majorant at a corner. -/
def upN (C : Col) (s₀ s₁ a b : ℕ) : ℕ := (C.hi - b) * s₀ + (b - C.lo) * s₁ + C.g * (4 * a * b)

/-- The other parts of the majorant, the known function `P` and the pair term `h` at a corner. -/
def lowN (g z P h a b k : ℕ) : ℕ := z + P + h + g * vN a b k

/-- The majorant is large enough at the eight corners. The function `f` receives the differences. -/
def resid (tn k₁ k₂ a₀ a₁ : ℕ) (C : Col) (b₀ b₁ h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  let R₀₀ := upN C C.s₀₀ C.s₀₁ a₀ b₀
  let R₀₁ := upN C C.s₀₀ C.s₀₁ a₀ b₁
  let R₁₀ := upN C C.s₁₀ C.s₁₁ a₁ b₀
  let R₁₁ := upN C C.s₁₀ C.s₁₁ a₁ b₁
  let L₀₀ := lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₀) h₀₀ a₀ b₀ k₁
  let L₀₁ := lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₀) h₀₁ a₀ b₁ k₁
  let L₁₀ := lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₁) h₁₀ a₁ b₀ k₁
  let L₁₁ := lowN C.g C.z₁ (posN tn a₁ b₁ k₁ a₁) h₁₁ a₁ b₁ k₁
  let K₀₀ := lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₀) l₀₀ a₀ b₀ k₂
  let K₀₁ := lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₀) l₀₁ a₀ b₁ k₂
  let K₁₀ := lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₁) l₁₀ a₁ b₀ k₂
  let K₁₁ := lowN C.g C.z₂ (posN tn a₁ b₁ k₂ a₁) l₁₁ a₁ b₁ k₂
  ((L₀₀ ≤? R₀₀) && ((L₀₁ ≤? R₀₁) && ((L₁₀ ≤? R₁₀) && ((L₁₁ ≤? R₁₁)
    && ((K₀₀ ≤? R₀₀) && ((K₀₁ ≤? R₀₁) && ((K₁₀ ≤? R₁₀) && (K₁₁ ≤? R₁₁))))))))
  && f (R₀₀ - L₀₀) (R₀₁ - L₀₁) (R₁₀ - L₁₀) (R₁₁ - L₁₁) (R₀₀ - K₀₀) (R₀₁ - K₀₁) (R₁₀ - K₁₀) (R₁₁ - K₁₁)

/-- The corner is in the interior of the domain, and the lower bound of the weight is not negative there. -/
def cornOK (M d a b k : ℕ) : Bool := (vN a b k <? 4 * a * b) && (4 * a * b + d ≤? M + vN a b k)

/-- The lower bound of the weight, times `2 m³`. -/
def wLow (M d a b k : ℕ) : ℕ := M + vN a b k - (4 * a * b + d)

/-- The upper bound of the weight, times `2 m³`. -/
def wUp (m a b k : ℕ) : ℕ := m ^ 2 + m ^ 4 / (4 * a * b - vN a b k) + 1

/-- The integral of a bilinear function with the lower weight, for a cell in the interior of the domain. The number `m` is
close to `W`. The function `f` receives the three coefficients. -/
def weigh (k₁ k₂ a₀ a₁ b₀ b₁ m r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let M := 3 * m ^ 2
  let d := (2 * ((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2) + 3 * (k₂ - k₁) ^ 2) / 12 + 1
  ((0 <? m) && (cornOK M d a₀ b₀ k₁ && (cornOK M d a₀ b₁ k₁ && (cornOK M d a₁ b₀ k₁ && (cornOK M d a₁ b₁ k₁
      && (cornOK M d a₀ b₀ k₂ && (cornOK M d a₀ b₁ k₂ && (cornOK M d a₁ b₀ k₂ && cornOK M d a₁ b₁ k₂))))))))
  && (let v₀₀ := wLow M d a₀ b₀ k₁
    let v₀₁ := wLow M d a₀ b₁ k₁
    let v₁₀ := wLow M d a₁ b₀ k₁
    let v₁₁ := wLow M d a₁ b₁ k₁
    let w₀₀ := wLow M d a₀ b₀ k₂
    let w₀₁ := wLow M d a₀ b₁ k₂
    let w₁₀ := wLow M d a₁ b₀ k₂
    let w₁₁ := wLow M d a₁ b₁ k₂
    let c := (a₁ - a₀) * (b₁ - b₀)
    let D := 72 * m ^ 3
    f (c * dot r₀₀ r₀₁ r₁₀ r₁₁ v₀₀ v₀₁ v₁₀ v₁₁ / D)
      (c * (dot r₀₀ r₀₁ r₁₀ r₁₁ w₀₀ w₀₁ w₁₀ w₁₁ + dot t₀₀ t₀₁ t₁₀ t₁₁ v₀₀ v₀₁ v₁₀ v₁₁) / D)
      (c * dot t₀₀ t₀₁ t₁₀ t₁₁ w₀₀ w₀₁ w₁₀ w₁₁ / D))

/-- The integral of the pair term with the upper weight. -/
def weighUp (k₁ k₂ a₀ a₁ b₀ b₁ m h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let v₀₀ := wUp m a₀ b₀ k₁
  let v₀₁ := wUp m a₀ b₁ k₁
  let v₁₀ := wUp m a₁ b₀ k₁
  let v₁₁ := wUp m a₁ b₁ k₁
  let w₀₀ := wUp m a₀ b₀ k₂
  let w₀₁ := wUp m a₀ b₁ k₂
  let w₁₀ := wUp m a₁ b₀ k₂
  let w₁₁ := wUp m a₁ b₁ k₂
  let c := (a₁ - a₀) * (b₁ - b₀)
  let D := 72 * m ^ 3
  f (c * dot h₀₀ h₀₁ h₁₀ h₁₁ v₀₀ v₀₁ v₁₀ v₁₁ / D + 1)
    (c * (dot h₀₀ h₀₁ h₁₀ h₁₁ w₀₀ w₀₁ w₁₀ w₁₁ + dot l₀₀ l₀₁ l₁₀ l₁₁ v₀₀ v₀₁ v₁₀ v₁₁) / D + 1)
    (c * dot l₀₀ l₀₁ l₁₀ l₁₁ w₀₀ w₀₁ w₁₀ w₁₁ / D + 1)

/-- The number `j` is a bound of the integral of `1 / (|A - 1| + |B - 1|)` over the cell. -/
def nearOK (k₁ k₂ a₀ a₁ b₀ b₁ j : ℕ) : Bool :=
  let S := (a₁ - a₀) + (b₁ - b₀)
  let q := j ^ 2
  let c := fun a b k : ℕ => S ^ 2 * 2 ^ 64 + q * vN a b k ≤? q * (4 * a * b)
  ((bif (a₁ ≤? 4294967296) && !(b₁ ≤? 4294967296) then 4 else 20) * S * 2 ^ 64 ≤? q * k₁)
    || (c a₀ b₀ k₁ && (c a₀ b₁ k₁ && (c a₁ b₀ k₁ && (c a₁ b₁ k₁
      && (c a₀ b₀ k₂ && (c a₀ b₁ k₂ && (c a₁ b₀ k₂ && c a₁ b₁ k₂)))))))

/-- The part of the pair term next to `|p| = |p + K| = 1`, where the denominator vanishes. -/
def nearN (tn k₂ F a₀ a₁ b₀ b₁ j : ℕ) : ℕ :=
  let S := (a₁ - a₀) + (b₁ - b₀)
  let V := tn * k₂ * 2 ^ 32 + 8 * tn * S ^ 2 +
    bif (a₁ ≤? 4294967296) && !(b₁ ≤? 4294967296) then 4000 * (a₁ - a₀) * 2 ^ 32 else 0
  F * V ^ 2 * j / (8000 * (8589934592000 - 12 * tn * S)) + 1

/-- A cell with the corner `A = B = 1`. -/
def near (tn k₁ k₂ F a₀ a₁ b₀ b₁ j : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  let x := nearN tn k₂ F a₀ a₁ b₀ b₁ j
  ((Nat.beq a₀ 4294967296 || Nat.beq a₁ 4294967296) && ((Nat.beq b₀ 4294967296 || Nat.beq b₁ 4294967296)
    && ((12 * tn * ((a₁ - a₀) + (b₁ - b₀)) <? 8589934592000) && nearOK k₁ k₂ a₀ a₁ b₀ b₁ j)))
  && f x (2 * x) x 0 0 0

/-- One cell in the interior or at the edge of the domain, for given values of the pair term. -/
def cellH (tn k₁ k₂ a₀ a₁ : ℕ) (C : Col) (b₀ b₁ kind m h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  (h₀₀ + h₀₁ + (h₁₀ + h₁₁) + (l₀₀ + l₀₁ + (l₁₀ + l₁₁)) <? 2 ^ 600) &&
    bif Nat.beq kind 0 then
      resid tn k₁ k₂ a₀ a₁ C b₀ b₁ h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ fun _ _ _ _ _ _ _ _ => f 0 0 0 0 0 0
    else bif Nat.beq kind 1 then
      resid tn k₁ k₂ a₀ a₁ C b₀ b₁ h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ fun r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ =>
        weigh k₁ k₂ a₀ a₁ b₀ b₁ m r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ fun q₀ q₁ q₂ => f 0 0 0 q₀ q₁ q₂
    else
      resid tn k₁ k₂ a₀ a₁ C b₀ b₁ 0 0 0 0 0 0 0 0 fun r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ =>
        weigh k₁ k₂ a₀ a₁ b₀ b₁ m r₀₀ r₀₁ r₁₀ r₁₁ t₀₀ t₀₁ t₁₀ t₁₁ fun q₀ q₁ q₂ =>
          weighUp k₁ k₂ a₀ a₁ b₀ b₁ m h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ fun p₀ p₁ p₂ => f p₀ p₁ p₂ q₀ q₁ q₂

/-- One cell. The function `f` receives the three coefficients of the terms to be added and of those to be subtracted. The
kind `0` is a cell at the edge of the domain, `1` and `2` are cells in the interior (without and with a separate integral of the
pair term), and `3` is a cell with the corner `A = B = 1`. -/
def cell (tn k₁ k₂ a₀ a₁ u₀ u₁ eA : ℕ) (C : Col) (b₀ b₁ kind m : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  sideOK a₀ a₁ b₀ b₁ &&
    bif Nat.beq kind 3 then
      resid tn k₁ k₂ a₀ a₁ C b₀ b₁ 0 0 0 0 0 0 0 0 fun _ _ _ _ _ _ _ _ =>
        near tn k₁ k₂ (fac a₀ a₁ b₁) a₀ a₁ b₀ b₁ m f
    else
      let F := fac a₀ a₁ b₁
      let v₀ := uN b₀
      let v₁ := uN b₁
      let eB := eN b₀ b₁
      let E := errN k₁ k₂ a₀ a₁ b₀ b₁ eA eB
      let Ew := 4 * (eA + eB)
      let M₀ := mixN a₁ b₁ a₀
      let M₁ := mixN a₁ b₁ a₁
      cellH tn k₁ k₂ a₀ a₁ C b₀ b₁ kind m
        (pairN tn F k₁ a₀ b₀ u₀ v₀ M₀ E Ew) (pairN tn F k₁ a₀ b₁ u₀ v₁ M₀ E Ew)
        (pairN tn F k₁ a₁ b₀ u₁ v₀ M₁ E Ew) (pairN tn F k₁ a₁ b₁ u₁ v₁ M₁ E Ew)
        (pairN tn F k₂ a₀ b₀ u₀ v₀ M₀ E Ew) (pairN tn F k₂ a₀ b₁ u₀ v₁ M₀ E Ew)
        (pairN tn F k₂ a₁ b₀ u₁ v₀ M₁ E Ew) (pairN tn F k₂ a₁ b₁ u₁ v₁ M₁ E Ew) f

/-- The cells of a column, from the node `b₀` on. The packed list `s` has 96 bits for every cell: the upper end, the kind and
the number `m`. -/
def cells (tn k₁ k₂ a₀ a₁ u₀ u₁ eA : ℕ) (C : Col) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, b₀, _, p₀, p₁, p₂, q₀, q₁, q₂ => Nat.beq b₀ C.hi && f p₀ p₁ p₂ q₀ q₁ q₂
  | .succ n, b₀, s, p₀, p₁, p₂, q₀, q₁, q₂ =>
    let b₁ := s % 281474976710656
    cell tn k₁ k₂ a₀ a₁ u₀ u₁ eA C b₀ b₁ (s / 281474976710656 % 4) (s / 1125899906842624 % 70368744177664)
      fun x₀ x₁ x₂ y₀ y₁ y₂ => cells tn k₁ k₂ a₀ a₁ u₀ u₁ eA C f n b₁ (s / 79228162514264337593543950336)
        (p₀ + x₀) (p₁ + x₁) (p₂ + x₂) (q₀ + y₀) (q₁ + y₁) (q₂ + y₂)

/-- The integral of the majorant over the column, for one value of `k`. -/
def exactN (a₀ a₁ : ℕ) (C : Col) (z k : ℕ) : ℕ :=
  let t₀ := 2 * a₀ + a₁ + 3 * k
  let t₁ := a₀ + 2 * a₁ + 3 * k
  (a₁ - a₀) * ((C.s₀₀ + C.s₁₀) * (3 * C.hi) + (C.s₀₁ * t₀ + C.s₁₁ * t₁) + 6 * C.g * k * (a₀ + a₁)
    - ((C.s₀₁ + C.s₁₁) * (3 * C.lo) + (C.s₀₀ * t₀ + C.s₁₀ * t₁) + 6 * z)) * 314159265358979323847 / 600000000000000000000 + 1

/-- The nodes of the column reach the boundary of the domain. -/
def edgeOK (k₁ k₂ a₀ a₁ lo hi : ℕ) : Bool :=
  (4 * a₁ * k₂ ≤? (hi - (a₁ + k₂)) ^ 2) && (Nat.beq lo 0 || (((k₂ ≤? a₀) && (4 * a₀ * k₂ ≤? (a₀ + k₂ - lo) ^ 2))
    || ((a₁ ≤? k₁) && (4 * a₁ * k₁ ≤? (a₁ + k₁ - lo) ^ 2))))

/-- The columns from `a₀` on. The last one has to end at `R`. -/
def columns (tn k₁ k₂ R : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    List Col → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], a₀, p₀, p₁, p₂, q₀, q₁, q₂ => Nat.beq a₀ R && f p₀ p₁ p₂ q₀ q₁ q₂
  | C :: rest, a₀, p₀, p₁, p₂, q₀, q₁, q₂ =>
    bif (a₀ <? C.a₁) && (((C.a₁ ≤? 4294967296) || (4294967296 ≤? a₀)) && edgeOK k₁ k₂ a₀ C.a₁ C.lo C.hi) then
      let e₁ := exactN a₀ C.a₁ C C.z₁ k₁
      let e₂ := exactN a₀ C.a₁ C C.z₂ k₂
      cells tn k₁ k₂ a₀ C.a₁ (uN a₀) (uN C.a₁) (eN a₀ C.a₁) C (columns tn k₁ k₂ R f rest C.a₁)
        C.n C.lo C.cells (p₀ + e₁) (p₁ + (e₁ + e₂)) (p₂ + e₂) q₀ q₁ q₂
    else false

/-- The part `|p|² ≥ R`, `|p + K|² ≥ R`. -/
def tailN (tn k R : ℕ) : ℕ :=
  let w := 2 ^ 96 / R ^ 2 + 1
  let N := k + 8 * k * w * (4294967296 + w) / 2 ^ 64 + 1
  let D := (2000 - tn) * (2 * R)
  let E := 4000 * 4294967296 + tn * N
  bif E <? D then 126 * tn ^ 2 * k ^ 2 * (4294967296 + w) ^ 2 * 2 ^ 128 / (10000 * (D - E) * R ^ 3) + 1 else 2 ^ 600

/-- A lower bound of `2 π - (π / 80) min k 4`, in units of `2⁻¹²⁸`. -/
def goalN (k : ℕ) : ℕ :=
  314159265358979323846 * (858993459200 - bif k ≤? 17179869184 then k else 17179869184) * 2 ^ 96 / 10000000000000000000000

/-- The check for the interval `k₁ / O ≤ |K|² ≤ k₂ / O`. -/
def intervalOK (tn k₁ k₂ R : ℕ) (cols : List Col) : Bool :=
  (0 <? k₁) && ((k₁ <? k₂) && (((k₂ ≤? 17179869184) || (17179869184 ≤? k₁)) && ((4294967296 <? R) && ((tn <? 562) &&
    columns tn k₁ k₂ R (fun p₀ p₁ p₂ q₀ q₁ q₂ =>
      let t := tailN tn k₂ R
      let g₁ := goalN k₁
      let g₂ := goalN k₂
      (t <? 2 ^ 600) && ((p₀ + t ≤? q₀ + g₁) && ((p₁ + 2 * t ≤? q₁ + (g₁ + g₂)) && (p₂ + t ≤? q₂ + g₂)))) cols 0 0 0 0 0 0 0))))

/-- The values of `|K|²` between `a / 2³²` and `b / 2³²` are covered by accepted intervals. -/
inductive Chain (tn : ℕ) : ℕ → ℕ → Prop
  | refl (a : ℕ) : Chain tn a a
  | step {a b c R : ℕ} {cols : List Col} (h : Chain tn a b) (h' : intervalOK tn b c R cols = true) : Chain tn a c

theorem Chain.trans {tn a b c : ℕ} (h : Chain tn a b) (h' : Chain tn b c) : Chain tn a c := by
  induction h' with
  | refl => exact h
  | step _ h2 ih => exact .step ih h2

end HubbardFerro.Cert2D.Cert
