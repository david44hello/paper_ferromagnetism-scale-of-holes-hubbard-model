-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Cert2D.Certificate
public import HubbardFerro.Cert3D.Certificate
public import HubbardFerro.Excess.FermiShell
public import HubbardFerro.Excess.Lemma21Core
public import HubbardFerro.Excess.Lemma22
public import HubbardFerro.Excess.LatticeJ2D
public import HubbardFerro.Excess.LatticeJ3D
public import HubbardFerro.Excess.LatticeJ
public import HubbardFerro.Total.Section3
public import HubbardFerro.Total.RetainedExcess
public import HubbardFerro.Holes.TraceNorm
public import HubbardFerro.Holes.CARAndDPP
public import HubbardFerro.Spins.Section43
public import HubbardFerro.Hubbard.Section44
public import HubbardFerro.Sec45.EveryDistance
public import HubbardFerro.Typical.Section41
public import HubbardFerro.Typical.InfiniteLimit
public import HubbardFerro.Hooks

/-!
# HubbardFerro: Light doping makes the strongly repulsive Hubbard model ferromagnetic on the scale of the holes

Root module exporting the complete Lean 4 formalization of *Light Doping Makes the Strongly Repulsive Hubbard Model Ferromagnetic on the Scale of the Holes*:
- Theorems 1.1 and 1.2 (finite `U`, `U = ∞`, iterated thermodynamic limit, mean hole counts)
- Lemmas 2.1, 2.2, and 3.1(a)–(b), with a finite-weight form of 3.1(c)
- Shifted-`θ'` kernel certificates for nonzero momenta in 2D and 3D
- Existence and uniqueness of the limiting determinantal point process
- Modular intermediate interfaces (`HubbardFerro.Hooks`)
-/
