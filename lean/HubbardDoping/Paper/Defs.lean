-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Defs
public import HubbardCoexistence.Defs.All
public import HubbardDoping.Weyl.Ball
public import HubbardDoping.Trace.Defs

/-! # Definitions for the main theorems

The Hubbard and projected `t-J` Hamiltonians, the ground energies `E_h`, `F_h`, the doping energies `X_h`, `Y_h`, the
scale `R`, the exchange density `a`, local spin states and their mixtures are those of `HubbardCoexistence`. -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open Filter Topology HubbardCoexistence
open HubbardDoping.Weyl (weylK)

end HubbardDoping
