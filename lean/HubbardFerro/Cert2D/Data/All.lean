-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Data.D01
public import HubbardFerro.Cert2D.Data.D02
public import HubbardFerro.Cert2D.Data.D03
public import HubbardFerro.Cert2D.Data.D04
public import HubbardFerro.Cert2D.Data.D05
public import HubbardFerro.Cert2D.Data.D06
public import HubbardFerro.Cert2D.Data.D07
public import HubbardFerro.Cert2D.Data.D08
public import HubbardFerro.Cert2D.Data.D09
public import HubbardFerro.Cert2D.Data.D10
public import HubbardFerro.Cert2D.Data.D11
public import HubbardFerro.Cert2D.Data.D12
public import HubbardFerro.Cert2D.Data.D13
public import HubbardFerro.Cert2D.Data.D14
public import HubbardFerro.Cert2D.Data.D15
public import HubbardFerro.Cert2D.Data.D16
public import HubbardFerro.Cert2D.Data.D17
public import HubbardFerro.Cert2D.Data.D18
public import HubbardFerro.Cert2D.Data.D19
public import HubbardFerro.Cert2D.Data.D20

/-! # The whole certificate -/

@[expose] public section

namespace HubbardFerro.Cert2D.Cert

theorem chain_all : Chain 535 42863817 429582633241 :=
  chain01
    |>.trans chain02|>.trans chain03|>.trans chain04|>.trans chain05|>.trans chain06|>.trans chain07
    |>.trans chain08|>.trans chain09|>.trans chain10|>.trans chain11|>.trans chain12|>.trans chain13
    |>.trans chain14|>.trans chain15|>.trans chain16|>.trans chain17|>.trans chain18|>.trans chain19
    |>.trans chain20

end HubbardFerro.Cert2D.Cert
