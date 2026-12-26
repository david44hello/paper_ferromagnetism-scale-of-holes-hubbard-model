-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Pair.Data.D01
public import HubbardTexture.Pair.Data.D02
public import HubbardTexture.Pair.Data.D03
public import HubbardTexture.Pair.Data.D04
public import HubbardTexture.Pair.Data.D05
public import HubbardTexture.Pair.Data.D06
public import HubbardTexture.Pair.Data.D07
public import HubbardTexture.Pair.Data.D08
public import HubbardTexture.Pair.Data.D09
public import HubbardTexture.Pair.Data.D10
public import HubbardTexture.Pair.Data.D11
public import HubbardTexture.Pair.Data.D12
public import HubbardTexture.Pair.Data.D13
public import HubbardTexture.Pair.Data.D14
public import HubbardTexture.Pair.Data.D15
public import HubbardTexture.Pair.Data.D16
public import HubbardTexture.Pair.Data.D17
public import HubbardTexture.Pair.Data.D18
public import HubbardTexture.Pair.Data.D19
public import HubbardTexture.Pair.Data.D20
public import HubbardTexture.Pair.Data.D21

/-! # The whole certificate -/

@[expose] public section

namespace HubbardTexture.Cert

theorem chain_all : Chain 631 6553600 :=
  chain01
    |>.trans chain02|>.trans chain03|>.trans chain04|>.trans chain05|>.trans chain06|>.trans chain07
    |>.trans chain08|>.trans chain09|>.trans chain10|>.trans chain11|>.trans chain12|>.trans chain13
    |>.trans chain14|>.trans chain15|>.trans chain16|>.trans chain17|>.trans chain18|>.trans chain19
    |>.trans chain20|>.trans chain21

end HubbardTexture.Cert
