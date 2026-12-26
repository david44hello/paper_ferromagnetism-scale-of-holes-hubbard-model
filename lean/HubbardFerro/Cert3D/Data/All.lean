-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import HubbardFerro.Cert3D.Data.D01
public import HubbardFerro.Cert3D.Data.D02
public import HubbardFerro.Cert3D.Data.D03
public import HubbardFerro.Cert3D.Data.D04
public import HubbardFerro.Cert3D.Data.D05
public import HubbardFerro.Cert3D.Data.D06
public import HubbardFerro.Cert3D.Data.D07
public import HubbardFerro.Cert3D.Data.D08
public import HubbardFerro.Cert3D.Data.D09
public import HubbardFerro.Cert3D.Data.D10
public import HubbardFerro.Cert3D.Data.D11
public import HubbardFerro.Cert3D.Data.D12
public import HubbardFerro.Cert3D.Data.D13
public import HubbardFerro.Cert3D.Data.D14
public import HubbardFerro.Cert3D.Data.D15
public import HubbardFerro.Cert3D.Data.D16
public import HubbardFerro.Cert3D.Data.D17
public import HubbardFerro.Cert3D.Data.D18
public import HubbardFerro.Cert3D.Data.D19
public import HubbardFerro.Cert3D.Data.D20
public import HubbardFerro.Cert3D.Data.D21
public import HubbardFerro.Cert3D.Data.D22
public import HubbardFerro.Cert3D.Data.D23
public import HubbardFerro.Cert3D.Data.D24
public import HubbardFerro.Cert3D.Data.D25
public import HubbardFerro.Cert3D.Data.D26
public import HubbardFerro.Cert3D.Data.D27
public import HubbardFerro.Cert3D.Data.D28
public import HubbardFerro.Cert3D.Data.D29
public import HubbardFerro.Cert3D.Data.D30
public import HubbardFerro.Cert3D.Data.D31
public import HubbardFerro.Cert3D.Data.D32
public import HubbardFerro.Cert3D.Data.D33
public import HubbardFerro.Cert3D.Data.D34
public import HubbardFerro.Cert3D.Data.D35

/-! # The whole certificate -/

@[expose] public section

namespace HubbardFerro.Cert3D.Cert

theorem chain_all : Chain 327 6553600 :=
  chain01
    |>.trans chain02
    |>.trans chain03
    |>.trans chain04
    |>.trans chain05
    |>.trans chain06
    |>.trans chain07
    |>.trans chain08
    |>.trans chain09
    |>.trans chain10
    |>.trans chain11
    |>.trans chain12
    |>.trans chain13
    |>.trans chain14
    |>.trans chain15
    |>.trans chain16
    |>.trans chain17
    |>.trans chain18
    |>.trans chain19
    |>.trans chain20
    |>.trans chain21
    |>.trans chain22
    |>.trans chain23
    |>.trans chain24
    |>.trans chain25
    |>.trans chain26
    |>.trans chain27
    |>.trans chain28
    |>.trans chain29
    |>.trans chain30
    |>.trans chain31
    |>.trans chain32
    |>.trans chain33
    |>.trans chain34
    |>.trans chain35

end HubbardFerro.Cert3D.Cert
