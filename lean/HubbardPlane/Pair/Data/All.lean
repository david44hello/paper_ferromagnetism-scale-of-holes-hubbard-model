-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.Data.D01
public import HubbardPlane.Pair.Data.D02
public import HubbardPlane.Pair.Data.D03
public import HubbardPlane.Pair.Data.D04
public import HubbardPlane.Pair.Data.D05
public import HubbardPlane.Pair.Data.D06
public import HubbardPlane.Pair.Data.D07
public import HubbardPlane.Pair.Data.D08
public import HubbardPlane.Pair.Data.D09
public import HubbardPlane.Pair.Data.D10
public import HubbardPlane.Pair.Data.D11
public import HubbardPlane.Pair.Data.D12
public import HubbardPlane.Pair.Data.D13
public import HubbardPlane.Pair.Data.D14
public import HubbardPlane.Pair.Data.D15
public import HubbardPlane.Pair.Data.D16
public import HubbardPlane.Pair.Data.D17
public import HubbardPlane.Pair.Data.D18
public import HubbardPlane.Pair.Data.D19
public import HubbardPlane.Pair.Data.D20
public import HubbardPlane.Pair.Data.D21
public import HubbardPlane.Pair.Data.D22
public import HubbardPlane.Pair.Data.D23
public import HubbardPlane.Pair.Data.D24
public import HubbardPlane.Pair.Data.D25
public import HubbardPlane.Pair.Data.D26
public import HubbardPlane.Pair.Data.D27
public import HubbardPlane.Pair.Data.D28
public import HubbardPlane.Pair.Data.D29
public import HubbardPlane.Pair.Data.D30
public import HubbardPlane.Pair.Data.D31
public import HubbardPlane.Pair.Data.D32
public import HubbardPlane.Pair.Data.D33
public import HubbardPlane.Pair.Data.D34
public import HubbardPlane.Pair.Data.D35
public import HubbardPlane.Pair.Data.D36
public import HubbardPlane.Pair.Data.D37
public import HubbardPlane.Pair.Data.D38
public import HubbardPlane.Pair.Data.D39
public import HubbardPlane.Pair.Data.D40
public import HubbardPlane.Pair.Data.D41
public import HubbardPlane.Pair.Data.D42
public import HubbardPlane.Pair.Data.D43

/-! # The whole certificate -/

@[expose] public section

namespace HubbardPlane.Cert

theorem chain_all : Chain 534 42863817 429582633241 :=
  chain01
    |>.trans chain02|>.trans chain03|>.trans chain04|>.trans chain05|>.trans chain06|>.trans chain07
    |>.trans chain08|>.trans chain09|>.trans chain10|>.trans chain11|>.trans chain12|>.trans chain13
    |>.trans chain14|>.trans chain15|>.trans chain16|>.trans chain17|>.trans chain18|>.trans chain19
    |>.trans chain20|>.trans chain21|>.trans chain22|>.trans chain23|>.trans chain24|>.trans chain25
    |>.trans chain26|>.trans chain27|>.trans chain28|>.trans chain29|>.trans chain30|>.trans chain31
    |>.trans chain32|>.trans chain33|>.trans chain34|>.trans chain35|>.trans chain36|>.trans chain37
    |>.trans chain38|>.trans chain39|>.trans chain40|>.trans chain41|>.trans chain42|>.trans chain43

end HubbardPlane.Cert
