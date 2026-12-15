#!/usr/bin/env bash
# A library cell with no function (for example a synchronizer) is kept as an opaque boundary
# when sequential gates are opaque (@blast -f), instead of failing the extraction.
source "$(dirname "$0")/common.sh"
sed '$d' "$repo/demo.lib" > opaque.lib
cat >> opaque.lib <<'LIB'
  cell(SYNC) {
    area : 3;
    pin(D) { direction : input; }
    pin(Q) { direction : output; }
  }
}
LIB
cat > top.v <<'RTL'
module top(input a, input b, output y);
  wire w;
  SYNC u(.D(a & b), .Q(w));
  assign y = ~w;
endmodule
RTL
"$SN" -M top -L opaque.lib -o top.sn top.v > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read top.sn; @read_lib opaque.lib; @blast -f; @ps; @check"
reject_log 'no supported bound function'
expect_log 'SN design is consistent'
echo 'PASS: opaque function-less cell'
