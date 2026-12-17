#!/usr/bin/env bash
# A macro that ties some outputs to constants but leaves the others without a function is kept as an opaque
# boundary when sequential gates are opaque (@blast -f), instead of failing the extraction.
source "$(dirname "$0")/common.sh"
sed '$d' "$repo/demo.lib" > mac.lib
cat >> mac.lib <<'LIB'
  cell(MACRO) {
    area : 100;
    pin(A) { direction : input; }
    pin(TIE) { direction : output; function : "1"; }
    pin(Y) { direction : output; }
  }
}
LIB
cat > top.v <<'RTL'
module top(input a, output y, output t);
  MACRO u (.A(a), .TIE(t), .Y(y));
endmodule
RTL
"$SN" -M top -L mac.lib -o top.sn top.v > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read top.sn; @blast -f; @ps; @check"
reject_log 'no supported bound function'
expect_log 'SN design is consistent'
echo 'PASS: opaque macro with partially modeled outputs'
