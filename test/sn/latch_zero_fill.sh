#!/usr/bin/env bash
# A latch whose held bits cannot be expressed as a simple enable (some bits are reassigned from the
# held value on every path) is imported with the held bits concretized to zero instead of failing.
source "$(dirname "$0")/common.sh"
cat > top.sv <<'RTL'
module top(input en, input [1:0] d, output logic [1:0] q);
  always_latch begin
    if (en) q = d;
    q[1] = q[1] & d[0];
  end
endmodule
RTL
"$SN" -M top -o top.sn top.sv > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read top.sn; @blast; @check"
expect_log 'SN design is consistent'
echo 'PASS: latch zero fill'
