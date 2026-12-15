#!/usr/bin/env bash
# An array of Liberty cell instances (INV u[3:0]) is accepted and expands to one gate per element.
source "$(dirname "$0")/common.sh"
cat > top.v <<'RTL'
module top(input [3:0] a, output [3:0] y);
  INV u [3:0] (.A(a), .Y(y));
endmodule
RTL
"$SN" -M top -L "$repo/demo.lib" -o top.sn top.v > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read top.sn; @read_lib $repo/demo.lib; @ps; @check"
expect_log 'gate =      4'
expect_log 'SN design is consistent'
echo 'PASS: cell instance array'
