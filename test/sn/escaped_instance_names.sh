#!/usr/bin/env bash
# Escaped instance names inside generate scopes are imported without the escape characters.
source "$(dirname "$0")/common.sh"
cat > top.sv <<'RTL'
module sub(input a, output y); assign y = ~a; endmodule
module top(input [1:0] a, output [1:0] y);
  for (genvar i = 0; i < 2; i++) begin : \g$x
    sub \u.1 (.a(a[i]), .y(y[i]));
  end
endmodule
RTL
"$SN" -g -M top -o top.sn top.sv > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read top.sn; @check"
expect_log 'SN design is consistent'
echo 'PASS: escaped instance names'
