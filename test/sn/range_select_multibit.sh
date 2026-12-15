#!/usr/bin/env bash
# A range select of whole elements of an unpacked array of multi-bit elements, used as an assignment target.
source "$(dirname "$0")/common.sh"
cat > top.sv <<'RTL'
module top(input clk, input [3:0] x, input [3:0] z, output [15:0] y);
  logic [3:0] m [3:0];
  always_ff @(posedge clk) begin
    m[1:0] <= '{x, z};
    m[3:2] <= '{z, x};
  end
  assign y = {m[3], m[2], m[1], m[0]};
endmodule
RTL
"$SN" -M top -o top.sn top.sv > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read top.sn; @blast; @ps; @check"
expect_log 'SN design is consistent'
echo 'PASS: range select on multi-bit elements'
