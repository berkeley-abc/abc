#!/usr/bin/env bash
# Memories with several write ports and non-constant addresses are lowered with priority (the highest-numbered
# port wins) when all ports share one clock, so bulk lowering (@lower_mem -a -c) no longer reports a failure.
source "$(dirname "$0")/common.sh"
cat > mem2.sv <<'RTL'
module mem2(input clk, input we0, input we1, input [2:0] a0, input [2:0] a1,
            input [7:0] d0, input [7:0] d1, input [2:0] ra, output logic [7:0] q);
  logic [7:0] m [0:7];
  always_ff @(posedge clk) if (we0) m[a0] <= d0;
  always_ff @(posedge clk) if (we1) m[a1] <= d1;
  assign q = m[ra];
endmodule
RTL
"$SN" -M mem2 -o mem2.sn mem2.sv > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read mem2.sn; @lower_mem -a -c; @blast; @ps"
reject_log 'Cannot lower'
expect_log 'reg = +8/64'
echo 'PASS: multi-writer memory lowered with priority'
