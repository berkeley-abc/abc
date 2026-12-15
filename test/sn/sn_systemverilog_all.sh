#!/usr/bin/env bash
# "sn -V" parses *.v files as SystemVerilog; by default they are Verilog-2005.
source "$(dirname "$0")/common.sh"
cat > top.v <<'RTL'
module top(input clk, input [3:0] d, output logic [3:0] q);
  always_ff @(posedge clk) q <= d;
endmodule
RTL
if "$SN" -M top -o plain.sn top.v > plain.log 2>&1; then
    cat plain.log; echo "Verilog-2005 parsing unexpectedly accepted SystemVerilog" >&2; exit 1
fi
"$SN" -V -M top -o top.sn top.v > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read top.sn; @blast; @check"
expect_log 'SN design is consistent'
echo 'PASS: sn -V'
