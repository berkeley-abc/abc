#!/usr/bin/env bash
# Regression test: downward hierarchical reads that cross several retained module levels
# (top.u.v.r) are exported as hidden outputs of each module on the path, so the design stays
# equivalent to a version that routes the value through ports. A write through a hierarchical
# name is not supported and is not tested.
#
# Run from the repository root; needs ABC_USE_SLANG=1 binaries (abc and sn).

set -eu

ABC=${ABC:-./abc}
case "$ABC" in /*) ;; *) ABC="$PWD/$ABC" ;; esac
SN=${SN:-$(dirname "$ABC")/sn}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cd "$TMP"

fail() { echo "FAIL: $1" >&2; exit 1; }

if [ ! -x "$SN" ]; then
    echo "SKIP: sn frontend is not built (use ABC_USE_SLANG=1)"
    exit 0
fi

cat > dut.sv <<'SV'
module leaf (input logic clk, input logic [3:0] d, output logic [3:0] q);
  logic [3:0] r;
  always_ff @(posedge clk) r <= d;
  assign q = r;
endmodule
module mid (input logic clk, input logic [3:0] d, output logic [3:0] q);
  leaf v (.clk(clk), .d(d), .q(q));
endmodule
module top (input logic clk, input logic [3:0] d, output logic [3:0] q, output logic [3:0] deep);
  mid u (.clk(clk), .d(d), .q(q));
  assign deep = u.v.r ^ 4'h5;
endmodule
SV

cat > ref.sv <<'SV'
module leaf (input logic clk, input logic [3:0] d, output logic [3:0] q, output logic [3:0] r_o);
  logic [3:0] r;
  always_ff @(posedge clk) r <= d;
  assign q = r;
  assign r_o = r;
endmodule
module mid (input logic clk, input logic [3:0] d, output logic [3:0] q, output logic [3:0] r_o);
  leaf v (.clk(clk), .d(d), .q(q), .r_o(r_o));
endmodule
module top (input logic clk, input logic [3:0] d, output logic [3:0] q, output logic [3:0] deep);
  logic [3:0] r_o;
  mid u (.clk(clk), .d(d), .q(q), .r_o(r_o));
  assign deep = r_o ^ 4'h5;
endmodule
SV

"$SN" -V -M top -o dut.sn dut.sv > dut.log 2>&1 || { cat dut.log; fail "sn rejected the hierarchical reads"; }
"$SN" -V -M top -o ref.sn ref.sv > ref.log 2>&1 || { cat ref.log; fail "sn rejected the reference"; }
printf '%s\n' '@read -M top dut.sn' '@blast -f' '&w dut.aig' '@read -M top ref.sn' '@blast -f' '&w ref.aig' \
    '&r dut.aig' '&cec ref.aig' > cec.abc
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed"; }
grep -q "Networks are equivalent" cec.log || { cat cec.log; fail "hierarchical read value differs"; }
echo "PASS"
