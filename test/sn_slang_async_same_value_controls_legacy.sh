#!/usr/bin/env bash
# Regression test: a register with two asynchronous controls that both load the same constant
# ("if (!rst_a) q <= 0; else if (!rst_b) q <= 0;") is rejected by default and merged into one
# reset in legacy mode (-c) with a warning. The merged design is checked against a version
# with one combined asynchronous reset.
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
module top (input logic clk, input logic rst_a_n, input logic rst_b_n, input logic en, output logic q);
  always_ff @(posedge clk or negedge rst_a_n or negedge rst_b_n)
    if (!rst_a_n) q <= 1'b0;
    else if (!rst_b_n) q <= 1'b0;
    else if (en) q <= 1'b1;
endmodule
SV

cat > ref.sv <<'SV'
module top (input logic clk, input logic rst_a_n, input logic rst_b_n, input logic en, output logic q);
  wire rst_n = rst_a_n & rst_b_n;
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) q <= 1'b0;
    else if (en) q <= 1'b1;
endmodule
SV

if "$SN" -V -M top -o strict.sn dut.sv > strict.log 2>&1; then fail "strict mode accepted two async controls"; fi
"$SN" -c -M top -o dut.sn dut.sv > legacy.log 2>&1 || { cat legacy.log; fail "legacy mode failed"; }
grep -q "merging two asynchronous controls" legacy.log || { cat legacy.log; fail "missing merge warning"; }
"$SN" -V -M top -o ref.sn ref.sv > ref.log 2>&1 || { cat ref.log; fail "reference failed"; }
printf '%s\n' '@read -M top dut.sn' '@blast -f' '&w dut.aig' '@read -M top ref.sn' '@blast -f' '&w ref.aig' \
    '&r dut.aig' '&cec ref.aig' > cec.abc
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed"; }
grep -q "Networks are equivalent" cec.log || { cat cec.log; fail "merged reset differs"; }
echo "PASS"
