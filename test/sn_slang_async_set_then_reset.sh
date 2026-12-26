#!/usr/bin/env bash
# Regression test for asynchronous controls where the set is tested before the reset in the sn-slang
# frontend (approximate legacy mode, `-c -x`):
#
#   always_ff @(posedge clk or posedge set or posedge rst)
#     if (set) q <= '1; else if (rst) q <= '0; else q <= d;
#
# A register gives its reset priority over its set, so `-c -x` resets only while the reset event is
# active and the set event is not. This is an approximation: when the set releases while the reset stays
# asserted, the source holds its value but the register resets. It therefore warns, and strict mode and
# plain `-c` still reject the block. The mapped register is compared with the same register written with an explicit
# reset condition by combinational equivalence checking.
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

cat > set_first.sv <<'SV'
module top (input logic clk, input logic set_n, input logic rst, input logic [1:0] d, output logic [1:0] q);
  always_ff @(posedge clk or negedge set_n or posedge rst)
    if (!set_n) q <= '1;
    else if (rst) q <= '0;
    else q <= d;
endmodule
SV
cat > set_first_ref.sv <<'SV'
module top (input logic clk, input logic set_n, input logic rst, input logic [1:0] d, output logic [1:0] q);
  wire rst_only = rst & set_n;
  always_ff @(posedge clk or posedge rst_only or negedge set_n)
    if (rst_only) q <= '0;
    else if (!set_n) q <= '1;
    else q <= d;
endmodule
SV

if "$SN" -V -M top -o strict.sn set_first.sv > strict.log 2>&1; then
    fail "strict mode accepted a set tested before the reset"
fi
grep -q 'unsupported asynchronous controls' strict.log || fail "strict mode did not report the control order"

if "$SN" -c -V -M top -o plain.sn set_first.sv > plain.log 2>&1; then
    fail "-c without -x accepted a set tested before the reset"
fi
if "$SN" -x -V -M top -o x.sn set_first.sv > x.log 2>&1; then fail "-x without -c was accepted"; fi
if "$SN" -c -W -V -M top -o dw.sn set_first.sv > dw.log 2>&1; then fail "-W enabled approximation"; fi
# Conversely, -x must not enable the missing DesignWare models supplied by -W.
cat > add.sv <<'SV'
module top(input wire [1:0] a, b, output wire [2:0] y);
  DW01_add #(2) u(a, b, 1'b0, y[1:0], y[2]);
endmodule
SV
if "$SN" -s -c -x -M top -o add.sn add.sv > add.log 2>&1; then fail "-x supplied DW01_add"; fi
"$SN" -s -W -M top -o add.sn add.sv > add.log 2>&1 || { cat add.log; fail "-W did not supply DW01_add"; }
grep -q 'two-state arithmetic model for DW01_add' add.log || { cat add.log; fail "missing model diagnostic"; }
for mask in x0 z0; do
    sed "s/q <= '0/q <= 2'b$mask/" set_first.sv > masked.sv
    if "$SN" -c -x -V -M top -o masked.sn masked.sv > masked.log 2>&1; then fail "treated $mask as reset"; fi
    grep -q 'asynchronous controls require' masked.log || { cat masked.log; fail "wrong $mask diagnostic"; }
done
for v in set_first set_first_ref; do
    "$SN" -c -x -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
done
grep -q 'approximating an asynchronous set' set_first.sn.log || fail "legacy mode did not warn"
cat > cec.abc <<EOF
@read -M top set_first.sn
@blast -f
&w set_first.aig
@read -M top set_first_ref.sn
@blast -f
&w set_first_ref.aig
&r set_first.aig
&cec set_first_ref.aig
EOF
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed on the equivalence check"; }
grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "set-first register differs from the reference"; }

# Combinational CEC alone does not check the asynchronous control pins.
if command -v iverilog >/dev/null && command -v vvp >/dev/null; then
    printf '@read -M top set_first.sn\n@write mapped.v\n' > export.abc
    "$ABC" -f export.abc > export.log 2>&1 || { cat export.log; fail "export failed"; }
    cat > tb.sv <<'SV'
module tb;
  reg clk = 0, set_n = 1, rst = 0;
  wire [1:0] q;
  top dut(.clk(clk), .set_n(set_n), .rst(rst), .d(2'b01), .q(q));
  initial begin
    #1 clk = 1; #1 clk = 0;
    if (q !== 2'b01) $fatal(1, "data");
    rst = 1; #1;
    if (q !== 2'b00) $fatal(1, "reset alone");
    // Assert set first for overlap. Asserting it during reset races the
    // gated reset in exported Verilog and is simulator-dependent.
    rst = 0; #1 set_n = 0; #1;
    if (q !== 2'b11) $fatal(1, "set alone");
    rst = 1; #1;
    if (q !== 2'b11) $fatal(1, "set priority");
    // This release behavior is the documented approximation.
    set_n = 1; #1;
    if (q !== 2'b00) $fatal(1, "gated reset");
  end
endmodule
SV
    iverilog -g2012 -s tb -o sim mapped.v tb.sv
    vvp sim
else
    echo "SKIP: asynchronous pin simulation requires iverilog and vvp"
fi
echo "PASS"
