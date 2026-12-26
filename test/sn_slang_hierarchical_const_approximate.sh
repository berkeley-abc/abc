#!/usr/bin/env bash
# Regression test: a hierarchical name in a constant expression is an error in strict mode and
# with plain -c, and is accepted with -c -x. The result is compared with a reference that uses
# the constant's value directly.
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
module child #(parameter int W = 3) (input logic [W-1:0] a, output logic [W-1:0] y);
  assign y = ~a;
endmodule
module top (input logic [7:0] a, output logic [2:0] y, output logic [3:0] z);
  child #(.W(3)) u (.a(a[2:0]), .y(y));
  localparam int N = u.W;
  assign z = a[N+3:N];
endmodule
SV

cat > ref.sv <<'SV'
module top (input logic [7:0] a, output logic [2:0] y, output logic [3:0] z);
  assign y = ~a[2:0];
  assign z = a[6:3];
endmodule
SV

if "$SN" -V -M top -o s.sn dut.sv > s.log 2>&1; then fail "strict mode accepted the hierarchical constant"; fi
grep -q "hierarchical name" s.log || { cat s.log; fail "strict mode did not report the hierarchical name"; }
if "$SN" -c -V -M top -o p.sn dut.sv > p.log 2>&1; then fail "plain -c accepted the hierarchical constant"; fi

"$SN" -c -x -V -M top -o dut.sn dut.sv > dut.log 2>&1 || { cat dut.log; fail "-c -x rejected the hierarchical constant"; }
"$SN" -V -M top -o ref.sn ref.sv > ref.log 2>&1 || { cat ref.log; fail "sn failed on ref.sv"; }

cat > cec.abc <<'ABCSCRIPT'
@read -M top dut.sn
@blast -f
&w dut.aig
@read -M top ref.sn
@blast -f
&w ref.aig
&r dut.aig
&cec ref.aig
ABCSCRIPT
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed on the equivalence check"; }
grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "result differs from the reference"; }
echo "PASS"
