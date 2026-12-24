#!/usr/bin/env bash
# Regression test: continuous assignments to the fields of an unpacked-array element of a packed
# struct, where one field depends on other fields of the same element (here "g" and "a" depend on
# "noop", which reads "rd" and "wr"), used to fail with "combinational structured-assignment cycle".
# The result is compared with a hand-written reference by combinational equivalence checking.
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
typedef struct packed { logic rd; logic wr; logic g; logic [3:0] a; } t_s;
module top (input logic [3:0] x, input logic r, input logic w, input logic g0, output logic [6:0] y);
  t_s p[2:2];
  logic noop;
  assign noop = g0 & ~p[2].rd & ~p[2].wr;
  assign p[2].rd = r;
  assign p[2].wr = w;
  assign p[2].g = noop ? g0 : r;
  assign p[2].a = noop ? x : ~x;
  assign y = p[2];
endmodule
SV

cat > ref.sv <<'SV'
module top (input logic [3:0] x, input logic r, input logic w, input logic g0, output logic [6:0] y);
  logic noop;
  assign noop = g0 & ~r & ~w;
  assign y = {r, w, noop ? g0 : r, noop ? x : ~x};
endmodule
SV

for v in dut ref; do
    "$SN" -c -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
done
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
