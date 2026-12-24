#!/usr/bin/env bash
# Regression test: an inout pin connected to a concatenation of parent inout ports used to fail with
# "inout pin ... requires a parent inout port or a constant, in-range selection of matching width".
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
module child (inout wire [1:0] pad, input wire [1:0] d, input wire en, output wire [1:0] q);
  assign pad = en ? d : 2'bz;
  assign q = pad;
endmodule
module top (inout wire a, inout wire b, input wire [1:0] d, input wire en, output wire [1:0] q);
  child u (.pad({b, a}), .d(d), .en(en), .q(q));
endmodule
SV

cat > ref.sv <<'SV'
module top (inout wire a, inout wire b, input wire [1:0] d, input wire en, output wire [1:0] q);
  assign a = en ? d[0] : 1'bz;
  assign b = en ? d[1] : 1'bz;
  assign q = {b, a};
endmodule
SV

for v in dut ref; do
    "$SN" -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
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
