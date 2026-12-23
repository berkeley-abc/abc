#!/usr/bin/env bash
# Regression test for a bare return statement in a void subroutine in the sn-slang frontend.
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

cat > bare_return.sv <<'SV'
module top (input logic [3:0] a, input logic en, output logic [3:0] y);
  task automatic upd(input logic [3:0] x, input logic e, output logic [3:0] r);
    r = 4'd0;
    if (!e) return;
    r = x + 4'd1;
  endtask
  always_comb upd(a, en, y);
endmodule
SV

cat > bare_return_ref.sv <<'SV'
module top (input logic [3:0] a, input logic en, output logic [3:0] y);
  always_comb y = en ? a + 4'd1 : 4'd0;
endmodule
SV

for v in bare_return bare_return_ref; do
    "$SN" -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
done
cat > cec.abc <<EOF
@read -M top bare_return.sn
@blast -f
&w bare_return.aig
@read -M top bare_return_ref.sn
@blast -f
&w bare_return_ref.aig
&r bare_return.aig
&cec bare_return_ref.aig
EOF
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed on the equivalence check"; }
grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "bare return differs from the reference"; }
echo "PASS"
