#!/usr/bin/env bash
# Regression test: a for-loop that starts at a non-zero constant and stops at a signal-dependent
# bound while indexing a fixed-size vector (a "mask the low bits" idiom) used to fail with
# "procedural for-loop condition has no supported bound". The loop is bounded by the vector width
# minus the start value. The result is compared with a hand-written reference by equivalence checking.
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
module top (input logic [2:0] n, input logic [11:0] a, output logic [11:0] y);
  int limit;
  always_comb begin
    y = '0;
    limit = 4 + n;
    for (int i = 4; i < limit; i++) y[i] = a[i];
  end
endmodule
SV

cat > ref.sv <<'SV'
module top (input logic [2:0] n, input logic [11:0] a, output logic [11:0] y);
  always_comb begin
    y = '0;
    for (int i = 4; i < 12; i++) if (i < 4 + int'(n)) y[i] = a[i];
  end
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
