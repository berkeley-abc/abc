#!/usr/bin/env bash
# Regression test for unused assertion declarations in legacy mode (-c).
#
# A property whose default argument cannot be evaluated (here an unknown system function) is
# never instantiated by the design. Slang still checked the default argument and reported an
# error; legacy mode now skips that check for unused sequences and properties. Strict mode is
# unchanged.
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

cat > top.sv <<'EOT'
module top (input logic clk, input logic [3:0] a, output logic [3:0] y);
  property p_stable(sig, c = $no_such_default_clock);
    @(posedge clk) sig == sig;
  endproperty
  sequence s_same(sig, c = $no_such_default_clock);
    @(posedge clk) sig == sig;
  endsequence
  assign y = a;
endmodule
EOT

"$SN" -c -V -M top -o legacy.sn top.sv > legacy.log 2>&1 || { cat legacy.log; fail "-c rejected an unused property default"; }
if "$SN" -V -M top -o strict.sn top.sv > strict.log 2>&1; then
    fail "strict mode accepted an unevaluable default argument"
fi
grep -q 'unknown system name' strict.log || { cat strict.log; fail "strict mode reported a different error"; }

echo "PASS"
