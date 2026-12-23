#!/usr/bin/env bash
# Regression test for the legacy (-c) front-end relaxations: an ANSI port redeclared as a body
# variable and a package defined by several files. Both stay errors without -c.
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

cat > a.sv <<'EOT'
package p; localparam int W = 4; endpackage
module top (input logic [3:0] a, output [3:0] y);
  logic [3:0] y;
  import p::*;
  assign y = a;
endmodule
EOT
cat > b.sv <<'EOT'
package p; localparam int W = 4; endpackage
EOT

"$SN" -c -V -M top -o legacy.sn a.sv b.sv > legacy.log 2>&1 || { cat legacy.log; fail "-c rejected legacy RTL"; }
if "$SN" -V -M top -o strict.sn a.sv b.sv > strict.log 2>&1; then
    fail "strict mode accepted a redefined port and a duplicate package"
fi
grep -q 'redefinition of' strict.log || fail "strict mode did not report the redefinition"

printf '@read -M top legacy.sn\n@check\n' > t.abc
"$ABC" -f t.abc > t.log 2>&1 || { cat t.log; fail "legacy design did not read"; }

echo "PASS"
