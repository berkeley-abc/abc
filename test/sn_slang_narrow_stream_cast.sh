#!/usr/bin/env bash
# Regression test: in legacy mode (-c) a bit-stream cast may widen a narrower stream to an
# integral type (zero-extended); strict mode keeps the exact-width rule.
#
# Run from the repository root; needs ABC_USE_SLANG=1 binaries (abc and sn).

set -eu

ABC=${ABC:-./abc}
case "$ABC" in /*) ;; *) ABC="$PWD/$ABC" ;; esac
SN=${SN:-$(dirname "$ABC")/sn}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cd "$TMP"

if [ ! -x "$SN" ]; then
    echo "SKIP: sn frontend is not built (use ABC_USE_SLANG=1)"
    exit 0
fi

cat > top2.sv <<'EOT'
module top (input logic [3:0] a, input logic [3:0] b, output logic [15:0] y);
  typedef logic [15:0] word_t;
  assign y = word_t'({<<{a, b}});
endmodule
EOT

"$SN" -c -V -M top -o legacy.sn top2.sv > legacy.log 2>&1 || { cat legacy.log; echo "FAIL: -c rejected a narrow stream cast" >&2; exit 1; }
if "$SN" -V -M top -o strict.sn top2.sv > strict.log 2>&1; then
    echo "FAIL: strict mode accepted a narrow stream cast" >&2; exit 1
fi
echo "PASS"
