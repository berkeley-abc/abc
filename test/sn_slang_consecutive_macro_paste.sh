#!/usr/bin/env bash
# Regression test: back-to-back macro paste operators (a``b````c) are treated as one paste.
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

cat > top.sv <<'EOT'
`define MK(a, b, c) wire [3:0] a``b````c;
module top (input logic [3:0] i, output logic [3:0] y);
  `MK(x, _, z)
  assign x_z = i;
  assign y = x_z;
endmodule
EOT

"$SN" -c -V -M top -o top.sn top.sv > top.log 2>&1 || { cat top.log; echo "FAIL: consecutive paste operators rejected" >&2; exit 1; }
echo "PASS"
