#!/usr/bin/env bash
# Regression test: unsupported procedural for-loop diagnostics name the source file and line.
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
module top (input logic [7:0] n, input logic [7:0] a, output logic [7:0] y);
  always_comb begin
    y = '0;
    for (int i = 0; i < n * n + a; i = i + 3) y = y ^ a;
  end
endmodule
EOT

if "$SN" -V -M top -o top.sn top.sv > top.log 2>&1; then
    echo "FAIL: expected the unbounded loop to be rejected" >&2; exit 1
fi
grep -q 'top.sv:4: procedural for-loop condition has no supported bound' top.log || { cat top.log; echo "FAIL: diagnostic lacks the source location" >&2; exit 1; }
echo "PASS"
