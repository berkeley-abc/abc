#!/usr/bin/env bash
# Several generate-loop always_ff blocks write disjoint byte lanes of the same dynamically addressed word.
# Each block owns only its lanes, so the array must be imported without "multiple drivers" errors.
# Run from the repository root; needs ABC_USE_SLANG=1 binaries.
set -eu
ABC=${ABC:-./abc}
case "$ABC" in /*) ;; *) ABC="$PWD/$ABC" ;; esac
SN=${SN:-$(dirname "$ABC")/sn}
[ -x "$SN" ] || { echo "SKIP: sn frontend is not built (use ABC_USE_SLANG=1)"; exit 0; }
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cd "$TMP"
cat > top.sv <<'EOF'
module top(input logic clk, input logic [1:0] a, input logic w, input logic [31:0] d, output logic [31:0] o [3:0]);
  logic [31:0] ram [3:0];
  for (genvar i = 0; i < 4; i++) begin : g
    always_ff @(posedge clk)
      if (w) ram[a][i*8 +: 8] <= d[i*8 +: 8];
  end
  assign o = ram;
endmodule
EOF
"$SN" -V -M top -o top.sn top.sv > sn.log 2>&1 || { cat sn.log; echo "FAIL: sn rejected the lane writers" >&2; exit 1; }
"$ABC" -c "@read -M top top.sn; @blast; @check" > abc.log 2>&1 || { cat abc.log; exit 1; }
grep -q 'SN design is consistent' abc.log || { cat abc.log; echo "FAIL: design is not consistent" >&2; exit 1; }
echo PASS
