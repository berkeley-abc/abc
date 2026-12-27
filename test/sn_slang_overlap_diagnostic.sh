#!/usr/bin/env bash
set -eu
SN=${SN:-$(dirname "${ABC:-./abc}")/sn}
if [ ! -x "$SN" ]; then
    echo "SKIP: sn frontend is not built (use ABC_USE_SLANG=1)"
    exit 0
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

cat > "$tmp/field.sv" <<'SV'
typedef struct { logic [3:0] data; logic hold; } entry_t;
module top(input logic clk, full, x, input entry_t d, output logic y);
  entry_t e [2];
  always @(posedge clk) if (full) e[0] <= d;
  always @(posedge clk) if (!full) e[0].hold <= x;
  assign y = e[0].hold;
endmodule
SV
cat > "$tmp/bit.sv" <<'SV'
module top(input logic clk, full, x, input logic [3:0] d, output logic [3:0] y);
  logic [1:0][1:0][3:0] e;
  always @(posedge clk) if (full) e[0][0] <= d;
  always @(posedge clk) if (!full) e[0][0][1] <= x;
  assign y = e[0][0];
endmodule
SV

check() {
    if "$SN" -a -c -x -V -M top -o "$tmp/out.sn" "$tmp/$1.sv" > "$tmp/log" 2>&1; then
        echo "FAIL: accepted overlapping drivers in $1" >&2
        exit 1
    fi
    grep -Fxq "sn-slang: whole and partial drivers overlap for '$2'" "$tmp/log" ||
        { cat "$tmp/log"; exit 1; }
}
check field 'e[0]'
check bit 'e[0][0]'
echo PASS
