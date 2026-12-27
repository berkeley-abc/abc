#!/usr/bin/env bash
set -eu
ABC=${ABC:-./abc}
case "$ABC" in /*) ;; *) ABC="$PWD/$ABC" ;; esac
SN=${SN:-$(dirname "$ABC")/sn}
if [ ! -x "$SN" ]; then
    echo "SKIP: sn frontend is not built (use ABC_USE_SLANG=1)"
    exit 0
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"

cat > dut.sv <<'SV'
typedef struct { logic [3:0] data; logic hold; } entry_t;
module top(input logic [1:0] i, input logic x, h, input logic [3:0] d, output logic [4:0] y);
  entry_t e [2];
  always_comb begin
    e[0].data = d;
    e[0].data[i] = x;
  end
  always_comb e[0].hold = h;
  assign y = {e[0].data, e[0].hold};
endmodule
SV
cat > ref.sv <<'SV'
module top(input logic [1:0] i, input logic x, h, input logic [3:0] d, output logic [4:0] y);
  wire [3:0] mask = 4'b1 << i;
  assign y = {(d & ~mask) | ({4{x}} & mask), h};
endmodule
SV
for design in dut ref; do
    "$SN" -V -M top -o "$design.sn" "$design.sv"
    printf '@read -M top %s.sn\n@blast -f\n&w %s.aig\n' "$design" "$design" >> check.abc
done
printf '&r dut.aig\n&cec ref.aig\n' >> check.abc
"$ABC" -f check.abc > check.log 2>&1 || { cat check.log; exit 1; }
grep -q 'Networks are equivalent' check.log || { cat check.log; exit 1; }
echo PASS
