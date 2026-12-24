#!/usr/bin/env bash
# Regression test for @map_ff on flops with both an asynchronous set and an
# asynchronous reset where the reset has priority.
#
# Such a flop used to be rejected ("async set with higher-priority reset
# requires joint control semantics"). It now maps to a cell with both clear
# and preset, driving preset with set & !reset so the two controls are never
# active together, whatever the cell does on a collision.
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

cat > toy.lib <<'EOF'
library (toy) {
  delay_model : table_lookup;
  time_unit : "1ns";
  cell (INV) {
    area : 1;
    pin (A) { direction : input; capacitance : 1; }
    pin (Z) { direction : output; function : "!A"; }
  }
  cell (NAND2) {
    area : 2;
    pin (A) { direction : input; capacitance : 1; }
    pin (B) { direction : input; capacitance : 1; }
    pin (Z) { direction : output; function : "!(A B)"; }
  }
  cell (NOR2) {
    area : 2;
    pin (A) { direction : input; capacitance : 1; }
    pin (B) { direction : input; capacitance : 1; }
    pin (Z) { direction : output; function : "!(A+B)"; }
  }
  cell (TIEL) {
    area : 1;
    pin (Z) { direction : output; function : "0"; }
  }
  cell (TIEH) {
    area : 1;
    pin (Z) { direction : output; function : "1"; }
  }
  cell (DFFRS) {
    area : 8;
    ff (IQ, IQN) {
      clocked_on : "CK";
      next_state : "D";
      clear : "!RN";
      preset : "!SN";
      clear_preset_var1 : L;
      clear_preset_var2 : L;
    }
    pin (CK) { direction : input; clock : true; capacitance : 1; }
    pin (D)  { direction : input; capacitance : 1; }
    pin (RN) { direction : input; capacitance : 1; }
    pin (SN) { direction : input; capacitance : 1; }
    pin (Q)  { direction : output; function : "IQ"; }
  }
}
EOF

cat > low.sv <<'EOF'
module top (input logic clk, rst_n, set_n, d, output logic q);
  always_ff @(posedge clk or negedge rst_n or negedge set_n)
    if (!rst_n) q <= 1'b0;
    else if (!set_n) q <= 1'b1;
    else q <= d;
endmodule
EOF
cat > high.sv <<'EOF'
module top (input logic clk, rst, set, input logic [1:0] d, output logic [1:0] q);
  always_ff @(posedge clk or posedge rst or posedge set)
    if (rst) q <= 2'b00;
    else if (set) q <= 2'b11;
    else q <= d;
endmodule
EOF

for t in low high; do
    "$SN" -c -V -M top -o "$t.sn" "$t.sv" > "$t.sn.log" 2>&1 || { cat "$t.sn.log"; fail "sn failed on $t.sv"; }
    printf '@read -M top %s.sn\n@read_lib toy.lib\n@map_ff -m\n@write %s_mapped.v\n' "$t" "$t" > "$t.abc"
    "$ABC" -f "$t.abc" > "$t.log" 2>&1 || { cat "$t.log"; fail "$t: @map_ff failed"; }
    grep -q 'DFFRS' "${t}_mapped.v" || fail "$t: no DFFRS instance in the mapped netlist"
    grep -q 'higher-priority' "$t.log" && fail "$t: set/reset combination was rejected"
done
[ "$(grep -c 'DFFRS' high_mapped.v)" -eq 2 ] || fail "high: expected one cell per bit"

echo "PASS"
