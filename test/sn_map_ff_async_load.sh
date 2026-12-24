#!/usr/bin/env bash
# Regression test for @map_ff -l on flops whose asynchronous reset loads a value that is not constant.
#
# Without -l such a flop is rejected. With -l it maps to a cell with both clear and preset, driven by
# reset & value and reset & !value, so the two controls are never active together.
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

cat > toy.lib <<'LIB'
library (toy) {
  delay_model : table_lookup;
  time_unit : "1ns";
  cell (INV) {
    area : 1;
    pin (A) { direction : input; capacitance : 1; }
    pin (Z) { direction : output; function : "!A"; }
  }
  cell (AND2) {
    area : 2;
    pin (A) { direction : input; capacitance : 1; }
    pin (B) { direction : input; capacitance : 1; }
    pin (Z) { direction : output; function : "A B"; }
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
LIB

cat > load.sv <<'SV'
module top (input logic clk, rst_n, input logic [1:0] v, d, output logic [1:0] q);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) q <= v;
    else q <= d;
endmodule
SV

"$SN" -c -V -M top -o load.sn load.sv > load.sn.log 2>&1 || { cat load.sn.log; fail "sn failed"; }

printf '@read -M top load.sn\n@read_lib toy.lib\n@map_ff\n' > plain.abc
if "$ABC" -f plain.abc > plain.log 2>&1 && ! grep -q 'Cannot map FF' plain.log; then
    cat plain.log; fail "an asynchronous load was mapped without -l"
fi
grep -q 'use -l' plain.log || { cat plain.log; fail "the rejection does not mention -l"; }

printf '@read -M top load.sn\n@read_lib toy.lib\n@map_ff -l\n@write mapped.v\n' > load.abc
"$ABC" -f load.abc > load.log 2>&1 || { cat load.log; fail "@map_ff -l failed"; }
[ "$(grep -c 'DFFRS' mapped.v)" -eq 2 ] || { cat mapped.v; fail "expected one DFFRS per bit"; }
grep -q 'asynchronous load\|clear/preset load' load.log || { cat load.log; fail "no warning about the load"; }

echo "PASS"
