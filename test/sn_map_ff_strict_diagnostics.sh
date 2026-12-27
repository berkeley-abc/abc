#!/usr/bin/env bash
# Regression test for the strict-mode diagnostics of @map_ff.
#
# By default @map_ff rejects two kinds of asynchronous flops:
#   - an async set with a higher-priority async reset (needs -m), and
#   - an async reset whose value is not a constant (needs -l).
# The test checks that each is rejected with the documented reason, that the
# named option lets it map, and that the other option does not.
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
  cell (NAND2) {
    area : 2;
    pin (A) { direction : input; capacitance : 1; }
    pin (B) { direction : input; capacitance : 1; }
    pin (Z) { direction : output; function : "!(A B)"; }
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
  cell (DFFR) {
    area : 6;
    ff (IQ, IQN) {
      clocked_on : "CK";
      next_state : "D";
      clear : "!RN";
    }
    pin (CK) { direction : input; clock : true; capacitance : 1; }
    pin (D)  { direction : input; capacitance : 1; }
    pin (RN) { direction : input; capacitance : 1; }
    pin (Q)  { direction : output; function : "IQ"; }
  }
  cell (DFFS) {
    area : 6;
    ff (IQ, IQN) {
      clocked_on : "CK";
      next_state : "D";
      preset : "!SN";
    }
    pin (CK) { direction : input; clock : true; capacitance : 1; }
    pin (D)  { direction : input; capacitance : 1; }
    pin (SN) { direction : input; capacitance : 1; }
    pin (Q)  { direction : output; function : "IQ"; }
  }
}
LIB

cat > setreset.sv <<'SV'
module top (input logic clk, rst_n, set_n, d, output logic q);
  always_ff @(posedge clk or negedge rst_n or negedge set_n)
    if (!rst_n) q <= 1'b0;
    else if (!set_n) q <= 1'b1;
    else q <= d;
endmodule
SV
cat > varreset.sv <<'SV'
module top (input logic clk, rst_n, v, d, output logic q);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) q <= v;
    else q <= d;
endmodule
SV

# run <design> <options> : maps with the given @map_ff options
run() {
    "$SN" -c -V -M top -o "$1.sn" "$1.sv" > "$1.sn.log" 2>&1 || { cat "$1.sn.log"; fail "sn failed on $1.sv"; }
    rm -f "$1_mapped.v"
    printf '@read -M top %s.sn\n@read_lib toy.lib\n@map_ff %s\n@check\n@write %s_mapped.v\n' "$1" "$2" "$1" > "$1.abc"
    "$ABC" -f "$1.abc" > "$1.log" 2>&1
}

# expect_reject <design> <options> <reason>
expect_reject() {
    run "$1" "$2" || { test "$?" -lt 128 || fail "abc crashed on $1"; }
    grep -q "Cannot map FF.*$3" "$1.log" || { cat "$1.log"; fail "$1 with '$2' was not rejected with '$3'"; }
    test ! -e "$1_mapped.v" || fail "wrote a netlist after refusing $1"
}

# Both opt-in mappings use the dual-control cell and must disclose their assumption.
expect_map() {
    run "$1" "$2" || { cat "$1.log"; fail "$1 with '$2' failed"; }
    grep -q "WARNING:.*$3" "$1.log" || { cat "$1.log"; fail "missing assumption warning"; }
    grep -q 'design is consistent' "$1.log" || { cat "$1.log"; fail "invalid mapped design"; }
    grep -Eq '^[[:space:]]*DFFRS[[:space:]]' "$1_mapped.v" || fail "$1 with '$2': no DFFRS instance"
}

expect_reject setreset ""   "mutually exclusive controls"
expect_reject setreset "-l" "mutually exclusive controls"
expect_map    setreset "-m" "mutually exclusive"

expect_reject varreset ""   "reset value is not constant"
expect_reject varreset "-m" "reset value is not constant"
expect_map    varreset "-l" "stable data"

echo "PASS"
