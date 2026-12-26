#!/usr/bin/env bash
# Regression test for @map_cell on a module that instantiates a library cell mixing a
# flip-flop and a latch. Such a cell has no single-FF two-state model, so partition
# extraction must keep it as an opaque boundary instead of refusing the module.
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
  cell (BUF) {
    area : 1;
    pin (A) { direction : input; capacitance : 1; }
    pin (Z) { direction : output; function : "A"; }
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
  cell (MULTI) {
    area : 10;
    ff (IQ1, IQ1N) {
      clocked_on : "CK";
      next_state : "D";
    }
    latch (IQ2, IQ2N) {
      enable : "G";
      data_in : "IQ1";
    }
    pin (CK) { direction : input; clock : true; capacitance : 1; }
    pin (G)  { direction : input; capacitance : 1; }
    pin (D)  { direction : input; capacitance : 1; }
    pin (Q)  { direction : output; function : "(IQ1&IQ2)|(D&!IQ1)"; }
  }
}
EOF

cat > top.sv <<'EOF2'
module leaf (input logic clk, g, d, e, output logic q, z);
  MULTI u (.CK(clk), .G(g), .D(d), .Q(q));
  assign z = d ^ e;
endmodule
module top (input logic clk, g, d, e, output logic q, z);
  leaf l (.*);
endmodule
EOF2

"$SN" -c -V -M top -L toy.lib -o top.sn top.sv > sn.log 2>&1 || { cat sn.log; fail "sn failed"; }
printf '@read -M top top.sn\n@read_lib toy.lib\n@map_cell\n@ps\n' > t.abc
"$ABC" -f t.abc > t.log 2>&1 || { cat t.log; fail "@map_cell failed"; }
grep -q 'refused' t.log && { cat t.log; fail "@map_cell refused a module with a multi-state cell"; }

echo "PASS"
