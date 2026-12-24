#!/usr/bin/env bash
# Regression test for @map_ff on a latch whose data cone contains one very
# wide operator. The latch data cofactoring pass used to rescan the operator's
# whole fanin list for every pending input, which is quadratic in the width.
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

W=${WIDTH:-40000}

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
  cell (DLAT) {
    area : 6;
    latch (IQ, IQN) {
      enable : "G";
      data_in : "D";
    }
    pin (G) { direction : input; capacitance : 1; }
    pin (D) { direction : input; capacitance : 1; }
    pin (Q) { direction : output; function : "IQ"; }
  }
}
LIB

{
    echo "module top (input logic en, input logic [$((W - 1)):0] d, output logic [$((W - 1)):0] q);"
    echo "  always_latch if (en) q = {"
    i=0
    while [ "$i" -lt "$W" ]; do
        if [ "$i" -eq $((W - 1)) ]; then echo "    d[$i] ^ d[$(((i + 1) % W))]"; else echo "    d[$i] ^ d[$((i + 1))],"; fi
        i=$((i + 1))
    done
    echo "  };"
    echo "endmodule"
} > top.sv

"$SN" -c -V -M top -o top.sn top.sv > sn.log 2>&1 || { cat sn.log; fail "sn failed"; }
printf '@read -M top top.sn\n@read_lib toy.lib\n@map_ff\n@write mapped.v\n' > top.abc
timeout 300 "$ABC" -f top.abc > abc.log 2>&1 || { tail -20 abc.log; fail "@map_ff failed or timed out"; }
[ "$(grep -c 'DLAT' mapped.v)" -eq "$W" ] || fail "expected $W latch cells"

echo "PASS"
