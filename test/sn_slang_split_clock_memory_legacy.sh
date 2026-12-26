#!/usr/bin/env bash
# Regression test: an array written by always_ff blocks on different clocks and read at constant
# indices (including a word nobody writes) stays a memory by default. Legacy mode (-c) imports it
# as one register per written word and warns that unwritten words are approximated.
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

cat > dut.sv <<'EOT'
module top (input logic clka, clkb, input logic [1:0] d, output logic [1:0] q);
  logic [1:0] mem [0:3];
  always_ff @(posedge clka) mem[0] <= d;
  always_ff @(posedge clkb) mem[1] <= ~d;
  assign q = mem[0] ^ mem[1] ^ mem[2];
endmodule
EOT

"$SN" -V -M top -o strict.sn dut.sv > strict.log 2>&1 || { cat strict.log; fail "default import failed"; }
"$SN" -c -V -M top -o legacy.sn dut.sv > legacy.log 2>&1 || { cat legacy.log; fail "legacy import failed"; }
grep -q "split-clock memory 'mem'" legacy.log || { cat legacy.log; fail "missing legacy warning"; }
if grep -q "split-clock memory" strict.log; then fail "default import warned"; fi

printf '@read -M top strict.sn\n@ps\n' > s.abc
printf '@read -M top legacy.sn\n@ps\n' > l.abc
"$ABC" -f s.abc > s.log 2>&1 || { cat s.log; fail "default design did not read"; }
"$ABC" -f l.abc > l.log 2>&1 || { cat l.log; fail "legacy design did not read"; }
grep -Eq 'mem = +1/' s.log || { cat s.log; fail "default design lost its memory"; }
grep -Eq 'reg = +2/' l.log || { cat l.log; fail "legacy design has no per-word registers"; }

echo "PASS"
