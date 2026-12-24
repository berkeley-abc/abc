#!/usr/bin/env bash
# Regression test: a continuous slice assignment that reads other bits of the vector it drives
# (o[11:0] = o[15:4] ^ x; bit i depends on bit i+4, so there is no bit-level cycle) used to fail with
# "combinational structured-assignment cycle is unsupported". The SN design is now imported with a
# LOOP pair for the self-read and must pass @check.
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

cat > dut.sv <<'SV'
module top (input logic [3:0] s, input logic [31:0] k, output logic [31:0] o);
  assign o[31:16] = k[15:0];
  assign o[15]    = s[3] ^ k[31];
  assign o[14]    = s[2] ^ k[30];
  assign o[13]    = s[1] ^ k[29];
  assign o[12]    = s[0] ^ k[28];
  assign o[11:0]  = o[15:4] ^ k[27:16];
endmodule
SV

"$SN" -c -V -M top -o dut.sn dut.sv > dut.sn.log 2>&1 || { cat dut.sn.log; fail "sn failed on dut.sv"; }
cat > chk.abc <<'ABCSCRIPT'
@read -M top dut.sn
@check
@ps -d
ABCSCRIPT
"$ABC" -f chk.abc > chk.log 2>&1 || { cat chk.log; fail "abc failed to read or check the SN design"; }
grep -q 'loop_in' chk.log || { cat chk.log; fail "the self-read was not imported through a LOOP pair"; }
if grep -qi 'error' chk.log; then cat chk.log; fail "@check reported an error"; fi
echo "PASS"
