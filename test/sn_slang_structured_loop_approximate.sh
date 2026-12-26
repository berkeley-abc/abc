#!/usr/bin/env bash
# Regression test: a range assignment whose value reads other bits of the same vector
# ("assign v[7:1] = x[0] ? v[6:0] : x;") has no bit-level cycle but is a word-level cycle
# for the structured-assignment lowering. It is rejected by default and by plain -c, and
# imported with -c -x through a combinational loop with a warning.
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
module top (input logic a, input logic [6:0] x, output logic [7:0] v);
  assign v[0] = a;
  assign v[7:1] = x[0] ? v[6:0] : x;
endmodule
EOT

if "$SN" -V -M top -o strict.sn dut.sv > strict.log 2>&1; then fail "strict mode accepted the structured cycle"; fi
grep -q 'structured-assignment cycle' strict.log || { cat strict.log; fail "strict mode did not report the cycle"; }
if "$SN" -c -V -M top -o plain.sn dut.sv > plain.log 2>&1; then fail "plain -c accepted the structured cycle"; fi
"$SN" -c -x -V -M top -o dut.sn dut.sv > x.log 2>&1 || { cat x.log; fail "-c -x failed"; }
grep -q 'combinational loop' x.log || { cat x.log; fail "missing loop warning"; }
printf '@read -M top dut.sn\n@check\n' > t.abc
"$ABC" -f t.abc > t.log 2>&1 || { cat t.log; fail "abc rejected the SN file"; }
grep -q 'consistent' t.log || { cat t.log; fail "design is not consistent"; }

echo "PASS"
