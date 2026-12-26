#!/usr/bin/env bash
# Regression test: an inout pin tied to an internal tri net (not a parent inout port) is rejected by
# default and by plain -c, and approximated with -c -x (with warnings), so designs with pad-like glue can
# be imported. The child reads the pin as zero and two instance outputs on the same tri net resolve to the
# first driver, so the result can differ from the RTL when a driver releases the net.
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
module tie (inout wire t);
  assign t = 1'b1;
endmodule
module child (inout wire pad, input wire d, input wire en, output wire q);
  assign pad = en ? d : 1'bz;
  assign q = pad;
endmodule
module top (input wire d, input wire en, output wire q);
  tri n;
  tie ut (.t(n));
  child u (.pad(n), .d(d), .en(en), .q(q));
endmodule
SV

if "$SN" -V -M top -o strict.sn dut.sv > strict.log 2>&1; then fail "strict mode accepted an internal inout net"; fi
if "$SN" -c -V -M top -o plain.sn dut.sv > plain.log 2>&1; then fail "plain -c accepted an internal inout net"; fi
"$SN" -c -x -M top -o dut.sn dut.sv > legacy.log 2>&1 || { cat legacy.log; fail "legacy mode failed"; }
grep -q "approximating inout pin" legacy.log || { cat legacy.log; fail "missing inout approximation warning"; }
grep -q "approximating shared pad net" legacy.log || { cat legacy.log; fail "missing shared net warning"; }
printf '%s\n' '@read -M top dut.sn' '@check' > chk.abc
"$ABC" -f chk.abc > chk.log 2>&1 || { cat chk.log; fail "abc rejected the SN file"; }
echo "PASS"
