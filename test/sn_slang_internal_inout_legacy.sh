#!/usr/bin/env bash
# Regression test: an inout pin tied to an internal tri net (not a parent inout port) is rejected by
# default but approximated in legacy mode (-c) with warnings, so designs with pad-like glue can be
# imported. Two instance outputs on the same tri net are resolved to the first driver in legacy mode.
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
"$SN" -c -M top -o dut.sn dut.sv > legacy.log 2>&1 || { cat legacy.log; fail "legacy mode failed"; }
grep -q "approximating inout pin" legacy.log || { cat legacy.log; fail "missing inout approximation warning"; }
grep -q "approximating shared pad net" legacy.log || { cat legacy.log; fail "missing shared net warning"; }
printf '%s\n' '@read -M top dut.sn' '@check' > chk.abc
"$ABC" -f chk.abc > chk.log 2>&1 || { cat chk.log; fail "abc rejected the SN file"; }
echo "PASS"
