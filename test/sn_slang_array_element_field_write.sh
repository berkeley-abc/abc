#!/usr/bin/env bash
# Regression test for partial drivers of an unpacked-array element in the sn-slang frontend.
# A continuous assignment drives one field of an element while an always_comb block writes another
# field of the same element with a dynamic bit index.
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

cat > elem_field_bit_write.sv <<'SV'
module elem_field_bit_write (input logic [3:0] a, input logic [1:0] m, input logic [3:0] b,
                             output logic [3:0] y, output logic [3:0] z);
  typedef struct packed { logic [3:0] h; logic [3:0] w; } t_out;
  t_out pipe [6:6];
  assign pipe[6].w = b;
  always_comb begin
    pipe[6].h = '0;
    pipe[6].h[m] = a[0];
  end
  assign y = pipe[6].h;
  assign z = pipe[6].w;
endmodule
SV

"$SN" -o elem_field_bit_write.sn elem_field_bit_write.sv > elem_field_bit_write.log 2>&1 ||
    { cat elem_field_bit_write.log >&2; fail "sn failed"; }
[ -s elem_field_bit_write.sn ] || fail "no output"
grep -q "sn-slang: .*failed" elem_field_bit_write.log && fail "frontend reported a failure"
echo "PASS"
