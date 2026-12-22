#!/usr/bin/env bash
# Regression test for output arguments whose actual differs in width or signedness from the formal
# in the sn-slang frontend. The result is compared with a hand-written reference by combinational
# equivalence checking.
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

cat > outarg.sv <<'SV'
module top (input logic [7:0] a, output logic [2:0] p, output logic [5:0] q, output logic signed [4:0] r,
            output logic [2:0] s);
  function automatic void split(input logic [7:0] x, output logic [3:0] lo, output logic [3:0] hi);
    lo = x[3:0];
    hi = x[7:4];
  endfunction
  task automatic neg(input logic [3:0] x, output logic [3:0] y);
    y = -x;
  endtask
  logic signed [3:0] sy;
  always_comb begin
    split(a, p, q);
    neg(a[3:0], sy);
    r = sy;
    neg(a[7:4], s);
  end
endmodule
SV

cat > outarg_ref.sv <<'SV'
module top (input logic [7:0] a, output logic [2:0] p, output logic [5:0] q, output logic signed [4:0] r,
            output logic [2:0] s);
  logic [3:0] lo, hi, y, z;
  logic signed [3:0] sy;
  always_comb begin
    lo = a[3:0];
    hi = a[7:4];
    p = lo[2:0];
    q = {2'b00, hi};
    y = -a[3:0];
    sy = y;
    r = sy;
    z = -a[7:4];
    s = z[2:0];
  end
endmodule
SV

for v in outarg outarg_ref; do
    "$SN" -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
done
cat > cec.abc <<EOF
@read -M top outarg.sn
@blast -f
&w outarg.aig
@read -M top outarg_ref.sn
@blast -f
&w outarg_ref.aig
&r outarg.aig
&cec outarg_ref.aig
EOF
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed on the equivalence check"; }
grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "output arguments differ from the reference"; }
echo "PASS"
