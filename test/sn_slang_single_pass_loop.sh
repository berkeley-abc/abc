#!/usr/bin/env bash
# Regression test for the one-iteration loop idiom `for (int v = expr; v <= expr; v++)` in the sn-slang
# frontend. Such a loop declares a variable from a non-constant expression and runs its body exactly once.
# The result is compared with a hand-written reference by combinational equivalence checking.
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

cat > single_pass.sv <<'SV'
module top (input logic [3:0] a, output logic [3:0] y, output logic [3:0] z);
  always_comb begin
    y = '0;
    for (int unsigned i = a[1:0]; i <= a[1:0]; i++)
      y[i] = 1'b1;
  end
  always_comb begin
    z = '0;
    for (int unsigned j = a[3:2]; j <= a[3:2]; j++)
      z[j] = 1'b1;
  end
endmodule
SV
cat > single_pass_ref.sv <<'SV'
module top (input logic [3:0] a, output logic [3:0] y, output logic [3:0] z);
  always_comb begin
    y = 4'd1 << a[1:0];
    z = 4'd1 << a[3:2];
  end
endmodule
SV

for v in single_pass single_pass_ref; do
    "$SN" -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
done
cat > cec.abc <<EOF
@read -M top single_pass.sn
@blast -f
&w single_pass.aig
@read -M top single_pass_ref.sn
@blast -f
&w single_pass_ref.aig
&r single_pass.aig
&cec single_pass_ref.aig
EOF
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed on the equivalence check"; }
grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "single-pass loop differs from the reference"; }
echo "PASS"
