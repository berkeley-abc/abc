#!/usr/bin/env bash
# Regression test for $countones, $onehot and $onehot0 in the sn-slang frontend.
# The result is compared with an explicit bit-sum reference by combinational equivalence checking.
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

cat > popcount.sv <<'SV'
module top (input logic [6:0] a, output logic [3:0] n, output logic one, output logic le1);
  assign n = $countones(a);
  assign one = $onehot(a);
  assign le1 = $onehot0(a);
endmodule
SV

cat > popcount_ref.sv <<'SV'
module top (input logic [6:0] a, output logic [3:0] n, output logic one, output logic le1);
  always_comb begin
    n = '0;
    for (int i = 0; i < 7; i++) n = n + 4'(a[i]);
  end
  assign one = (n == 4'd1);
  assign le1 = (n <= 4'd1);
endmodule
SV

for v in popcount popcount_ref; do
    "$SN" -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
done
cat > cec.abc <<EOF
@read -M top popcount.sn
@blast -f
&w popcount.aig
@read -M top popcount_ref.sn
@blast -f
&w popcount_ref.aig
&r popcount.aig
&cec popcount_ref.aig
EOF
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed on the equivalence check"; }
grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "popcount differs from the reference"; }
echo "PASS"
