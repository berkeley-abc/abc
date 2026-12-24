#!/usr/bin/env bash
# Regression test: "for (int v = int'(s.f); v <= int'(s.f); v++)", a scoped-variable idiom whose
# bound is a field of a named structure under a widening cast, used to fail with
# "procedural for-loop variable requires a constant initializer". The result is compared with a
# hand-written reference by combinational equivalence checking.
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
typedef struct packed { logic [1:0] dimm; logic [1:0] rank; } t_crnk;
module top (input logic [3:0] c, input logic [3:0] d, output logic [3:0] y);
  always_comb begin
    t_crnk crnk_;
    y = '0;
    crnk_ = c;
    for (int dimm = int'(crnk_.dimm); dimm <= int'(crnk_.dimm); dimm++) begin
      y[1:0] = d[1:0] ^ 2'(dimm);
    end
    y[3:2] = d[3:2];
  end
endmodule
SV

cat > ref.sv <<'SV'
module top (input logic [3:0] c, input logic [3:0] d, output logic [3:0] y);
  assign y = {d[3:2], d[1:0] ^ c[3:2]};
endmodule
SV

for v in dut ref; do
    "$SN" -c -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
done
cat > cec.abc <<'ABCSCRIPT'
@read -M top dut.sn
@blast -f
&w dut.aig
@read -M top ref.sn
@blast -f
&w ref.aig
&r dut.aig
&cec ref.aig
ABCSCRIPT
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed on the equivalence check"; }
grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "result differs from the reference"; }
echo "PASS"
