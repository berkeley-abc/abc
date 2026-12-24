#!/usr/bin/env bash
# Regression test: an indexed part select that spans several elements of a packed array, written
# from a loop counter that is only known while the loop is unrolled, used to fail with
# "undeclared combinational procedural target". The result is compared with a hand-written
# reference by combinational equivalence checking.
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
module top #(parameter int W = 2) (input logic [7:0] src, output logic [7:0] dst);
  localparam int LAYERS [2] = '{1, 1};
  localparam bit [1:0] ACTIVE [2] = '{2'b11, 2'b11};
  logic [3:0][1:0] arr;
  logic [3:0][1:0] padded;
  int src_i, tgt_i;
  assign padded = src;
  assign dst = arr;
  always_comb begin
    src_i = -1;
    tgt_i = -1;
    for (int p = 0; p < 2; p++) begin
      for (int i = 0; i < LAYERS[p]; i++) begin
        src_i++;
        if (ACTIVE[p][i]) begin
          tgt_i++;
          arr[(1 - tgt_i) * W +: W] = padded[src_i * W +: W];
        end
      end
    end
  end
endmodule
SV

cat > ref.sv <<'SV'
module top (input logic [7:0] src, output logic [7:0] dst);
  assign dst = {src[3:0], src[7:4]};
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
