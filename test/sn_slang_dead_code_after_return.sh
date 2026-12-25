#!/usr/bin/env bash
# Regression test: statements after a constant-taken "return" in a function were still lowered from the
# stale environment. A for-loop bound computed from a local that the skipped code would have set
# (ml / dle, with dle assigned after the early return) then had no supported bound. The result is
# compared with a hand-written reference by combinational equivalence checking.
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
module top (input logic [31:0] d, input logic [1:0] mode, output logic [31:0] y);
  localparam int N = 8;
  function automatic logic [N-1:0][3:0] f_il (input int ml, input int dl, input logic [31:0] v);
    int dle, cso;
    logic [N-1:0][3:0] r;
    r = '0;
    if ((ml > N) || (ml < dl)) return r;
    dle = ml < dl ? ml : dl;
    for (int cc = 0; cc < (ml / dle); cc++) begin
      cso = cc * 4 * dle;
      for (int b = 0; b < dle; b++)
        r[cc * dle + b] = v[(cso + b) % 29 +: 4];
    end
    return r;
  endfunction
  always_comb begin
    case (mode)
      2'd0: y = f_il(N, 16, d);
      2'd1: y = f_il(N, 4, d);
      default: y = f_il(N, 2, d);
    endcase
  end
endmodule
SV

cat > ref.sv <<'SV'
module top (input logic [31:0] d, input logic [1:0] mode, output logic [31:0] y);
  logic [7:0][3:0] r4, r2;
  always_comb begin
    r4 = '0;
    r2 = '0;
    for (int cc = 0; cc < 2; cc++)
      for (int b = 0; b < 4; b++)
        r4[cc * 4 + b] = d[(cc * 16 + b) % 29 +: 4];
    for (int cc = 0; cc < 4; cc++)
      for (int b = 0; b < 2; b++)
        r2[cc * 2 + b] = d[(cc * 8 + b) % 29 +: 4];
  end
  assign y = mode == 2'd0 ? 32'd0 : mode == 2'd1 ? r4 : r2;
endmodule
SV

for v in dut ref; do
    "$SN" -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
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
