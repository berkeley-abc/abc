#!/usr/bin/env bash
# Regression test: a range assignment whose value reads other bits of the same vector
# ("assign v[7:1] = x[0] ? v[6:0] : x;") has no bit-level cycle but is a word-level cycle
# for the structured-assignment lowering. Check it at its original ports.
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

"$SN" -V -M top -o dut.sn dut.sv > x.log 2>&1 || { cat x.log; fail "import failed"; }
printf '@read -M top dut.sn\n@check\n' > t.abc
"$ABC" -f t.abc > t.log 2>&1 || { cat t.log; fail "abc rejected the SN file"; }
grep -q 'consistent' t.log || { cat t.log; fail "design is not consistent"; }

{
  echo 'module top (input logic a, input logic [6:0] x, output logic [7:0] v);'
  echo '  wire t0 = a;'
  for k in 0 1 2 3 4 5 6; do echo "  wire t$((k+1)) = x[0] ? t$k : x[$k];"; done
  echo '  assign v = {t7,t6,t5,t4,t3,t2,t1,t0};'
  echo 'endmodule'
} > ref.sv
"$SN" -V -M top -o ref.sn ref.sv > ref.log 2>&1 || { cat ref.log; fail "sn failed on ref.sv"; }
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
grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "result differs from the unrolled reference"; }

# A truly cyclic bit dependency must stay an error even with -x.
cat > cyc.sv <<'EOT'
module top (output logic [7:0] v);
  assign v[0] = 1'b0;
  assign v[7:1] = ~v[7:1];
endmodule
EOT
if "$SN" -c -x -V -M top -o cyc.sn cyc.sv > cyc.log 2>&1; then fail "-c -x accepted a bit-level cycle"; fi
cat > rot.sv <<'EOT'
module top (input logic a, output logic [7:0] v);
  assign v[0] = a;
  assign v[7:1] = {v[1], v[7:2]};
endmodule
EOT
if "$SN" -c -x -V -M top -o rot.sn rot.sv > rot.log 2>&1; then fail "-c -x accepted a rotating cycle"; fi

echo "PASS"
