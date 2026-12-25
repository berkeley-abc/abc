#!/usr/bin/env bash
# Regression test: fields of the same array element written by clocked processes on different clocks
# used to make the sparsely written array a memory with write ports on different clocks, which
# "@lower_mem -a -c" cannot lower ("different write clocks"). Constant-index words written by
# independent processes are now imported as registers. The same holds when each word of a sparse
# array is written by its own process on its own clock.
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
module top (input logic c1, c2, input logic [3:0] x, output logic [4:0] o, output logic [3:0] o2);
  typedef struct { logic [3:0] a; logic v; } s_t;
  s_t p [3:2];
  s_t q [3:2];
  genvar g;
  for (g = 2; g < 3; g++) begin : gb
    always_ff @(posedge c1) p[g+1].v <= q[g].v;
    always_ff @(posedge c2) p[g+1].a <= q[g].a;
  end
  always_comb begin
    q[2] = '{a:x, v:x[0]};
    q[3] = p[3];
  end
  assign o = {q[3].a, q[3].v};
  logic [3:0] w [4:1];
  for (g = 2; g <= 4; g++) begin : gw
    wire ck = g == 2 ? c1 : c2;
    always_ff @(posedge ck) w[g] <= x + g;
  end
  assign o2 = w[3] ^ w[4];
endmodule
SV

"$SN" -V -M top -o dut.sn dut.sv > sn.log 2>&1 || { cat sn.log; fail "sn failed"; }
printf '%s\n' '@read -M top dut.sn' '@lower_mem -a -c -n' '@ps -d' > pre.abc
"$ABC" -f pre.abc > pre.log 2>&1 || { cat pre.log; fail "abc failed"; }
if grep -q 'different write clocks' pre.log; then cat pre.log; fail "memory with write ports on different clocks"; fi
grep -q 'reg_out' pre.log || { cat pre.log; fail "no registers were imported"; }
# Clocks that are elements of a vector are distinct signals when their indices differ.
cat > idx.sv <<'SV'
module top (input logic [1:0] ck, input logic [3:0] x, output logic [4:0] o);
  typedef struct { logic [3:0] a; logic v; } s_t;
  s_t p [3:2];
  always_ff @(posedge ck[0]) p[3].v <= x[0];
  always_ff @(posedge ck[1]) p[3].a <= x;
  assign o = {p[3].a, p[3].v};
endmodule
SV
"$SN" -V -M top -o idx.sn idx.sv > idx.log 2>&1 || { cat idx.log; fail "sn failed on idx"; }
printf '%s\n' '@read -M top idx.sn' '@lower_mem -a -c -n' '@ps -d' > idx.abc
"$ABC" -f idx.abc > idx.out 2>&1 || { cat idx.out; fail "abc failed on idx"; }
if grep -q 'different write clocks' idx.out; then cat idx.out; fail "indexed clocks were treated as one signal"; fi
grep -q 'reg_out' idx.out || { cat idx.out; fail "no registers were imported for indexed clocks"; }
# A word that no process writes can be read, so the memory must stay (also with -p and on different clocks).
cat > keep1.sv <<'SV'
module top(input logic clk, input logic [3:0] x, output logic [11:0] y);
  logic [3:0] w [1:3];
  always_ff @(posedge clk) w[1] <= x;
  always_ff @(posedge clk) w[2] <= ~x;
  assign y = {w[1], w[2], w[3]};
endmodule
SV
sed 's/input logic clk/input logic clk, input logic clk2/; s/posedge clk) w\[2\]/posedge clk2) w[2]/' keep1.sv > keep2.sv
for f in keep1 keep2; do
    for opt in "" "-p"; do
        "$SN" -V -M top $opt -o $f.sn $f.sv > $f.log 2>&1 || { cat $f.log; fail "sn failed on $f"; }
        printf '%s\n' "@read -M top $f.sn" '@ps -d' > $f.abc
        "$ABC" -f $f.abc > $f.out 2>&1 || { cat $f.out; fail "abc failed on $f"; }
        grep -Eq 'mem = +1/12' $f.out || { cat $f.out; fail "$f $opt lost the memory with an observable unwritten word"; }
    done
done
echo "PASS"
