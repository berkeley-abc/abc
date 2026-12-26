#!/usr/bin/env bash
# Regression test: a for-loop whose bound is a procedural local computed by earlier loops
# (here "length", counted by a previous halving stage) used to fail with
# "procedural for-loop condition has no supported bound". The result is compared with a
# hand-written reference by combinational equivalence checking. Further cases cover a slice
# in the bound, a signed local widened in an unsigned and in a signed context, and a clocked
# loop that writes a different register bit on every iteration.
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
module top (input logic [7:0] d, output logic [3:0] cnt);
  int length, new_length;
  logic [3:0] stage [0:1][0:7];
  always_comb begin
    new_length = 0;
    for (int y = 0; y < 2; y++)
      for (int z = 0; z < 8; z++)
        stage[y][z] = '0;
    for (int pos = 1; pos <= 8; pos = pos + 2) begin
      stage[0][new_length] = {3'b0, d[pos-1]} + {3'b0, d[pos]};
      new_length++;
    end
    length = new_length;
    new_length = 0;
    for (int pos = 1; pos <= length; pos = pos + 2) begin
      if (pos == length) stage[1][new_length] = stage[0][pos-1];
      else               stage[1][new_length] = stage[0][pos-1] + stage[0][pos];
      new_length++;
    end
    cnt = stage[1][0];
  end
endmodule
SV

cat > ref.sv <<'SV'
module top (input logic [7:0] d, output logic [3:0] cnt);
  assign cnt = 4'(d[0]) + 4'(d[1]) + 4'(d[2]) + 4'(d[3]);
endmodule
SV

cat > seq.sv <<'SV'
module top (input logic clk, input logic [7:0] d, output logic [7:0] q);
  int n;
  logic [7:0] v;
  logic signed [3:0] s;
  logic [7:0] r;
  always_ff @(posedge clk) begin
    v = 8'd0;
    s = -4'sd1;
    n = 0;
    for (int i = 0; i < 4; i++) begin v[i*2] = 1'b1; n++; end
    // v[7:5] is unsigned, so s is zero-extended to 15 and the bound is 21.
    for (int pos = 0; pos < v[7:5] + n + s; pos++)
      r[pos] <= d[pos];
  end
  assign q = r;
endmodule
SV
cat > seq_ref.sv <<'SV'
module top (input logic clk, input logic [7:0] d, output logic [7:0] q);
  logic [7:0] r;
  always_ff @(posedge clk) r <= d;
  assign q = r;
endmodule
SV
cat > sgn.sv <<'SV'
module top (input logic [7:0] d, output logic [7:0] q);
  int length;
  logic signed [3:0] s;
  logic [7:0] arr [0:7];
  always_comb begin
    s = -4'sd1;
    length = 0;
    for (int i = 0; i < 8; i += 2) length++;
    for (int y = 0; y < 8; y++) arr[y] = '0;
    // Every operand is signed, so s is sign-extended and the bound is 3.
    for (int pos = 0; pos < length + s; pos++)
      arr[pos] = {7'b0, d[pos]};
    q = arr[0] + arr[1] + arr[2] + arr[3];
  end
endmodule
SV
cat > sgn_ref.sv <<'SV'
module top (input logic [7:0] d, output logic [7:0] q);
  assign q = {7'b0, d[0]} + {7'b0, d[1]} + {7'b0, d[2]};
endmodule
SV

cat > indexed.sv <<'SV'
module top(input logic clk, input logic [2:0] d, output logic [2:0] q);
  int n;
  always_ff @(posedge clk) begin
    n = 3;
    for (int j = 1; j <= n; j++) q[j-1] <= d[j-1];
  end
endmodule
SV
cat > indexed_ref.sv <<'SV'
module top(input logic clk, input logic [2:0] d, output logic [2:0] q);
  always_ff @(posedge clk) q <= d;
endmodule
SV
cat > stop.sv <<'SV'
module top(input logic en, output logic [2:0] q);
  always_comb begin
    q = 0;
    for (int j = 0; j < 3 && ((j == 0) ? en : 1); j++) q[j] = 1;
  end
endmodule
SV
cat > stop_ref.sv <<'SV'
module top(input logic en, output logic [2:0] q);
  assign q = {3{en}};
endmodule
SV
cat > unknown.sv <<'SV'
module top(input int n, output logic q);
  always_comb begin
    q = 0;
    for (int i = 1; i <= n; i++) q = ~q;
  end
endmodule
SV
cat > stride.sv <<'SV'
module top(input logic clk, input logic [2:0] n, input logic [7:0] d, output logic [7:0] q);
  always_ff @(posedge clk) for (int i = 0; i < n; i += 2) q[i] <= d[i];
endmodule
SV

# A function loop whose test folds at the first iteration and needs a local afterwards.
cat > fn.sv <<'SV'
module top(input logic [3:0] a, output logic [3:0] y);
  function automatic logic [3:0] f(input logic [3:0] x);
    int n;
    n = 3;
    f = 0;
    for (int i = 0; i == 0 || i < n; i++) f = f + x;
  endfunction
  assign y = f(a);
endmodule
SV
cat > fn_ref.sv <<'SV'
module top(input logic [3:0] a, output logic [3:0] y);
  assign y = a + a + a;
endmodule
SV
# A loop that changes its own bound through a name the write analysis cannot resolve.
cat > rewrite.sv <<'SV'
module top(input logic [7:0] d, output logic [7:0] q);
  int n;
  always_comb begin
    n = 6;
    q = 0;
    for (int j = 1; j <= n; j++) begin
      q[j-1] = d[j-1];
      top.n = 3;
    end
  end
endmodule
SV
sed "s/top\.n = 3;/{>>{n}} = 32'd3;/" rewrite.sv > stream.sv
cat > calls.sv <<'SV'
module top(input logic [7:0] d, output logic [7:0] q);
  int n;
  function automatic logic inv(input logic x); return ~x; endfunction
  always_comb begin
    n = 5;
    q = 0;
    for (int j = 1; j <= $signed(n); j += 2) q[j] = inv(d[j]);
  end
endmodule
SV
sed 's/return ~x;/n = 1; return ~x;/' calls.sv > side_effect.sv
cat > calls_ref.sv <<'SV'
module top(input logic [7:0] d, output logic [7:0] q);
  assign q = ~d & 8'h2a;
endmodule
SV
# A target the write analysis cannot resolve blocks only the values it names.
cat > unpack.sv <<'SV'
module top(input logic [7:0] x, output logic [7:0] y);
  typedef struct packed { logic [3:0] hi, lo; } pair_t;
  function automatic logic [7:0] f(input logic [7:0] v);
    int n;
    logic [3:0] a, b;
    pair_t p;
    p = v;
    n = 3;
    f = 0;
    for (int i = 0; i < n; i++) begin
      {>>{a, b}} = v;
      f = f + {4'b0, a} + {4'b0, b} + 8'(i);
    end
  endfunction
  assign y = f(x);
endmodule
SV
sed "s/{>>{a, b}} = v;/'{a, b} = p;/" unpack.sv > pattern.sv
cat > unpack_ref.sv <<'SV'
module top(input logic [7:0] x, output logic [7:0] y);
  assign y = 8'd3 * ({4'b0, x[7:4]} + {4'b0, x[3:0]}) + 8'd3;
endmodule
SV
# Diagnose the outer trip count before attempting to lower the inner loop.
cat > runaway.sv <<'SV'
module top(input int limit, output logic q);
  int n, m;
  always_comb begin
    n = -1;
    m = limit;
    q = 0;
    for (int j = 0; j != n; j++)
      for (int k = 1; k <= m; k++) q = ~q;
  end
endmodule
SV

check() {
    for v in "$1" "$2"; do
        "$SN" $mode -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
    done
    printf '@read -M top %s.sn\n@blast -f\n&w a.aig\n@read -M top %s.sn\n@blast -f\n&w b.aig\n&r a.aig\n&cec b.aig\n' "$1" "$2" > cec.abc
    "$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed on $1"; }
    grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "$1 differs from the reference"; }
}

for mode in '' -c; do
    check dut ref
    check seq seq_ref
    check sgn sgn_ref
    check indexed indexed_ref
    check stop stop_ref
    check fn fn_ref
    check calls calls_ref
    check unpack unpack_ref
    check pattern unpack_ref
    for f in unknown stride rewrite stream side_effect; do
        if "$SN" $mode -V -M top -o "$f.sn" "$f.sv" > "$f.log" 2>&1; then fail "accepted $f"; fi
        grep -q 'no supported bound' "$f.log" || { cat "$f.log"; fail "wrong diagnostic for $f"; }
    done
done
if "$SN" -V -M top -o runaway.sn runaway.sv > runaway.log 2>&1; then fail "accepted runaway loop"; fi
grep -q 'exceeds the unrolling limit' runaway.log || { cat runaway.log; fail "did not check outer bound"; }
echo "PASS"
