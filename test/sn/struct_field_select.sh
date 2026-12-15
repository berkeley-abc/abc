#!/usr/bin/env bash
# Bit and range selects of a packed struct field are ordinary packed selects: the same field of two
# struct variables (or array elements) must not be conflated. Checked against a flat reference by CEC.
source "$(dirname "$0")/common.sh"
cat > top.sv <<'RTL'
typedef struct packed { logic [3:0] a; logic [3:0] b; } t_s;
module top(input [3:0] x, input [3:0] y, output logic [3:0] o);
  t_s p, q;
  always_comb begin
    p = '0; q = '0;
    p.a[1:0] = x[1:0];
    q.a[1:0] = y[1:0];
    p.a[3] = y[3];
  end
  assign o = p.a ^ q.a;
endmodule
RTL
cat > ref.sv <<'RTL'
module top(input [3:0] x, input [3:0] y, output [3:0] o);
  wire [3:0] pa = {y[3], 1'b0, x[1:0]};
  wire [3:0] qa = {2'b0, y[1:0]};
  assign o = pa ^ qa;
endmodule
RTL
for n in top ref; do
    "$SN" -M top -o $n.sn $n.sv > sn_$n.log 2>&1 || { cat sn_$n.log; exit 1; }
    run_abc "@read $n.sn; @blast; &w $n.aig"
done
run_abc "&r ref.aig; &cec top.aig"
expect_log 'Networks are equivalent'
echo 'PASS: packed struct field selects'
