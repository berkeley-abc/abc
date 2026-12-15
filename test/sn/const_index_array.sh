#!/usr/bin/env bash
# Arrays that are only written through constant indices (one register per element, possibly written
# field by field) are plain registers, not memories.
source "$(dirname "$0")/common.sh"
cat > top.sv <<'RTL'
typedef struct packed { logic [3:0] a; logic [3:0] b; } word_t;
module top(input clk, input [3:0] x, input [3:0] y, input s, output [3:0] o, output [3:0] p);
  logic [3:0] r [1:0];
  word_t w [1:0];
  always_ff @(posedge clk) r[0] <= x;
  always_ff @(posedge clk) r[1] <= y;
  always_ff @(posedge clk) begin
    w[0].a[1:0] <= x[1:0];
    w[0].a[3:2] <= y[3:2];
    w[0].b <= y;
    w[1].a <= y;
    w[1].b <= x;
  end
  assign o = s ? r[1] : r[0];
  assign p = w[0].a ^ w[1].b;
endmodule
RTL
"$SN" -M top -o top.sn top.sv > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read top.sn; @lower_mem -a -c; @blast; @check"
expect_log 'Selected 0 memory occurrences'
reject_log 'Cannot lower'
expect_log 'SN design is consistent'
echo 'PASS: constant-index arrays'
