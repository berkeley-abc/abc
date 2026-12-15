#!/usr/bin/env bash
# Fields of one memory word written from separate always_ff blocks on the same clock edge fold into
# one write port, for both clock edges.
source "$(dirname "$0")/common.sh"
cat > top.sv <<'RTL'
typedef struct packed { logic [3:0] lo; logic [3:0] hi; } word_t;
module top(input clk, input [1:0] wa, input [1:0] ra, input [3:0] a, input [3:0] b,
           output [7:0] y, output [7:0] z);
  word_t pm [3:0];
  word_t nm [3:0];
  always_ff @(posedge clk) pm[wa].lo <= a;
  always_ff @(posedge clk) pm[wa].hi <= b;
  always_ff @(negedge clk) nm[wa].lo <= a;
  always_ff @(negedge clk) nm[wa].hi <= b;
  assign y = pm[ra];
  assign z = nm[ra];
endmodule
RTL
"$SN" -M top -o top.sn top.sv > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read top.sn; @lower_mem -a -c; @blast; @check"
expect_log 'Selected 2 memory occurrences'
reject_log 'Cannot lower'
expect_log 'SN design is consistent'
echo 'PASS: memory write merge'
