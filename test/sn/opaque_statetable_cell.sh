#!/usr/bin/env bash
# A multi-state sequential cell described by a statetable has no single flip-flop model. It is kept as an
# opaque boundary when sequential gates are opaque (@blast -f), instead of failing the extraction.
source "$(dirname "$0")/common.sh"
sed '$d' "$repo/demo.lib" > st.lib
cat >> st.lib <<'LIB'
  cell(SYNC2) {
    area : 6;
    pin(IQ1) { direction : internal; internal_node : IQ1; }
    pin(CK) { direction : input; clock : true; }
    pin(D) { direction : input; }
    pin(RB) { direction : input; }
    pin(Q) { direction : output; state_function : "IQ2"; }
    statetable("RB CK D", "IQ1 IQ2") {
      table : " H R H/L : - - : H/L - ,\
                H R -   : H/L - : - H/L ,\
                H ~R -  : - - : N N ,\
                L - -   : - - : L L ";
    }
  }
}
LIB
cat > top.v <<'RTL'
module top(input clk, input rstb, input d, output q);
  SYNC2 u (.CK(clk), .D(d), .RB(rstb), .Q(q));
endmodule
RTL
"$SN" -M top -L st.lib -o top.sn top.v > sn.log 2>&1 || { cat sn.log; exit 1; }
run_abc "@read top.sn; @blast -f; @ps; @check"
reject_log 'no supported bound function'
expect_log 'SN design is consistent'
echo 'PASS: opaque statetable cell'
