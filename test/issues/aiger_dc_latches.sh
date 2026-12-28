#!/usr/bin/env bash
# An AIGER latch whose reset value is its own literal may start at either
# value. In one.aig such a latch keeps its value, and the bad state is "latch
# is 1".
source "$(dirname "$0")/common.sh"
printf 'aig 1 0 1 0 0 1\n2 2\n2\n' > one.aig
for c in pdr int dprove 'bmc3 -F 5'; do
    run_abc "read_aiger one.aig; $c"
    expect_log 'was asserted in frame'
done
# two.aig: free latches a and b, bad state a & !b, reached in the initial state a = 1, b = 0.
printf 'aig 4 1 2 0 1 1\n4 4\n6 6\n8\n\001\003' > two.aig
run_abc 'read_aiger two.aig; pdr'
expect_log 'was asserted in frame 0'
# A latch with reset value 0 still starts at 0.
printf 'aig 1 0 1 0 0 1\n2\n2\n' > zero.aig
run_abc 'read_aiger zero.aig; pdr'
expect_log 'Property proved'
echo 'PASS: AIGER latches with a free initial value'
