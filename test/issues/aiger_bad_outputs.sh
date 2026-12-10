#!/usr/bin/env bash
# In AIGER 1.9, plain outputs are not properties once a file has bad-state
# properties. notbad.aig has a constant-1 output and the bad property "latch
# is 1" on a latch that stays 0.
source "$(dirname "$0")/common.sh"
printf 'aig 1 0 1 1 0 1\n2\n1\n2\n' > notbad.aig
run_abc 'read_aiger notbad.aig; pdr'
expect_log 'Property proved'
# Without a bad section, the outputs stay the properties.
printf 'aig 1 0 1 1 0\n2\n1\n' > out.aig
run_abc 'read_aiger out.aig; pdr'
expect_log 'was asserted in frame 0'
echo 'PASS: AIGER outputs next to bad-state properties'
