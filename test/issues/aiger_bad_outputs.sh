#!/usr/bin/env bash
source "$(dirname "$0")/common.sh"

# CEC must still compare the ordinary outputs x and !x even when both bads are 0.
printf 'aig 1 1 0 1 0 1\n2\n0\n' > left.aig
printf 'aig 1 1 0 1 0 1\n3\n0\n' > right.aig
run_abc 'cec left.aig right.aig'
expect_log 'Networks are NOT EQUIVALENT'

# The ordinary output is 1. The bad property is a latch that stays 0.
printf 'aig 1 0 1 1 0 1\n2\n1\n2\n' > notbad.aig
printf 'aig 1 0 1 1 0\n2\n1\n' > out.aig
printf 'aig 1 1 0 1 0 2 1\n1\n2\n3\n1\ni0 x\no0 ordinary\nb0 alarm\nb1 second\nc0 assume_ok\nc\n' > mixed.aig

# Only properties have names. The input and latch are unnamed.
printf 'aig 2 1 1 1 0 1 1\n4\n1\n4\n2\nb0 alarm\nc0 assume_ok\nc\n' > partial.aig
run_abc '&read -b partial.aig; &write roundtrip.aig; &read roundtrip.aig; &put; print_io'
expect_log 'Primary outputs \(2\): 0=alarm 1=assume_ok'

for reader in read_aiger '&read'; do
    put=''
    if [ "$reader" = '&read' ]; then put='; &put'; fi

    run_abc "$reader notbad.aig$put; pdr"
    expect_log 'was asserted in frame 0'
    run_abc "$reader -b notbad.aig$put; pdr"
    expect_log 'Property proved'
    run_abc "$reader -b out.aig$put; pdr"
    expect_log 'was asserted in frame 0'

    run_abc "$reader mixed.aig$put; print_io; print_stats"
    expect_log 'Primary outputs \(4\): 0=ordinary 1=alarm 2=second 3=assume_ok'
    expect_log '4\(c=1\)'
    run_abc "$reader -b mixed.aig$put; print_io; print_stats; write_aiger selected.aig"
    expect_log 'Primary outputs \(3\): 0=alarm 1=second 2=assume_ok'
    expect_log '3\(c=1\)'
    # Check driver order and constraint polarity independently of the symbols.
    printf 'aig 1 1 0 0 0 2 1\n2\n3\n1\n' > expected
    head -n 4 selected.aig | cmp expected -
done
echo 'PASS: AIGER outputs next to bad-state properties'
