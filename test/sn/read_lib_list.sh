#!/usr/bin/env bash
# "@read_lib -f list.txt" reads library paths from a file, beyond the ABC command-line length limit.
source "$(dirname "$0")/common.sh"
cp "$repo/demo.lib" demo.lib
{
    echo '# comments and blank lines are ignored'
    echo
    echo "  $PWD/demo.lib"
} > libs.txt
run_abc "@slang $repo/counter.v; @read_lib -f libs.txt; @map_cell; @check"
expect_log 'Bound SN library: 4 cells'
expect_log 'SN design is consistent'
echo 'PASS: @read_lib -f'
