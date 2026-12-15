#!/usr/bin/env bash
# Gzip-compressed Liberty files are read directly.
source "$(dirname "$0")/common.sh"
gzip -c "$repo/demo.lib" > demo.lib.gz
run_abc "@slang $repo/counter.v; @read_lib demo.lib.gz; @map_cell; @check"
expect_log 'Bound SN library: 4 cells'
expect_log 'SN design is consistent'
echo 'PASS: gzip Liberty'
