#!/usr/bin/env bash
# A failing @read_lib names the stage and the file that failed.
source "$(dirname "$0")/common.sh"
"$ABC" -s -c "@slang $repo/counter.v; @read_lib missing.lib" > abc.log 2>&1 || true
expect_log '@read_lib: cannot load missing.lib'
echo 'PASS: @read_lib diagnostics'
