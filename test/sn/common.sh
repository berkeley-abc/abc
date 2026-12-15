#!/usr/bin/env bash
# Shared setup for SystemVerilog-frontend (sn) regressions. Run from the repository root.
# The tests are skipped when the optional companion was not built (make ABC_USE_SLANG=1).
set -eu
ABC=${ABC:-./abc}
case "$ABC" in /*) ;; *) ABC="$PWD/$ABC" ;; esac
SN=${SN:-$(dirname "$ABC")/sn}
if [ ! -x "$SN" ]; then
    echo "SKIP: $SN is not built"
    exit 0
fi
repo=$PWD
sn_tmp=$(mktemp -d)
trap 'rm -rf "$sn_tmp"' EXIT
cd "$sn_tmp"

run_abc() {
    "$ABC" -s -c "$1" > abc.log 2>&1 || { cat abc.log; exit 1; }
}

expect_log() {
    grep -Eq "$1" abc.log || { cat abc.log; echo "Missing: $1" >&2; exit 1; }
}

reject_log() {
    if grep -Eq "$1" abc.log; then cat abc.log; echo "Unexpected: $1" >&2; exit 1; fi
}
