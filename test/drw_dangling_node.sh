#!/usr/bin/env bash
# Regression test for AIG rewriting leaving a dangling node.
# In drw_dangling_node.aig a node has a cut whose leaf is the AND of two other
# leaves. The structure Dar_LibBuildBest() builds for it simplifies to a constant,
# leaving a node built for it without fanouts. Dar_ManRewrite() did not remove it,
# and the Aig_ManDupDfs() after it failed its node-count assertion.
set -eu
ABC=${ABC:-./abc}
TEST_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
AIG="$TEST_DIR/drw_dangling_node.aig"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
fail() { echo "FAIL: $1" >&2; exit 1; }

"$ABC" -s -c "read $AIG; strash; drw; write_aiger $TMP/drw.aig; echo DRW_DONE" > "$TMP/drw.log" 2>&1 || true
grep -q '^DRW_DONE' "$TMP/drw.log" || { cat "$TMP/drw.log"; fail "drw did not complete"; }

"$ABC" -s -c "&r $AIG; &dch; &w $TMP/dch.aig; echo DCH_DONE" > "$TMP/dch.log" 2>&1 || true
grep -q '^DCH_DONE' "$TMP/dch.log" || { cat "$TMP/dch.log"; fail "&dch did not complete"; }

for OUT in drw dch; do
    "$ABC" -s -c "&cec $AIG $TMP/$OUT.aig; echo CEC_DONE" > "$TMP/cec_$OUT.log" 2>&1 || true
    grep -q '^CEC_DONE' "$TMP/cec_$OUT.log" || { cat "$TMP/cec_$OUT.log"; fail "incomplete CEC after $OUT"; }
    grep -q 'Networks are equivalent' "$TMP/cec_$OUT.log" || { cat "$TMP/cec_$OUT.log"; fail "$OUT changed the function"; }
done

echo 'PASS: drw and &dch remove the nodes a simplified replacement leaves dangling'
