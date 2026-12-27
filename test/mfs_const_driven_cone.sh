#!/usr/bin/env bash
# Check mfs when constant nodes drive non-constant nodes unreachable from CIs.
set -eu
ABC=${ABC:-./abc}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
fail() { echo "FAIL: $1" >&2; exit 1; }

cat > "$TMP/const_cone_1lvl.blif" <<'BLIF'
.model const_cone_1lvl
.inputs a b
.outputs y
.names c0
.names c0 n1
0 1
.names t2 t1 y
1- 1
-1 1
.names t1 b t2
11 1
.names a n1 t1
11 1
.end
BLIF

cat > "$TMP/const_cone_multilvl.blif" <<'BLIF'
.model const_cone_multilvl
.inputs a b
.outputs y
.names c0
.names c0 n1
0 1
.names n1 n1 n2
00 1
.names t2 t1 y
1- 1
-1 1
.names t1 b t2
11 1
.names a n2 t1
11 1
.end
BLIF

for input in "$TMP"/*.blif; do
    name=$(basename "$input" .blif)
    after="$TMP/${name}_after.blif"
    "$ABC" -s -c "read_blif $input; mfs; write_blif $after; echo MFS_DONE" > "$TMP/mfs.log" 2>&1 \
        || { cat "$TMP/mfs.log"; fail "$name: mfs aborted"; }
    grep -q 'MFS_DONE' "$TMP/mfs.log" || { cat "$TMP/mfs.log"; fail "$name: incomplete mfs"; }
    "$ABC" -s -c "cec $input $after; echo CEC_DONE" > "$TMP/cec.log" 2>&1 \
        || { cat "$TMP/cec.log"; fail "$name: cec failed"; }
    grep -q 'CEC_DONE' "$TMP/cec.log" || { cat "$TMP/cec.log"; fail "$name: incomplete cec"; }
    grep -q 'Networks are equivalent' "$TMP/cec.log" || { cat "$TMP/cec.log"; fail "$name: equivalence"; }
    echo "PASS: $name"
done
echo 'All mfs constant-driven cone tests passed.'
