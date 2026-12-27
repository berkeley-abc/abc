#!/bin/sh
# Regression test for berkeley-abc/abc#601:
# `ind -x` allocated Aig_ManRegNum(p)-1 registers and skipped register 0,
# producing a mismatched counterexample. It also printed the "set to be the
# CEX to induction" message even when induction proved the property.
set -eu
ABC=${ABC:-${1:-./abc}}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
fail() { echo "FAIL: $1" >&2; exit 1; }

# Case 1: 3-latch counter with 0 PIs from issue #601 (aag 8 0 3 1 5).
# Binary AIGER encoding:
#   AND 8  = (4, 2)  -> deltas 4, 2
#   AND 10 = (9, 6)  -> deltas 1, 3
#   AND 12 = (5, 3)  -> deltas 7, 2
#   AND 14 = (13, 9) -> deltas 1, 4
#   AND 16 = (8, 6)  -> deltas 8, 2
printf 'aig 8 0 3 1 5\n3\n14\n10\n16\n\004\002\001\003\007\002\001\004\010\002' > "$TMP/cnt.aig"

"$ABC" -c "read_aiger $TMP/cnt.aig; print_stats" > "$TMP/stats.log" 2>&1
grep -q 'i/o = *0/ *1 *lat = *3 *and = *5' "$TMP/stats.log" || { cat "$TMP/stats.log"; fail "unexpected cnt.aig stats"; }

"$ABC" -c "read_aiger $TMP/cnt.aig; ind -F 2 -x; write_cex -f $TMP/cex.txt; testcex -a; &get; testcex" > "$TMP/ind_cti.log" 2>&1
grep -q 'The current CEX in ABC is set to be the CEX to induction.' "$TMP/ind_cti.log" || { cat "$TMP/ind_cti.log"; fail "missing CEX-set message on CTI"; }
if grep -q 'does not fail any outputs' "$TMP/ind_cti.log"; then
    cat "$TMP/ind_cti.log"
    fail "testcex says CTI fails no outputs"
fi
grep -q 'Main AIG: The cex is correct.' "$TMP/ind_cti.log" || { cat "$TMP/ind_cti.log"; fail "Main AIG testcex did not report valid CEX"; }
grep -q 'And  AIG: The cex is correct.' "$TMP/ind_cti.log" || { cat "$TMP/ind_cti.log"; fail "And AIG testcex did not report valid CEX"; }
for token in 'lo0@0=1' 'lo1@0=1' 'lo2@0=1'; do
    grep -q "$token" "$TMP/cex.txt" || { cat "$TMP/cex.txt"; fail "expected $token in cex.txt"; }
done

"$ABC" -c "read_aiger $TMP/cnt.aig; ind -F 5 -x" > "$TMP/ind_proved.log" 2>&1
grep -q 'Networks are equivalent.' "$TMP/ind_proved.log" || { cat "$TMP/ind_proved.log"; fail "expected equivalence for -F 5"; }
if grep -q 'The current CEX in ABC is set to be the CEX to induction.' "$TMP/ind_proved.log"; then
    cat "$TMP/ind_proved.log"
    fail "printed CEX-set message even though property was proved"
fi

# Case 2: sequential network with both a PI and 2 registers.
# Reset state is r0=0, r1=0; both latches hold their value, and po = x & r0 & r1.
cat > "$TMP/pi_reg.blif" <<'EOF'
.model pi_reg
.inputs x
.outputs po
.latch r0 r0 0
.latch r1 r1 0
.names x r0 r1 po
111 1
.end
EOF

"$ABC" -c "read_blif $TMP/pi_reg.blif; strash; ind -F 1 -x; write_cex -f $TMP/cex2.txt; testcex -a; &get; testcex" > "$TMP/pi_reg.log" 2>&1
if grep -q 'does not fail any outputs' "$TMP/pi_reg.log"; then
    cat "$TMP/pi_reg.log"
    fail "pi_reg CTI fails no outputs"
fi
grep -q 'Main AIG: The cex is correct.' "$TMP/pi_reg.log" || { cat "$TMP/pi_reg.log"; fail "pi_reg Main AIG testcex did not report valid CEX"; }
grep -q 'And  AIG: The cex is correct.' "$TMP/pi_reg.log" || { cat "$TMP/pi_reg.log"; fail "pi_reg And AIG testcex did not report valid CEX"; }
grep -q 'x@0=1' "$TMP/cex2.txt" || { cat "$TMP/cex2.txt"; fail "expected x@0=1 in cex2.txt"; }
test "$(grep -o '=1' "$TMP/cex2.txt" | wc -l | tr -d ' ')" -eq 3 || { cat "$TMP/cex2.txt"; fail "expected 3 bits equal to 1 in cex2.txt"; }

echo 'PASS: ind -x stores all registers and only reports CEX when present'
