#!/usr/bin/env bash
# Regression test: an array written by always_ff blocks on different clocks and read at constant
# indices (including a word nobody writes) stays a memory unless -c -x explicitly approximates it.
#
# Run from the repository root; needs ABC_USE_SLANG=1 binaries (abc and sn).

set -eu

ABC=${ABC:-./abc}
case "$ABC" in /*) ;; *) ABC="$PWD/$ABC" ;; esac
SN=${SN:-$(dirname "$ABC")/sn}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cd "$TMP"

fail() { echo "FAIL: $1" >&2; exit 1; }

if [ ! -x "$SN" ]; then
    echo "SKIP: sn frontend is not built (use ABC_USE_SLANG=1)"
    exit 0
fi

cat > dut.sv <<'EOT'
module top (input logic clka, clkb, input logic [1:0] d, output logic [1:0] q);
  logic [1:0] mem [0:3];
  always_ff @(posedge clka) mem[0] <= d;
  always_ff @(posedge clkb) mem[1] <= ~d;
  assign q = mem[0] ^ mem[1] ^ mem[2];
endmodule
EOT

check() {
    src=$1; expected=$2; warn=$3; shift 3
    "$SN" "$@" -V -M top -o dut.sn "$src" > sn.log 2>&1 || { cat sn.log; fail "import $src $*"; }
    warnings=$(grep -c "split-clock memory 'mem'" sn.log || true)
    test "$warnings" = "$warn" || { cat sn.log; fail "unexpected warning count for $src $*"; }
    printf '@read -M top dut.sn\n@ps\n' > t.abc
    "$ABC" -f t.abc > t.log 2>&1 || { cat t.log; fail "read $src $*"; }
    grep -Eq "$expected" t.log || { cat t.log; fail "wrong representation for $src $*"; }
}

if "$SN" -x -V -M top -o invalid.sn dut.sv > invalid.log 2>&1; then fail "-x alone was accepted"; fi
check dut.sv 'mem = +1/' 0
check dut.sv 'mem = +1/' 0 -c
check dut.sv 'mem = +1/' 0 -c -W
check dut.sv 'reg = +2/' 1 -c -x
check dut.sv 'reg = +2/' 1 -c -x -W

# No warning for an exact split, and no approximate split for a dynamic address.
sed 's/ \^ mem\[2\]//' dut.sv > exact.sv
sed 's/mem\[2\]/mem[d]/' dut.sv > dynamic.sv
check exact.sv 'reg = +2/' 0 -c -x
check dynamic.sv 'mem = +1/' 0 -c -x

cat > loop.sv <<'SV'
module top(input logic clka, clkb, input logic [3:0] d, output logic [3:0] q);
  logic [3:0] mem [0:3];
  always_ff @(posedge clka) mem[1] <= d;
  always_ff @(posedge clkb) mem[2] <= ~d;
  always_comb begin
    q = 0;
    for (int i = 1; i <= 2; i++) q ^= mem[i];
  end
endmodule
SV
check loop.sv 'reg = +2/' 0
sed 's/for (int i = .*/q = mem[1] ^ mem[2];/' loop.sv > fixed.sv
"$SN" -V -M top -o fixed.sn fixed.sv > fixed.log 2>&1 || { cat fixed.log; fail "fixed reference"; }
"$ABC" -c '@cec dut.sn fixed.sn' > proof.log 2>&1 || { cat proof.log; fail "loop proof"; }
grep -q 'Networks are equivalent' proof.log || { cat proof.log; fail "loop differs from fixed reads"; }
sed 's/mem\[i\]/mem[i + d[0]]/' loop.sv > offset.sv
check offset.sv 'mem = +1/' 0 -c -x
sed 's/i <= 2/i <= 3/' loop.sv > hole.sv
check hole.sv 'mem = +1/' 0
check hole.sv 'reg = +2/' 1 -c -x

# A declaration initializer changes the induction variable; the second read reaches unwritten mem[3].
cat > init.sv <<'SV'
module top(input logic clka, clkb, input logic [3:0] d, output logic [3:0] q);
  logic [3:0] mem [0:3];
  always_ff @(posedge clka) mem[0] <= d;
  always_ff @(posedge clka) mem[1] <= d + 4'd1;
  always_ff @(posedge clkb) mem[2] <= ~d;
  always_comb begin
    q = 0;
    for (int i = 0; i < 3; i++) begin
      automatic int k = (i = i + 1);
      q ^= mem[i];
    end
  end
endmodule
SV
check init.sv 'mem = +1/' 0
check init.sv 'mem = +1/' 0 -c -x

echo "PASS"
