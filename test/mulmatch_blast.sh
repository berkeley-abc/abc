#!/usr/bin/env bash
# Exercise reference selection and check both CEC verdicts.
set -eu
ABC=${1:-${ABC:-./abc}}
case "$ABC" in /*) ;; *) ABC="$PWD/$ABC" ;; esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cat > mul.v <<'VERILOG'
module top(a,b,p);
input [15:0] a,b;
output [31:0] p;
assign p = a * b;
endmodule
VERILOG

check() {
    local design=$1 flags=$2 expected=$3
    if ! "$ABC" -s -c "%read $design.v; %blast $flags; &w $design.aig; &r $design.aig; &mulmatch -Bv; &cec $design.aig" > out.log 2>&1 ||
       ! grep -q '^&mulmatch: blast=.*score=1\.' out.log ||
       ! grep -q "^Networks are $expected" out.log ||
       grep -Eq '^Error|^usage:|unknown command' out.log; then
        cat out.log >&2
        exit 1
    fi
    echo "PASS $design %blast $flags ($expected)"
}

for flags in '' -a -b -ba -p -pa -w -wa; do
    rm -f mul.aig
    check mul "$flags" equivalent
done

# Inverting the high product bit preserves the internal signatures.
# A perfect score must still allow CEC to detect a mismatch.
cat > wrong.v <<'VERILOG'
module top(a,b,p);
input [15:0] a,b;
output [31:0] p;
wire [31:0] m;
assign m = a * b;
assign p = m ^ 32'h80000000;
endmodule
VERILOG
check wrong -b 'NOT EQUIVALENT'
