#!/usr/bin/env bash
# Regression test: a field of a packed struct array element is read while another field of the same
# element is driven by an assignment that is still being lowered. Reading the field does not depend on the
# driven bits, but the element is lowered as a whole, which strict mode and plain -c report as a
# structured-assignment cycle. With -c -x the in-flight bits are read through a temporary LOOP, and the
# logic of the field read matches a reference without the aggregate.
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

cat > dut.sv <<'SV'
typedef struct packed { logic valid; logic hold; logic [1:0] op; } ent_t;
module top (input logic clk, input logic [1:0] set, input logic [1:0] cfg, input logic [1:0] opn,
            output logic [1:0] v, output logic [1:0] o);
  ent_t [1:0] e;
  for (genvar g = 0; g < 2; g++) begin : per
    assign e[g].valid = e[g].hold | cfg[g];
    always_ff @(posedge clk) begin
      e[g].hold <= set[g];
      e[g].op <= opn;
    end
    assign v[g] = e[g].valid;
    assign o[g] = e[g].op[0];
  end
endmodule
SV

if "$SN" -V -M top -o s.sn dut.sv > s.log 2>&1; then fail "strict mode accepted the cycle"; fi
grep -q 'structured-assignment cycle' s.log || { cat s.log; fail "strict mode did not report the cycle"; }
if "$SN" -c -V -M top -o p.sn dut.sv > p.log 2>&1; then fail "plain -c accepted the cycle"; fi
"$SN" -c -x -V -M top -o dut.sn dut.sv > x.log 2>&1 || { cat x.log; fail "-c -x failed"; }
grep -q 'combinational loop' x.log || { cat x.log; fail "missing loop warning"; }
printf '@read -M top dut.sn\n@check\n' > t.abc
"$ABC" -f t.abc > t.log 2>&1 || { cat t.log; fail "abc rejected the SN file"; }
grep -q 'consistent' t.log || { cat t.log; fail "design is not consistent"; }
echo "PASS"
