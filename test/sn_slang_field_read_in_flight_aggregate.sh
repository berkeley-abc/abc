#!/usr/bin/env bash
# Regression test: a structured assignment reads a sibling field of the same array element. The field is
# driven by a clocked process, so the read must be wired to that driver directly. Checks packed and unpacked
# arrays of structs (equivalence at the original ports against a reference without aggregates, and no LOOP
# or extra boundary), and that a genuine self-cycle on one field is still rejected.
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

body() {
cat <<'SV'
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
}
hdr='typedef struct packed { logic valid; logic hold; logic [1:0] op; } ent_t;
module top (input logic clk, input logic [1:0] set, input logic [1:0] cfg, input logic [1:0] opn,
            output logic [1:0] v, output logic [1:0] o);'
{ echo "$hdr"; echo '  ent_t [1:0] e;'; body; } > packed.sv
{ echo "$hdr"; echo '  ent_t e [2];'; body; } > unpacked.sv
cat > ref.sv <<'SV'
module top (input logic clk, input logic [1:0] set, input logic [1:0] cfg, input logic [1:0] opn,
            output logic [1:0] v, output logic [1:0] o);
  for (genvar g = 0; g < 2; g++) begin : per
    logic [1:0] op;
    logic hold;
    always_ff @(posedge clk) begin
      hold <= set[g];
      op <= opn;
    end
    assign v[g] = hold | cfg[g];
    assign o[g] = op[0];
  end
endmodule
SV
"$SN" -V -M top -o ref.sn ref.sv > ref.log 2>&1 || { cat ref.log; fail "sn failed on ref.sv"; }

for kind in packed unpacked; do
    "$SN" -V -M top -o $kind.sn $kind.sv > $kind.log 2>&1 || { cat $kind.log; fail "$kind array was rejected"; }
    if grep -q 'combinational loop' $kind.log; then cat $kind.log; fail "$kind array created a loop"; fi
    cat > cec_$kind.abc <<ABCSCRIPT
@read -M top $kind.sn
@blast -f
&w $kind.aig
@read -M top ref.sn
@blast -f
&w ref.aig
&r $kind.aig
&cec ref.aig
ABCSCRIPT
    "$ABC" -f cec_$kind.abc > cec_$kind.log 2>&1 || { cat cec_$kind.log; fail "abc failed on the $kind check"; }
    grep -q 'Networks are equivalent' cec_$kind.log || { cat cec_$kind.log; fail "$kind array differs from the reference"; }
done

cat > cycle.sv <<'SV'
typedef struct packed { logic a; logic b; } pair_t;
module top (input logic x, output logic y);
  pair_t [0:0] e;
  assign e[0].a = e[0].a ^ x;
  assign e[0].b = x;
  assign y = e[0].a;
endmodule
SV
if "$SN" -V -M top -o cycle.sn cycle.sv > cycle.log 2>&1; then fail "self-cycle on one field was accepted"; fi
grep -q 'structured-assignment cycle' cycle.log || { cat cycle.log; fail "self-cycle was not reported"; }
echo "PASS"
