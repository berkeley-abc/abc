#!/usr/bin/env bash
# Regression test for procedural for-loops whose condition has a constant bound next to a data-dependent
# conjunct, such as `i < 4 && !stop`.
#
# The constant bound limits the iteration count only for the direction and stride of the step: `i < N` bounds a
# loop that counts up, `i >= N` one that counts down, and the stride is part of the count. Each result is compared
# with a hand-written reference by combinational equivalence checking.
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

# Counts up by one; the data-dependent conjunct ends the loop early.
cat > up.sv <<'SV'
module top (input logic [7:0] a, input logic [7:0] b, output logic [3:0] y);
  always_comb begin
    logic stop;
    stop = 1'b0;
    y = '0;
    for (int i = 0; i < 4 && !stop; i++) begin
      y[i] = a[i];
      if (b[i]) stop = 1'b1;
    end
  end
endmodule
SV
cat > up_ref.sv <<'SV'
module top (input logic [7:0] a, input logic [7:0] b, output logic [3:0] y);
  always_comb begin
    y[0] = a[0];
    y[1] = b[0] ? 1'b0 : a[1];
    y[2] = (b[0] | b[1]) ? 1'b0 : a[2];
    y[3] = (b[0] | b[1] | b[2]) ? 1'b0 : a[3];
  end
endmodule
SV

# Counts up by two: visits 1, 3 and 5.
cat > stride.sv <<'SV'
module top (input logic [7:0] a, input logic take, output logic [7:0] y);
  always_comb begin
    y = '0;
    for (int i = 1; i <= 6 && take; i += 2)
      y[i] = a[i];
  end
endmodule
SV
cat > stride_ref.sv <<'SV'
module top (input logic [7:0] a, input logic take, output logic [7:0] y);
  always_comb y = take ? {2'b00, a[5], 1'b0, a[3], 1'b0, a[1], 1'b0} : '0;
endmodule
SV

# Counts down by two while `i < 4` holds already at the start: the upper bound does not limit the loop, the lower
# bound does. It visits 3 and 1.
cat > down.sv <<'SV'
module top (input logic take, output logic [3:0] y);
  always_comb begin
    y = '0;
    for (int i = 3; i < 4 && i >= 0 && take; i = i - 2)
      y[i] = 1'b1;
  end
endmodule
SV
cat > down_ref.sv <<'SV'
module top (input logic take, output logic [3:0] y);
  always_comb y = {take, 1'b0, take, 1'b0};
endmodule
SV

for t in up stride down; do
    for v in $t ${t}_ref; do
        "$SN" -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
    done
    cat > "$t.cec.abc" <<EOT
@read -M top $t.sn
@blast -f
&w $t.aig
@read -M top ${t}_ref.sn
@blast -f
&w ${t}_ref.aig
&r $t.aig
&cec ${t}_ref.aig
EOT
    "$ABC" -f "$t.cec.abc" > "$t.cec.log" 2>&1 || { cat "$t.cec.log"; fail "abc failed on $t"; }
    grep -q 'Networks are equivalent' "$t.cec.log" || { cat "$t.cec.log"; fail "$t differs from the reference"; }
done
echo "PASS"
