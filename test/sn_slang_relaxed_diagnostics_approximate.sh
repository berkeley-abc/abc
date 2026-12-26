#!/usr/bin/env bash
# Regression test for the diagnostics that only `-c -x` relaxes: a hierarchical name in a constant
# expression, a reversed range select, and a package defined by two different files. Strict mode and
# plain -c keep reporting them.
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

cat > hier.sv <<'EOT'
module child #(parameter int W = 4) (input logic [W-1:0] a, output logic [W-1:0] y);
  assign y = ~a;
endmodule
module top (input logic [3:0] a, output logic [3:0] y, output logic [3:0] z);
  child #(.W(4)) u (.a(a), .y(y));
  localparam int N = u.W;
  assign z = a[N-1:0];
endmodule
EOT
cat > rev.sv <<'EOT'
module top (input logic [3:0] a, output logic [1:0] y);
  assign y = a[0:1];
endmodule
EOT
cat > pkg1.sv <<'EOT'
package p; localparam int W = 4; endpackage
EOT
cat > pkg2.sv <<'EOT'
package p; localparam int W = 5; endpackage
EOT
cat > use.sv <<'EOT'
module top (input logic [3:0] a, output logic [3:0] y);
  import p::*;
  assign y = a;
endmodule
EOT

check() { # name pattern files...
    name=$1; pattern=$2; shift 2
    if "$SN" -V -M top -o s.sn "$@" > s.log 2>&1; then fail "strict mode accepted $name"; fi
    grep -q "$pattern" s.log || { cat s.log; fail "strict mode did not report $name"; }
    if "$SN" -c -V -M top -o p.sn "$@" > p.log 2>&1; then fail "plain -c accepted $name"; fi
    "$SN" -c -x -V -M top -o x.sn "$@" > x.log 2>&1 || { cat x.log; fail "-c -x rejected $name"; }
    printf '@read -M top x.sn\n@check\n' > t.abc
    "$ABC" -f t.abc > t.log 2>&1 || { cat t.log; fail "abc rejected the SN file for $name"; }
}

check "a hierarchical constant" "hierarchical name" hier.sv
check "a reversed range select" "is reversed" rev.sv
check "a package defined twice" "duplicate definition" pkg1.sv pkg2.sv use.sv

echo "PASS"
