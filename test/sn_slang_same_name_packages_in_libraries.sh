#!/usr/bin/env bash
# Regression test: two libraries may define a package of the same name (different versions of one
# IP). A package reference must resolve to the package of the referencing library, not to whichever
# definition was registered first. Checked by equivalence against a flat reference.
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

cat > a.sv <<'SV'
package vp;
  localparam int K = 1;
  typedef struct packed { logic [3:0] f; } st_t;
endpackage
module ma (input logic [3:0] x, output logic [3:0] y);
  import vp::*;
  st_t s;
  assign s.f = x;
  assign y = s.f + K[3:0];
endmodule
SV
cat > b.sv <<'SV'
package vp;
  localparam int K = 2;
  typedef struct packed { logic [3:0] f; logic [3:0] g; } st_t;
endpackage
module mb (input logic [3:0] x, output logic [3:0] y);
  import vp::*;
  st_t s;
  assign s = {x, x};
  assign y = s.g + vp::K[3:0];
endmodule
SV
cat > top.sv <<'SV'
module top (input logic [3:0] x, output logic [3:0] ya, yb);
  ma ua (.x(x), .y(ya));
  mb ub (.x(x), .y(yb));
endmodule
SV
cat > cfg.sv <<'SV'
config cfg;
  design work.top;
  default liblist work liba libb;
endconfig
SV
cat > ref.sv <<'SV'
module top (input logic [3:0] x, output logic [3:0] ya, yb);
  assign ya = x + 4'd1;
  assign yb = x + 4'd2;
endmodule
SV
echo a.sv > a.f; echo b.sv > b.f; echo top.sv > t.f

"$SN" -V -c -M cfg -l liba=a.f -l libb=b.f -l work=t.f -o dut.sn cfg.sv > sn.log 2>&1 || { cat sn.log; fail "sn failed"; }
"$SN" -V -M top -o ref.sn ref.sv > ref.log 2>&1 || { cat ref.log; fail "reference import failed"; }
printf '%s\n' '@read -M top dut.sn' '@blast -f' '&w dut.aig' '@read -M top ref.sn' '@blast -f' '&w ref.aig' \
    '&r dut.aig' '&cec ref.aig' > cec.abc
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed"; }
grep -q "Networks are equivalent" cec.log || { cat cec.log; fail "libraries resolved the wrong package"; }
echo "PASS"
