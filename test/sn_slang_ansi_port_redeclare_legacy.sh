#!/usr/bin/env bash
# Regression test: an ANSI port redeclared as a body variable ("output logic [3:0] y; ... logic [3:0] y;")
# is rejected by default and accepted in legacy mode (-c) when both declarations agree. A redeclaration
# with a different width or signedness is still rejected in legacy mode.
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

cat > ok.sv <<'EOT'
module top (input logic [3:0] a, output logic [3:0] y);
  logic [3:0] y;
  assign y = ~a;
endmodule
EOT
cat > width.sv <<'EOT'
module top (input logic [3:0] a, output logic [3:0] y);
  logic [7:0] y;
  assign y = {2{a}};
endmodule
EOT
cat > sign.sv <<'EOT'
module top (input logic [3:0] a, output logic signed [3:0] y);
  logic [3:0] y;
  assign y = ~a;
endmodule
EOT

cat > inherited.sv <<'EOT'
module top (input logic [3:0] a, output logic [3:0] t, y);
  logic [6:0] y;
  assign t = a;
  assign y = a;
endmodule
EOT
cat > unpacked.sv <<'EOT'
module top (input logic [3:0] a, output logic [3:0] y [1:0]);
  logic [7:0] y [1:0];
  assign y[0] = a;
  assign y[1] = ~a;
endmodule
EOT
cat > shadow.sv <<'EOT'
typedef logic [3:0] T;
module top (input logic [7:0] a, output T y);
  typedef logic [7:0] T;
  T y;
  assign y = a;
endmodule
EOT
sed 's/logic \[6:0\] y;/logic [3:0] y;/' inherited.sv > inherited_ok.sv
sed 's/logic \[7:0\] y/logic [3:0] y/' unpacked.sv > unpacked_ok.sv
sed 's/logic \[6:0\] y;/logic [0:3] y;/' inherited.sv > reversed.sv
sed 's/logic \[7:0\] y \[1:0\]/logic [3:0] y [0:1]/' unpacked.sv > shape.sv

if "$SN" -V -M top -o strict.sn ok.sv > strict.log 2>&1; then fail "strict mode accepted a redeclared port"; fi
grep -q 'redefinition of' strict.log || { cat strict.log; fail "strict mode did not report the redefinition"; }
"$SN" -c -V -M top -o ok.sn ok.sv > ok.log 2>&1 || { cat ok.log; fail "-c rejected a compatible redeclaration"; }
for f in inherited_ok unpacked_ok; do
    "$SN" -c -V -M top -o "$f.sn" "$f.sv" > "$f.log" 2>&1 || { cat "$f.log"; fail "rejected $f"; }
done
for f in width sign inherited unpacked reversed shape shadow; do
    if "$SN" -c -V -M top -o $f.sn $f.sv > $f.log 2>&1; then fail "-c accepted a $f mismatch"; fi
    grep -q 'redeclared in the body of' $f.log || { cat $f.log; fail "missing $f mismatch error"; }
done

printf '@read -M top ok.sn\n@blast -f\n&ps\n' > t.abc
"$ABC" -f t.abc > t.log 2>&1 || { cat t.log; fail "legacy design did not read"; }
grep -Eq 'i/o = +4/ +4' t.log || { cat t.log; fail "unexpected port widths"; }

echo "PASS"
