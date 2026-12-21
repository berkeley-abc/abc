#!/usr/bin/env bash
# Legacy RTL often redeclares an ANSI port as a body variable ("output logic o; ... logic o;").
# The frontend must merge the two declarations instead of rejecting the module.
# Run from the repository root; needs ABC_USE_SLANG=1 binaries.
set -eu
ABC=${ABC:-./abc}
case "$ABC" in /*) ;; *) ABC="$PWD/$ABC" ;; esac
SN=${SN:-$(dirname "$ABC")/sn}
[ -x "$SN" ] || { echo "SKIP: sn frontend is not built (use ABC_USE_SLANG=1)"; exit 0; }
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cd "$TMP"
cat > top.sv <<'EOF'
module top(input logic a, output logic o);
  logic o;
  assign o = a;
endmodule
EOF
"$SN" -V -M top -o top.sn top.sv > sn.log 2>&1 || { cat sn.log; echo "FAIL: sn rejected the redeclared port" >&2; exit 1; }
"$ABC" -c "@read -M top top.sn; @blast; @check" > abc.log 2>&1 || { cat abc.log; exit 1; }
grep -q 'SN design is consistent' abc.log || { cat abc.log; echo "FAIL: design is not consistent" >&2; exit 1; }
echo PASS
