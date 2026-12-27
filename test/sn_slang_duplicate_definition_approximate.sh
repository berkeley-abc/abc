#!/usr/bin/env bash
# Regression test: -c -x accepts a package or module defined identically in several files, but
# rejects differing definitions of the same name in either file order. Strict mode and plain -c
# reject both. The accepted result is compared with a reference using the constant's value.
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

printf 'package p; localparam logic V = 1; endpackage\n' > p1.sv
printf 'package p; localparam logic V = 1; endpackage\n' > p1b.sv
printf 'package p; localparam logic V = 0; endpackage\n' > p0.sv
cat > top.sv <<'SV'
module top (input logic a, output logic y);
  assign y = a & p::V;
endmodule
SV
cat > ref.sv <<'SV'
module top (input logic a, output logic y);
  assign y = a;
endmodule
SV

if "$SN" -V -M top -o s.sn p1.sv p1b.sv top.sv > s.log 2>&1; then fail "strict mode accepted a duplicate package"; fi
if "$SN" -c -V -M top -o c.sn p1.sv p1b.sv top.sv > c.log 2>&1; then fail "plain -c accepted a duplicate package"; fi

"$SN" -c -x -V -M top -o dut.sn p1.sv p1b.sv top.sv > dut.log 2>&1 || { cat dut.log; fail "-c -x rejected identical duplicates"; }
if "$SN" -c -x -V -M top -o d1.sn p1.sv p0.sv top.sv > d1.log 2>&1; then fail "-c -x accepted differing duplicates (order 1)"; fi
grep -q "defined differently" d1.log || { cat d1.log; fail "missing diagnostic (order 1)"; }
if "$SN" -c -x -V -M top -o d2.sn p0.sv p1.sv top.sv > d2.log 2>&1; then fail "-c -x accepted differing duplicates (order 2)"; fi

# The same module text with a different compilation-unit context must not be treated as identical.
printf 'localparam bit EN = 0;\nmodule leaf(input logic a, output logic y); assign y = a & EN; endmodule\n' > ctx0.sv
printf 'localparam bit EN = 1;\nmodule leaf(input logic a, output logic y); assign y = a & EN; endmodule\n' > ctx1.sv
printf 'module top(input logic a, output logic y); leaf u(.a(a), .y(y)); endmodule\n' > ctxtop.sv
cp ctx0.sv copy.sv
"$SN" -c -x -V -M top -o ok.sn ctx0.sv copy.sv ctxtop.sv > ok.log 2>&1 || { cat ok.log; fail "identical modules"; }
if "$SN" -c -x -V -M top -o c1.sn ctx0.sv ctx1.sv ctxtop.sv > c1.log 2>&1; then fail "-c -x accepted a different context (order 1)"; fi
if "$SN" -c -x -V -M top -o c2.sn ctx1.sv ctx0.sv ctxtop.sv > c2.log 2>&1; then fail "-c -x accepted a different context (order 2)"; fi

# SN uses synthesis comments even though Slang's syntax comparison ignores them.
check_conflict() {
    if "$SN" -c -x -V -M top -o dup.sn "$1" "$2" ctxtop.sv > dup.log 2>&1; then
        fail "accepted differing directives in $1 and $2"
    fi
    grep -q 'defined differently' dup.log || { cat dup.log; fail "missing duplicate diagnostic"; }
}
cat > full.sv <<'SV'
module leaf(input logic a, output logic y);
  always @* case (a) // synopsys full_case
    1'b1: y = 1;
  endcase
endmodule
SV
sed 's@ // synopsys full_case@@' full.sv > plain.sv
{ echo '// translate_off'; cat plain.sv; } > off.sv
for file in full.sv off.sv; do
    check_conflict "$file" plain.sv
    check_conflict plain.sv "$file"
done

# A function outside the module is lowered with it, so its directive comments count too.
cat > unitfull.sv <<'SV'
function automatic logic f(input logic a);
  f = 1'b0;
  case (a) // synopsys full_case
    1'b1: f = 1'b1;
  endcase
endfunction
module leaf(input logic a, output logic y); assign y = f(a); endmodule
SV
sed 's@ // synopsys full_case@@' unitfull.sv > unitplain.sv
check_conflict unitfull.sv unitplain.sv
check_conflict unitplain.sv unitfull.sv

# The same comment on another case statement is a different design.
cat > first.sv <<'SV'
module leaf(input logic a, output logic y);
  logic t;
  always @* case (a) // synopsys full_case
    1'b1: t = 1;
  endcase
  always @* case (a)
    1'b1: y = t;
  endcase
endmodule
SV
sed -e 's@ // synopsys full_case@@' -e '6s@case (a)@case (a) // synopsys full_case@' first.sv > second.sv
check_conflict first.sv second.sv
check_conflict second.sv first.sv

# The same relative file name can refer to different ROM contents.
mkdir left right
cat > left/rom.sv <<'SV'
module leaf(input logic a, output logic y);
  reg mem [0:1];
  initial $readmemh("rom.hex", mem);
  assign y = mem[a];
endmodule
SV
cp left/rom.sv right/rom.sv
printf '0 1\n' > left/rom.hex
printf '1 0\n' > right/rom.hex
check_conflict left/rom.sv right/rom.sv
check_conflict right/rom.sv left/rom.sv

# Do not announce a rejected duplicate when the user suppressed the diagnostic.
printf '`pragma diagnostic ignore="-Wduplicate-definition"\nmodule leaf(input a, output y); assign y = !a; endmodule\n' > waived.sv
"$SN" -c -x -V -M top -o waived.sn plain.sv waived.sv ctxtop.sv > waived.log 2>&1 || { cat waived.log; fail "ignored duplicate"; }
if grep -q 'duplicate cannot be accepted' waived.log; then fail "misleading duplicate diagnostic"; fi

# Conflicting definitions in one library list are still an error; the same name in another library is not.
printf 'package q; localparam logic V = 1; endpackage\n' > l1.sv
printf 'package q; localparam logic V = 0; endpackage\n' > l0.sv
printf '%s\n%s\n' "$PWD/l1.sv" "$PWD/l0.sv" > lib_a.f
printf '%s\n%s\n' "$PWD/l0.sv" "$PWD/l1.sv" > lib_b.f
printf 'module top(input logic a, output logic y); assign y = a; endmodule\n' > libtop.sv
if "$SN" -c -x -V -M top -o la.sn -l w=lib_a.f libtop.sv > la.log 2>&1; then fail "-c -x accepted conflicting library definitions (order 1)"; fi
if "$SN" -c -x -V -M top -o lb.sn -l w=lib_b.f libtop.sv > lb.log 2>&1; then fail "-c -x accepted conflicting library definitions (order 2)"; fi

# A package and a module may share a name.
printf 'package same; localparam logic V = 1; endpackage\nmodule same(input logic a, output logic y); assign y = a; endmodule\n' > pm.sv
printf 'module top(input logic a, output logic y); same u(.a(a), .y(y)); endmodule\n' > pmtop.sv
"$SN" -c -x -V -M top -o pm.sn pm.sv pmtop.sv > pm.log 2>&1 || { cat pm.log; fail "-c -x rejected a package named like a module"; }

# The same tokens can have different meanings under inherited compiler directives.
for scale in 1ns 1ps; do
    printf '`timescale %s/%s\nmodule unused_%s; endmodule\n' "$scale" "$scale" "$scale" > "$scale.sv"
    echo 'module leaf(input a, output y); assign y = (1ns == 1) ? a : !a; endmodule' >> "$scale.sv"
done
if "$SN" -c -x -V -M top -o ts.sn 1ns.sv 1ps.sv ctxtop.sv > ts.log 2>&1; then fail "accepted different time scales"; fi
grep -q 'duplicate definition' ts.log || { cat ts.log; fail "missing time scale conflict"; }

# Do not suppress unrelated duplicate diagnostics inside a module.
cat > nested.sv <<'SV'
module top(input a, output y);
  module leaf(input a, output y); assign y = a; endmodule
  module leaf(input a, output y); assign y = !a; endmodule
  leaf u(.a(a), .y(y));
endmodule
SV
if "$SN" -c -x -V -M top -o n.sn nested.sv > n.log 2>&1; then fail "accepted conflicting nested definitions"; fi
grep -q 'duplicate definition' n.log || { cat n.log; fail "missing nested conflict"; }

"$SN" -V -M top -o ref.sn ref.sv > ref.log 2>&1 || { cat ref.log; fail "sn failed on ref.sv"; }
cat > cec.abc <<'ABCSCRIPT'
@read -M top dut.sn
@blast -f
&w dut.aig
@read -M top ref.sn
@blast -f
&w ref.aig
&r dut.aig
&cec ref.aig
ABCSCRIPT
"$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed on the equivalence check"; }
grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "result differs from the reference"; }
echo "PASS"
