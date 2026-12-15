#!/usr/bin/env bash
# Two libraries define the same module; a config liblist selects one. Libraries come from a library
# map file (-m) or from named file lists (-l name=file.f).
source "$(dirname "$0")/common.sh"
mkdir a b
echo 'module leaf(input x, output y); assign y = ~x; endmodule' > a/leaf.sv
echo 'module leaf(input x, output y); assign y = x; endmodule' > b/leaf.sv
cat > top.sv <<'RTL'
module top(input x, output y);
  leaf u(.x(x), .y(y));
endmodule
config cfg;
  design work.top;
  default liblist libA;
endconfig
RTL
printf 'library libA a/*.sv;\nlibrary libB b/*.sv;\n' > lib.map
echo a/leaf.sv > a.f
echo b/leaf.sv > b.f

check() {
    run_abc "@read $1.sn; @write $1.v"
    grep -q '(~x)' "$1.v" || { cat "$1.v"; echo "liblist did not select libA" >&2; exit 1; }
}
"$SN" -M cfg -m lib.map -o map.sn top.sv > map.log 2>&1 || { cat map.log; exit 1; }
check map
"$SN" -M cfg -l libA=a.f -l libB=b.f -o unit.sn top.sv > unit.log 2>&1 || { cat unit.log; exit 1; }
check unit

# Liberty cells are visible from modules inside a named library.
echo 'module leaf(input x, output y); INV g(.A(x), .Y(y)); endmodule' > a/leaf.sv
"$SN" -M cfg -L "$repo/demo.lib" -l libA=a.f -l libB=b.f -o cell.sn top.sv > cell.log 2>&1 || { cat cell.log; exit 1; }
run_abc "@read cell.sn; @read_lib $repo/demo.lib; @ps; @check"
expect_log 'gate =      1'
echo 'PASS: library maps and units'
