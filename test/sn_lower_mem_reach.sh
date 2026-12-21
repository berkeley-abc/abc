#!/usr/bin/env bash
# Regression test for @lower_mem expanding words no port address can reach.
#
# A RAM may be declared much deeper than its address ports can index, for
# instance a default-sized array behind a 4-bit address. Only the words an
# address can select are observable, but @lower_mem used to create one
# register and one read-mux term per declared word, so a large declaration
# produced millions of unreachable flops. The lowered design must now hold
# only the reachable words and stay equivalent to the same RAM declared with
# exactly that depth.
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

# Single RAM with a narrow address behind a large declared depth.
cat > narrow.sv <<'EOF'
module top #(parameter DEPTH = 4096) (
  input  logic       clk, we,
  input  logic [3:0] addr,
  input  logic [7:0] din,
  output logic [7:0] dout);
  logic [7:0] mem [DEPTH-1:0];
  always_ff @(posedge clk) begin
    if (we) mem[addr] <= din;
    dout <= mem[addr];
  end
endmodule
EOF
sed 's/DEPTH = 4096/DEPTH = 16/' narrow.sv > narrow_ref.sv

# Ports of different widths and a constant write: the reach is the maximum.
cat > mixed.sv <<'EOF'
module top #(parameter DEPTH = 1024) (
  input  logic       clk, we, wc,
  input  logic [2:0] waddr,
  input  logic [1:0] raddr,
  input  logic [7:0] din,
  output logic [7:0] dout);
  logic [7:0] mem [DEPTH-1:0];
  always_ff @(posedge clk) begin
    if (we) mem[waddr] <= din;
    if (wc) mem[2] <= ~din;
  end
  assign dout = mem[raddr];
endmodule
EOF
sed 's/DEPTH = 1024/DEPTH = 8/' mixed.sv > mixed_ref.sv

lower() {  # <name> <flag>
    "$SN" -V -M top -o "$1.sn" "$1.sv" > "$1.sn.log" 2>&1 || { cat "$1.sn.log"; fail "sn failed on $1.sv"; }
    printf '@read -M top %s.sn\n@lower_mem -a -c %s\n' "$1" "$2" > "$1.abc"
    "$ABC" -f "$1.abc" > "$1.log" 2>&1 || { cat "$1.log"; fail "abc failed on $1"; }
}

lower narrow -n
grep -Eq 'mem: 16 x 8 = 128 storage bits' narrow.log ||
    { cat narrow.log; fail "narrow: expected 16 reachable words"; }
lower mixed -n
grep -Eq 'mem: 8 x 8 = 64 storage bits' mixed.log ||
    { cat mixed.log; fail "mixed: expected 8 reachable words"; }

for d in narrow mixed; do
    for v in $d ${d}_ref; do
        "$SN" -V -M top -o "$v.sn" "$v.sv" > "$v.sn.log" 2>&1 || { cat "$v.sn.log"; fail "sn failed on $v.sv"; }
    done
    cat > "$d.cec.abc" <<EOF
@read -M top $d.sn
@lower_mem -a -c
@blast -f
&w $d.aig
@read -M top ${d}_ref.sn
@lower_mem -a -c
@blast -f
&w ${d}_ref.aig
&r $d.aig
&cec ${d}_ref.aig
EOF
    "$ABC" -f "$d.cec.abc" > "$d.cec.log" 2>&1 || { cat "$d.cec.log"; fail "abc failed on $d equivalence"; }
    grep -q 'Networks are equivalent' "$d.cec.log" ||
        { cat "$d.cec.log"; fail "$d: lowered RAM differs from the exact-depth RAM"; }
done

echo "PASS"
