#!/usr/bin/env bash
set -eu
ABC=${ABC:-./abc}
case "$ABC" in /*) ;; *) ABC="$PWD/$ABC" ;; esac
SN=${SN:-$(dirname "$ABC")/sn}
if [ ! -x "$SN" ]; then
    echo "SKIP: sn frontend is not built (use ABC_USE_SLANG=1)"
    exit 0
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"

cat > dut.sv <<'SV'
typedef struct { logic [3:0] data; logic hold; } entry_t;
module top(input logic [1:0] i, input logic x, h, input logic [3:0] d, output logic [4:0] y);
  entry_t e [2];
  always_comb begin
    e[0].data = d;
    e[0].data[i] = x;
  end
  always_comb e[0].hold = h;
  assign y = {e[0].data, e[0].hold};
endmodule
SV
cat > ref.sv <<'SV'
module top(input logic [1:0] i, input logic x, h, input logic [3:0] d, output logic [4:0] y);
  wire [3:0] mask = 4'b1 << i;
  assign y = {(d & ~mask) | ({4{x}} & mask), h};
endmodule
SV
sed 's/typedef struct {/typedef struct packed {/' dut.sv > packed.sv
for design in dut packed ref; do
    "$SN" -V -M top -o "$design.sn" "$design.sv"
    printf '@read -M top %s.sn\n@blast -f\n&w %s.aig\n' "$design" "$design" >> check.abc
done
printf '&r dut.aig\n&cec ref.aig\n&r packed.aig\n&cec ref.aig\n' >> check.abc
"$ABC" -f check.abc > check.log 2>&1 || { cat check.log; exit 1; }
test "$(grep -c 'Networks are equivalent' check.log)" = 2 || { cat check.log; exit 1; }

# A second process writing the same field or the entire word is not disjoint.
for kind in dut packed; do
    for field in '.data' ''; do
        sed -e 's/module top(/module top(input entry_t other, /' \
            -e "s/always_comb e\[0\].hold = h;/always @* e[0]$field = other$field;/" \
            -e 's/always_comb/always @*/' "$kind.sv" > overlap.sv
        if "$SN" -a -V -M top -o overlap.sn overlap.sv > overlap.log 2>&1; then
            echo "accepted an overlapping writer for $kind e[0]$field" >&2
            exit 1
        fi
        grep -Eq 'multiple drivers|drivers overlap' overlap.log || { cat overlap.log; exit 1; }
    done
done

# Another process may reach the same word through a select that is collected as the whole word.
# That is legal RTL and was imported before; it must not be reported as a conflict.
cat > twoproc.sv <<'SV'
typedef struct packed { logic [1:0][1:0] m; logic [3:0] lo; } pair_t;
module top(input logic d, e, input logic [1:0] i, j, input logic [3:0] a, b, output logic [15:0] y);
  pair_t v [1:0];
  always_comb begin v[1].lo = a; v[1].lo[i] = d; end
  always_comb begin v[1].m = b; v[1].m[j] = e; end
  always_comb v[0] = '0;
  assign y = {v[1], v[0]};
endmodule
SV
sed -e 's/struct packed/struct/' -e "s/v\[0\] = '0/v[0] = '{default:'0}/" \
    -e 's/{v\[1\], v\[0\]}/{v[1].m, v[1].lo, v[0].m, v[0].lo}/' twoproc.sv > twounpacked.sv
cat > two_ref.sv <<'SV'
module top(input logic d, e, input logic [1:0] i, j, input logic [3:0] a, b, output logic [15:0] y);
  logic [3:0] lo, m;
  always_comb begin lo = a; lo[i] = d; end
  always_comb begin
    m = b;
    if (j == 0) m[1:0] = {1'b0, e};
    if (j == 1) m[3:2] = {1'b0, e};
  end
  assign y = {m, lo, 8'b0};
endmodule
SV
for design in twoproc twounpacked two_ref; do
    "$SN" -V -M top -o "$design.sn" "$design.sv"
    printf '@read -M top %s.sn\n@check\n' "$design" >> two.abc
done
# @cec reconnects the internal whole-word LOOP rather than comparing extra cut ports.
printf '@cec two_ref.sn twoproc.sn\n@cec two_ref.sn twounpacked.sn\n' >> two.abc
"$ABC" -f two.abc > two.log 2>&1 || { cat two.log; exit 1; }
test "$(grep -c 'design is consistent' two.log)" = 3 || { cat two.log; exit 1; }
test "$(grep -c 'Networks are equivalent' two.log)" = 2 || { cat two.log; exit 1; }

# Keeping the word whole must not hide a second process writing the same field.
for design in twoproc twounpacked; do
    sed -e 's/always_comb/always @*/g' \
        -e 's/begin v\[1\].m = b; v\[1\].m\[j\] = e; end/v[1].lo[j+:2] = b[1:0];/' "$design.sv" > alias.sv
    if "$SN" -V -M top -o alias.sn alias.sv > alias.log 2>&1; then
        echo "accepted overlapping bit and part selects in $design" >&2
        exit 1
    fi
    grep -q 'multiple drivers' alias.log || { cat alias.log; exit 1; }
done

# An index of one bit cannot reach bits 2 and 3 of the field, so another process may drive them.
cat > reach.sv <<'SV'
typedef struct packed { logic [3:0] hi; logic [3:0] lo; } half_t;
module top(input logic d, i, input logic [1:0] a, b, input logic [3:0] c, output logic [7:0] y);
  half_t v [1:0];
  always @* begin v[1].lo[1:0] = a; v[1].lo[i] = d; end
  always @* v[1].lo[3:2] = b;
  always_comb v[1].hi = c;
  always_comb v[0] = '0;
  assign y = v[1];
endmodule
SV
cat > reach_ref.sv <<'SV'
module top(input logic d, i, input logic [1:0] a, b, input logic [3:0] c, output logic [7:0] y);
  logic [1:0] lo;
  always_comb begin lo = a; lo[i] = d; end
  assign y = {c, b, lo};
endmodule
SV
for design in reach reach_ref; do
    "$SN" -V -M top -o "$design.sn" "$design.sv" > "$design.log" 2>&1 || { cat "$design.log"; echo "sn failed on $design.sv" >&2; exit 1; }
done
printf '@read -M top reach.sn\n@blast -f\n&w reach.aig\n@read -M top reach_ref.sn\n@blast -f\n&w reach_ref.aig\n&r reach.aig\n&cec reach_ref.aig\n' > reach.abc
"$ABC" -f reach.abc > reach_cec.log 2>&1 || { cat reach_cec.log; exit 1; }
grep -q 'Networks are equivalent' reach_cec.log || { cat reach_cec.log; exit 1; }

# The type of an index is only an upper bound of its values. Here the index never exceeds 1, so the other
# process legally drives lo[3:2]. The design was imported before and must stay imported, with a warning.
cat > limited.sv <<'SV'
typedef struct packed { logic [3:0] hi; logic [3:0] lo; } half_t;
module top(input logic d, i, input logic [1:0] a, b, input logic [3:0] c, output logic [7:0] y);
  half_t v [1:0];
  always_comb begin v[1].lo[1:0] = a; v[1].lo[{1'b0, i}] = d; end
  always_comb v[1].lo[3:2] = b;
  always_comb v[1].hi = c;
  always_comb v[0] = '0;
  assign y = v[1];
endmodule
SV
"$SN" -V -M top -o limited.sn limited.sv > limited.log 2>&1 ||
    { cat limited.log; echo "rejected an index that cannot reach the other process's bits" >&2; exit 1; }
grep -q 'warning: a variable index' limited.log || { cat limited.log; echo "missing warning" >&2; exit 1; }
printf '@read -M top limited.sn\n@check\n' > limited.abc
"$ABC" -f limited.abc > limited_check.log 2>&1 || { cat limited_check.log; exit 1; }
grep -q 'design is consistent' limited_check.log || { cat limited_check.log; exit 1; }
# When every bit the index can reach is fixed by another process, the conflict is certain.
sed 's/always_comb v\[1\].lo\[3:2\] = b;/always_comb v[1].lo = {b, b};/; s/v\[1\].lo\[1:0\] = a; //' limited.sv > certain.sv
if "$SN" -V -M top -o certain.sn certain.sv > certain.log 2>&1; then
    echo "accepted a variable bit write into a field that another process drives completely" >&2
    exit 1
fi
grep -q 'multiple drivers' certain.log || { cat certain.log; exit 1; }

# At j=3 the low bit of the write is still in range. Clip to m, not the whole struct.
sed -e 's/\[1:0\]\[1:0\] m/[3:0] m/' -e 's/\.m\[j\] = e/.m[j+:2] = {d,e}/' twoproc.sv > clip.sv
sed -e "s/if (j == 0).*/m = (b \& ~(4'b0011 << j)) | ({2'b0,d,e} << j);/" \
    -e '/if (j == 1)/d' two_ref.sv > clip_ref.sv
for design in clip clip_ref; do
    "$SN" -V -M top -o "$design.sn" "$design.sv"
done
printf '@cec clip_ref.sn clip.sn\n' > clip.abc
"$ABC" -f clip.abc > clip.log 2>&1 || { cat clip.log; exit 1; }
grep -q 'Networks are equivalent' clip.log || { cat clip.log; exit 1; }

# A dynamic bit write must not obscure a fixed driver in the same process.
sed -e 's/always_comb/always @*/g' -e 's/\.m = b;/.m = b; v[1].lo[0] = e;/' clip.sv > fixed.sv
if "$SN" -V -M top -o fixed.sn fixed.sv > fixed.log 2>&1; then
    echo "accepted a second driver for a fixed bit" >&2
    exit 1
fi
grep -Eq 'multiple drivers|drivers overlap' fixed.log || { cat fixed.log; exit 1; }
echo PASS
