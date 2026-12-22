#!/usr/bin/env bash
# Regression test for procedural locals in the sn-slang frontend.
#
# 1. A bit of a local packed struct is written conditionally and read back.
# 2. A local unpacked array of packed structs is filled field by field.
# 3. A function returns early under a constant condition; the code after the
#    return (here a division by a still-zero local) is unreachable.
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

cat > local_struct_bit.sv <<'SV'
module local_struct_bit (input logic [3:0] a, input logic [2:0] ff, output logic [2:0] y);
  typedef struct packed { logic [1:0] x; logic [1:0] y; } arb_t;
  always_comb begin
    arb_t tmp;
    logic valid;
    tmp = a;
    valid = 0;
    y = 0;
    for (int unsigned m = 0; m < 4; m++)
      if (m < ff) tmp[m] = '0;
    for (int unsigned m = 0; m < 4; m++)
      if (~valid & tmp[m]) begin valid = 1; y = m[2:0]; end
  end
endmodule
SV

cat > local_struct_array.sv <<'SV'
module local_struct_array (input logic [7:0] a, input logic [7:0] b, output logic [15:0] y);
  typedef struct packed { logic [3:0] lo; logic [3:0] hi; } ent_t;
  function automatic logic [15:0] f(input logic [7:0] x, input logic [7:0] z);
    ent_t ent_dat [2];
    logic [15:0] r;
    for (int i = 0; i < 2; i++) begin
      ent_dat[i].lo = x[i*4 +: 4];
      ent_dat[i].hi = z[i*4 +: 4];
    end
    for (int i = 0; i < 2; i++)
      r[i*8 +: 8] = ent_dat[i];
    return r;
  endfunction
  always_comb y = f(a, b);
endmodule
SV

cat > unreachable_after_return.sv <<'SV'
module unreachable_after_return (input logic [7:0] a, output logic [7:0] y);
  function automatic logic [7:0] f(input int ml, input int dl, input logic [7:0] x);
    int dle;
    logic [7:0] r;
    r = '0;
    if (ml > 8 || ml < dl) return r;
    dle = ml < dl ? ml : dl;
    for (int c = 0; c < (ml / dle); c++)
      r[c] = x[c];
    return r;
  endfunction
  always_comb y = f(4, 8, a);
endmodule
SV

cat > elem_field_bit_write.sv <<'SV'
module elem_field_bit_write (input logic [3:0] a, input logic [1:0] m, input logic [3:0] b,
                             output logic [3:0] y, output logic [3:0] z);
  typedef struct packed { logic [3:0] h; logic [3:0] w; } t_out;
  t_out pipe [6:6];
  assign pipe[6].w = b;
  always_comb begin
    pipe[6].h = '0;
    pipe[6].h[m] = a[0];
  end
  assign y = pipe[6].h;
  assign z = pipe[6].w;
endmodule
SV

for top in local_struct_bit local_struct_array unreachable_after_return elem_field_bit_write; do
    "$SN" -o "$top.sn" "$top.sv" > "$top.log" 2>&1 || { cat "$top.log" >&2; fail "$top: sn failed"; }
    [ -s "$top.sn" ] || fail "$top: no output"
    grep -q "sn-slang: .*failed" "$top.log" && fail "$top: frontend reported a failure"
done
echo "PASS"
