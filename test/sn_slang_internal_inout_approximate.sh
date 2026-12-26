#!/usr/bin/env bash
# Regression test: internal inout nets require -c -x. The first inout driver wins and
# readers see it unless it is their own drive. Indirect cycles use ordinary loop objects.
# This can differ from the RTL when the first driver releases the net.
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

cat > dut.sv <<'SV'
module tie (inout wire t);
  assign t = 1'b1;
endmodule
module child (inout wire pad, input wire d, input wire en, output wire q);
  assign pad = en ? d : 1'bz;
  assign q = pad;
endmodule
module top (input wire d, input wire en, output wire q);
  tri n;
  tie ut (.t(n));
  child u (.pad(n), .d(d), .en(en), .q(q));
endmodule
SV

if "$SN" -V -M top -o strict.sn dut.sv > strict.log 2>&1; then fail "strict mode accepted an internal inout net"; fi
if "$SN" -c -V -M top -o plain.sn dut.sv > plain.log 2>&1; then fail "plain -c accepted an internal inout net"; fi
"$SN" -c -x -M top -o dut.sn dut.sv > legacy.log 2>&1 || { cat legacy.log; fail "legacy mode failed"; }
grep -q "approximating inout pin" legacy.log || { cat legacy.log; fail "missing inout approximation warning"; }
grep -q "approximating shared pad net" legacy.log || { cat legacy.log; fail "missing shared net warning"; }
if grep -q "reads zero" legacy.log; then fail "warned about an unread tie input"; fi
printf '%s\n' '@read -M top dut.sn' '@check' > chk.abc
"$ABC" -f chk.abc > chk.log 2>&1 || { cat chk.log; fail "abc rejected the SN file"; }
grep -q 'design is consistent' chk.log || { cat chk.log; fail "inconsistent SN design"; }

# Neither a tri declaration nor a single pad licenses dropping an ordinary output.
cat > outputs.sv <<'SV'
module drive(input wire i, output wire o);
  assign o = i;
endmodule
module top(input wire a, b, output wire y);
  tri n;
  drive u(a, n);
  drive v(b, n);
  assign y = n;
endmodule
SV
sed 's/drive v(b, n);/pad v(b, n);/' outputs.sv > mixed.sv
cat >> mixed.sv <<'SV'
module pad(input wire i, inout wire o);
  assign o = i;
endmodule
SV
for f in outputs mixed; do
    if "$SN" -c -x -V -M top -o "$f.sn" "$f.sv" > "$f.log" 2>&1; then
        fail "accepted ordinary drivers on $f"
    fi
    grep -q 'multiple active drivers' "$f.log" || { cat "$f.log"; fail "wrong diagnostic for $f"; }
done
# An ordinary output beside a pad is a conflict even when only the pad reads the net.
cat > unread.sv <<'SV'
module drive(input wire i, output wire o);
  assign o = i;
endmodule
module bidi(inout wire pad, input wire d, input wire en, output wire q);
  assign pad = en ? d : 1'bz;
  assign q = pad;
endmodule
module top(input wire a, d, en, output wire q);
  tri n;
  drive v(a, n);
  bidi u(n, d, en, q);
endmodule
SV
if "$SN" -c -x -V -M top -o unread.sn unread.sv > unread.log 2>&1; then fail "accepted an ordinary driver beside a pad"; fi
grep -q 'multiple active drivers' unread.log || { cat unread.log; fail "wrong diagnostic for unread"; }

# The second pad on a net reads what the first one drives.
cat > reader.sv <<'SV'
module bidi(inout wire pad, input wire d, input wire en, output wire q);
  assign pad = en ? d : 1'bz;
  assign q = pad;
endmodule
module top(input wire d1, en1, d2, output wire q1, q2);
  tri n;
  bidi u1(n, d1, en1, q1);
  bidi u2(n, d2, 1'b0, q2);
endmodule
SV
cat > reader_ref.sv <<'SV'
module top(input wire d1, en1, d2, output wire q1, q2);
  assign q1 = 1'b0;
  assign q2 = d1 & en1;
endmodule
SV
cat > dut_ref.sv <<'SV'
module top(input wire d, en, output wire q);
  assign q = 1'b1;
endmodule
SV
sed 's/tri n;/wire n;/' reader.sv > wire.sv
sed '/tri n;/d' reader.sv > implicit.sv
for f in wire implicit; do
    if "$SN" -c -V -M top -o plain.sn "$f.sv" > plain.log 2>&1; then fail "plain -c approximated $f"; fi
done
check_read() {
    local f=$1 ref=$2
    "$SN" -c -x -V -M top -o test.sn "$f.sv" > test.log 2>&1 || { cat test.log; fail "rejected $f"; }
    grep -q 'approximating shared pad net' test.log || { cat test.log; fail "missing shared net warning for $f"; }
    "$SN" -V -M top -o ref.sn "$ref.sv" > ref.log 2>&1 || { cat ref.log; fail "reference"; }
    printf '@read -M top test.sn\n@blast -f\n&w a.aig\n@read -M top ref.sn\n@blast -f\n&w b.aig\n&r a.aig\n&cec b.aig\n' > cec.abc
    "$ABC" -f cec.abc > cec.log 2>&1 || { cat cec.log; fail "abc failed on $f"; }
    grep -q 'Networks are equivalent' cec.log || { cat cec.log; fail "wrong pad read on $f"; }
}
check_read dut dut_ref
for f in reader wire implicit; do
    check_read "$f" reader_ref
done
# A pad keeps reading its net when its instance also feeds the driving instance.
# That cycle among instances is cut exactly as for an ordinary input in the same place.
cat > back.sv <<'SV'
module drv(inout wire pad, input wire d, input wire en, input wire k, output wire z);
  assign pad = en ? d : 1'bz;
  assign z = k;
endmodule
module rcv(inout wire pad, input wire d, input wire en, input wire x, output wire q, output wire r);
  assign pad = en ? d : 1'bz;
  assign q = pad;
  assign r = ~x;
endmodule
module top(input wire d, en, x, output wire q, z);
  wire n, r;
  drv a(.pad(n), .d(d), .en(en), .k(r), .z(z));
  rcv b(.pad(n), .d(1'b0), .en(1'b0), .x(x), .q(q), .r(r));
endmodule
SV
cat > back_ref.sv <<'SV'
module drv(output wire pad, input wire d, input wire en, input wire k, output wire z);
  assign pad = en & d;
  assign z = k;
endmodule
module rcv(input wire pad, input wire x, output wire q, output wire r);
  assign q = pad;
  assign r = ~x;
endmodule
module top(input wire d, en, x, output wire q, z);
  wire n, r;
  drv a(.pad(n), .d(d), .en(en), .k(r), .z(z));
  rcv b(.pad(n), .x(x), .q(q), .r(r));
endmodule
SV
check_read back back_ref

# A registered acknowledge must not force the receiver's data input to zero.
cat > bus.sv <<'SV'
module sender(input wire clk, input wire [3:0] din, input wire ack, output reg we, inout wire [3:0] data);
  always @(posedge clk) we <= ~ack;
  assign data = we ? din : 4'bz;
endmodule
module receiver(input wire clk, we, inout wire [3:0] data, output reg ack, output reg [3:0] store);
  always @(posedge clk) begin ack <= we; if (we) store <= data; end
  assign data = 4'bz;
endmodule
module top(input wire clk, input wire [3:0] din, output wire [3:0] store);
  wire [3:0] data;
  wire we, ack;
  sender m(clk, din, ack, we, data);
  receiver s(clk, we, data, ack, store);
endmodule
SV
sed -e '/^module sender/s/inout/output/' -e '/^module receiver/s/inout/input/' \
    -e "/assign data = 4'bz;/d" -e "s/din : 4'bz/din : 4'b0/" bus.sv > bus_ref.sv
check_read bus bus_ref

# A real cycle through the reading instance is cut the same way and stays consistent.
sed 's/u1(n, d1,/u1(n, q2,/' reader.sv > feedback.sv
"$SN" -c -x -V -M top -o feedback.sn feedback.sv > feedback.log 2>&1 || { cat feedback.log; fail "feedback"; }
"$ABC" -q '@read -M top feedback.sn; @check; @ps -a' > feedback.log 2>&1 || { cat feedback.log; fail "feedback read"; }
grep -q 'design is consistent' feedback.log || { cat feedback.log; fail "feedback check"; }
grep -Eq 'loop = +1([^0-9]|$)' feedback.log || { cat feedback.log; fail "missing loop object"; }
for kind in tri0 tri1 wand wor; do
    sed "s/tri n;/$kind n;/" reader.sv > special.sv
    if "$SN" -c -x -V -M top -o special.sn special.sv > special.log 2>&1; then fail "approximated $kind"; fi
done
echo "PASS"
