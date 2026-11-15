#!/bin/bash
# Stream C lane sc-heapclosure (tool record, nothing proved). Runs INSIDE one fv_slot.sh scope. F3's harness f3_pool_sbf
# (copied unchanged; R2G's scenarios: recorded Aspis initialize/deposit-0/deposit-1/checkpoint, constructed deposits into
# lanes of 3, 254, 255 leaves and the negative, the PIN2 recordings and the two PIN2 settlements re-packed into the
# one-transaction format). The harness runs: its first ELF instrumented, its second ("deployed" slot) and third ("frozen"
# slot) each at a raised limit and at 1,400,000. Here the second is always the reference, the third the variant.
#   rej     reference frozen,       variant rejected (17ac974ab2e)
#   head    reference frozen,       variant head (43f80fd9d67)
#   heaprej reference frozen-heap,  variant rejected-heap
#   heaphead reference frozen-heap, variant head-heap
# Usage: sc_run_f3.sh <label>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; D=$W/sc-heapclosure; B=$D/bin; E=$D/elf
O=$D/runs/$1
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
export ASPIS_SOURCE_REVISION="head 43f80fd9d67 / rejected 17ac974ab2e / frozen 3d700effcab (lane sc-heapclosure)"
IN=$W/f3/inputs/aspis; PIN2=$W/devnet/PIN2_TRANSACTIONS.json; VER=$E/verifier-f3-measure.so
sha256sum $E/*.so $B/* $IN/*.json $PIN2 > $O/inputs.sha256
run() { # name reference variant
  $B/f3_pool_sbf $IN $PIN2 $E/f3-instrumented.so $E/$2.so $E/$3.so $VER $O/$1 > $O/$1.out 2> $O/$1.err; echo "$1 exit $?"
}
run rej frozen rejected
run head frozen head
run heaprej frozen-heap rejected-heap
run heaphead frozen-heap head-heap
python3 -I $B/sc_f3_tables.py variant $O/rej/runs.json rejected $O/variant-rejected.tsv > /dev/null; echo "variant rejected exit $?"
python3 -I $B/sc_f3_tables.py variant $O/head/runs.json head $O/variant-head.tsv > /dev/null; echo "variant head exit $?"
python3 -I $B/sc_f3_tables.py heap $O/heaprej/runs.json $O/heap-rejected.tsv > /dev/null; echo "heap rejected exit $?"
python3 -I $B/sc_f3_tables.py heap $O/heaphead/runs.json $O/heap-head.tsv > /dev/null; echo "heap head exit $?"
echo done
