#!/bin/bash
# Status: target not yet established. Raw emission comparison and metadata only.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/r2ib
R=$B/x7/runs/d634ff96a62
for pair in verifier:AspisX1 pool:AspisX2; do
 p=${pair%:*}; ns=${pair#*:}
 python3 -I "$B/x7/bin/fv_emit_bodycmp.py" "$R/$p/aeneas/raw/$ns" "$W/r2i/x7/runs/f75314f3394/$p/aeneas/raw/$ns" > "$B/results/$p-body-diff.tsv"
done
python3 -I "$B/bin/emission_metadata.py" "$R" "$B/results/lean-hashes.json"
mkdir "$B/results/emission-final"
cp -a "$R/gates" "$R/info" "$R/gates.txt" "$R/MANIFEST.json" "$R/steps.tsv" "$R/tools.tsv" "$B/results/emission-final/"
python3 -I "$B/bin/r2i_gate_table.py"
# The post phase needs the Charon compiler cache through constant evaluation.
# Keep any unexpected possible key file rather than deleting it.
if test -z "$(find "$B/x7/target/d634ff96a62" -type f -iname '*keypair*' -print -quit)"; then
 rm -rf "$B/x7/target/d634ff96a62"
fi
