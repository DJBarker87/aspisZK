#!/bin/bash
# Status: target not yet established. Existing signature check, planted first.
set -eu
W=$HOME/project-offloads/future-version-20261111;D=$W/f2-r3a
RAW=$W/pool-r3a/x7/runs/4d5140e0925/pool/aeneas/raw/AspisX2
python3 -I "$D/bin/signatures.py" "$D/r2i-interfaces" "$RAW" > "$D/signature-diff.txt"
mkdir -p "$D/signature-plant"
cp "$D/pkg/AspisX2/"*External.lean "$D/signature-plant/"
sed 's/^def account_write.invoke_for_return_data_v1/def PLANTED_invoke_for_return_data_v1/' "$D/pkg/AspisX2/FunsExternal.lean" > "$D/signature-plant/FunsExternal.lean"
set +e
python3 -I "$W/f2/bin/f2_sigcheck.py" "$RAW" "$D/signature-plant" > "$D/signature-plant.txt"
rc=$?
set -e
[ "$rc" = 1 ]
python3 -I "$W/f2/bin/f2_sigcheck.py" "$RAW" "$D/pkg/AspisX2" > "$D/sigcheck.txt"
diff -r "$W/f2/r2i/pkg" "$D/pkg" > "$D/package-diff.txt"
sha256sum "$RAW/"*.lean "$W/out/LEAD-pin-25693841f3e-pool-1/artifacts/aspis_pool.so" "$D/bin/"* > "$D/artifact-inputs.sha256"
