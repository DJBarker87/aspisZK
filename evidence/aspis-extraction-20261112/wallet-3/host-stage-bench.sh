#!/usr/bin/env bash
# Status: target not yet established. Expected work: disk copy, no proof.
# Preserve identical WALLET-2 semantic inputs and its completed nonce history.
# Predecessor remains read-only; the copied offline device is never concurrent.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-3"
PREV="$HOME/project-offloads/future-version-20261111/wallet-2"
df -h "$HOME"
mkdir -m 700 "$W/size-14"
cp -a "$PREV/local-15/private" "$W/size-14/private"
cp -a "$PREV/local-15/ledger" "$W/size-14/ledger"
mkdir "$W/size-14/public"
# Explicit first enrolment of the copied complete nonce history; fail if present.
python3 - "$W/size-14/private/device-anchor" <<'PY'
import os,sys,pathlib
p=pathlib.Path(sys.argv[1]);f=os.open(p,os.O_WRONLY|os.O_CREAT|os.O_EXCL,0o600)
os.fsync(f);os.close(f);d=os.open(p.parent,os.O_RDONLY);os.fsync(d);os.close(d)
PY
