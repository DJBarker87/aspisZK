#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/x20
"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean" --version > "$D/lean-version.txt"
python3 "$D/scripts/gates.py" diff > "$D/g-diff.txt"
python3 "$D/scripts/elab_gate_native.py" > "$D/g-elab.txt"
python3 "$D/scripts/joint_gate.py" > "$D/g-joint.txt"
python3 "$D/scripts/raw_gate.py" > "$D/g-raw.txt"
python3 "$D/scripts/rename_summary.py" > "$D/rename-summary.txt"
python3 "$D/scripts/sites.py" > "$D/g-sites.txt"
awk '$2 !~ /\/x20\//' "$D/inputs-before.sha256" > "$D/initial-shared-inputs.sha256"
sha256sum -c "$D/initial-shared-inputs.sha256" > "$D/initial-shared-inputs-check.txt"
python3 "$D/scripts/inputs.py"
python3 "$D/scripts/summarize.py"
# Recheck shared input bytes; scripts are recorded separately because gate drivers evolved.
awk '$2 !~ /\/x20\//' "$D/inputs.sha256" > "$D/shared-inputs.sha256"
sha256sum -c "$D/shared-inputs.sha256" > "$D/shared-inputs-check.txt"
for p in "$D"/audit4/*.jsonl; do gzip -c "$p" > "$p.gz"; done
