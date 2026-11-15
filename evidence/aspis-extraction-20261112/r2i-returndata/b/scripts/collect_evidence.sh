#!/bin/bash
# Status: target not yet established. Public result bundles; never copy out/*/*keypair*.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/r2ib
python3 -I "$B/bin/collect_evidence.py" "$B"
mkdir -p "$B/results/host-bundles"
for pair in heap-first:results/heap-replay heap-final:results/heap-replay-2 runtime-cases:results/litesvm-final-1 runtime-f3:results/f3-final-1 round:rounds/d634ff96a62 emission:x7/runs/d634ff96a62; do
 label=${pair%%:*}; path=${pair#*:}
 tar --exclude='target' --exclude='*/target/*' -czf "$B/results/host-bundles/$label.tar.gz.new" -C "$B" "$path"
 mv "$B/results/host-bundles/$label.tar.gz.new" "$B/results/host-bundles/$label.tar.gz"
done
for source in "$B/results/"emission-post-*; do
 test -d "$source" || continue
 label=${source##*/}
 tar --exclude='target' --exclude='*/target/*' -czf "$B/results/host-bundles/$label.tar.gz.new" -C "$B" "results/$label"
 mv "$B/results/host-bundles/$label.tar.gz.new" "$B/results/host-bundles/$label.tar.gz"
done
python3 - "$B" <<'PY'
from pathlib import Path
import sys
b=Path(sys.argv[1]);r=b/'results'
items=[str(p.relative_to(b)) for p in sorted(r.iterdir()) if p.is_file()]
for name in ['receipts','out','elfs','source-inputs','emission-inputs','emission-llbc','emission-final','duplicate','stack-2','builds-1','rac-terminal-1','host-bundles']:
 if (r/name).exists():items.append('results/'+name)
p=b/'collection-files.list.new';p.write_text('\n'.join(items)+'\n');p.replace(b/'collection-files.list')
PY
tar -czf "$B/evidence-summary.tar.gz.new" -C "$B" -T "$B/collection-files.list"
mv "$B/evidence-summary.tar.gz.new" "$B/evidence-summary.tar.gz"
sha256sum "$B/evidence-summary.tar.gz" > "$B/evidence-summary.sha256.new"
mv "$B/evidence-summary.sha256.new" "$B/evidence-summary.sha256"
du -sh "$B/results/host-bundles" "$B/evidence-summary.tar.gz"
df -h "$B"
