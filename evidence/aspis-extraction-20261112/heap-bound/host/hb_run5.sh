#!/bin/bash
# Status: target not yet established. Time expected in LiteSVM replay, layout comparison and fixture coverage scan.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
python3 - "$D" "$W" <<'PY'
from pathlib import Path
import json,sys
D,W=map(Path,sys.argv[1:]);O=D/'adversarial-specs';O.mkdir(exist_ok=True)
for p in (W/'f2/r2i/adversarial-v2/specs').glob('*.spec.json'):
 s=json.loads(p.read_text());s['status']='Status: target not yet established';s['programs']=[x for x in s.get('programs',[]) if x['key']!=s['pool_program']]
 (O/p.name).write_text(json.dumps(s)+'\n')
PY
"$W/f2/bin/f2_pool_replay" "$D/elf/pool/aspis_pool.so" "$D/runs/adversarial" "$D/adversarial-specs/"*.spec.json > "$D/adversarial.log" 2>&1
python3 "$D/bin/hb_trace_report.py" > "$D/layouts3.txt"
python3 "$D/bin/hb_bounds.py" "$D" > "$D/bounds-check.txt"
python3 "$D/bin/hb_summarize.py" "$D" runs/replays2 runs/native runs/worst runs/closes runs/trace runs/trace-native runs/more runs/sequence runs/adversarial > "$D/summary3.txt"
