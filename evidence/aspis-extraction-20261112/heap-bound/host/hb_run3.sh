#!/bin/bash
# Status: target not yet established. Time expected in LiteSVM replay.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
# HB-replay-2 stopped before the measurement-ID ELF was ready. Run only cases without an output.
specs=()
for p in "$D/specs2/"*.spec.json; do
 name=$(basename "$p" .spec.json)
 if [ ! -e "$D/runs/replays2/$name.rust" ]; then specs+=("$p"); fi
done
"$W/f2/bin/f2_pool_replay" "$D/elf/pool/aspis_pool.so" "$D/runs/replays2" "${specs[@]}" > "$D/replays3.log" 2>&1
"$W/f2/bin/f2_pool_replay" "$D/elf/pool/aspis_pool.so" "$D/runs/worst" "$D/worst-specs2/hb-"*.spec.json > "$D/worst.log" 2>&1
"$W/f2/bin/f2_pool_replay" "$D/elf/verifier/aspis_r1_cost_probe_program.so" "$D/runs/closes" "$D/worst-specs2/funded-"*.spec.json > "$D/closes.log" 2>&1
# Trace only new instrumentation; compare its cursor with the first build on the same inputs.
python3 - "$D" <<'PY'
from pathlib import Path
import json,sys
D=Path(sys.argv[1]);O=D/'trace-specs';O.mkdir(exist_ok=True)
for name in ['pool-initialize','deposit-0','forest-checkpoint','seq-256-deposit-into-255','transfer-settle','withdrawal-settle']:
 s=json.loads((D/'specs2'/(name+'.spec.json')).read_text())
 for p in s.get('programs',[]):
  if p['key']==s.get('verifier',{}).get('program'):p['elf']=str(D/'trace-elf/verifier/aspis_r1_cost_probe_program.so')
 (O/(name+'.spec.json')).write_text(json.dumps(s)+'\n')
PY
"$W/f2/bin/f2_pool_replay" "$D/trace-elf/pool/aspis_pool.so" "$D/runs/trace" "$D/trace-specs/"*.spec.json "$D/worst-specs2/hb-"*.spec.json > "$D/trace.log" 2>&1
"$W/f2/bin/f2_pool_replay" "$D/trace-elf/verifier/aspis_r1_cost_probe_program.so" "$D/runs/trace-native" "$D/native-specs/native-transfer-000.spec.json" "$D/native-specs/native-withdrawal-000.spec.json" "$D/worst-specs2/funded-"*.spec.json > "$D/trace-native.log" 2>&1
python3 "$D/bin/hb_summarize.py" "$D" runs/replays2 runs/native runs/worst runs/closes runs/trace runs/trace-native > "$D/summary2.txt"
