#!/bin/bash
# Status: target not yet established. Time expected in LiteSVM query telemetry.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/hb
"$W/f2/bin/f2_pool_replay" "$D/query-elf/deploy/aspis_r1_cost_probe_program.so" "$D/runs/query-native" "$D/native-specs/native-transfer-000.spec.json" "$D/native-specs/native-withdrawal-000.spec.json" > "$D/query-native.log" 2>&1
python3 - "$D" <<'PY'
import json,sys
from pathlib import Path
D=Path(sys.argv[1]);O=D/'query-specs';O.mkdir(exist_ok=True)
s=json.loads((D/'more-specs/withdrawal-N255-seed60-full-marker-one-lamport.spec.json').read_text())
for p in s.get('programs',[]):
 if p['key']==s.get('verifier',{}).get('program'):p['elf']=str(D/'query-elf/meas/aspis_r1_cost_probe_program.so')
(O/'query-withdrawal.spec.json').write_text(json.dumps(s)+'\n')
PY
"$W/f2/bin/f2_pool_replay" "$D/trace-elf/pool/aspis_pool.so" "$D/runs/query-more" "$D/query-specs/"*.spec.json "$D/specs2/r2f-checkpoint-prefunded-1.spec.json" > "$D/query-more.log" 2>&1
