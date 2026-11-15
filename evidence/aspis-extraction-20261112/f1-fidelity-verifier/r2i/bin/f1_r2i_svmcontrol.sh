#!/bin/bash
# Status: target not yet established. Read-only predecessor driver, unchanged runtime control.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f1/r2i; FX=$W/f1/fixtures/program; RUN=$D/runs/svm-control
ELF=$W/r2i/out/deploy-7f9d3f9205b/artifacts/aspis_r1_cost_probe_program.so
mkdir -p $RUN
sha256sum $W/f1/target-tools-cf98/release/f1_svm $ELF > $RUN/binaries.sha256
for n in $(python3 -c "import json; print(' '.join(f['name'] for f in json.load(open('$FX/program-fixtures.json'))['fixtures']))"); do
 F1_CLOCK=$(cat $FX/$n.clock) $W/f1/target-tools-cf98/release/f1_svm $ELF $FX/$n.f1px $RUN/$n.svm.json > $RUN/$n.log 2>&1
done
python3 - "$D" <<'PY'
from pathlib import Path
import json,sys
p=Path(sys.argv[1]);files=sorted((p/'runs/svm-control').glob('*.svm.json'));assert len(files)==9
for f in files:
 a=json.loads(f.read_text());b=json.loads((p/'runs/svm/program'/f.name).read_text())
 if f==files[0]:
  plant=dict(a);plant['cu']+=1
  assert plant!=b
  print('PLANT changed CU in control comparison: reported')
 assert a==b,f.name
print('REAL unchanged-runtime control equals observer runtime on all JSON fields, 9/9 (including CU, logs, final data, account state)')
PY
