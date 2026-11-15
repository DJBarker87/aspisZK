#!/bin/bash
# Status: target not yet established. Use supplied pinned devnet-ids ELF, private runtime observer.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f1/r2i; FX=$W/f1/fixtures/program; RUN=$D/runs/svm
ELF=$W/r2i/out/deploy-7f9d3f9205b/artifacts/aspis_r1_cost_probe_program.so
mkdir -p $RUN/program
sha256sum $D/target-tools/release/f1_svm $ELF > $RUN/binaries.sha256
for n in $(python3 -c "import json; print(' '.join(f['name'] for f in json.load(open('$FX/program-fixtures.json'))['fixtures']))"); do
 F1_CLOCK=$(cat $FX/$n.clock) /usr/bin/time -v -o $RUN/program/$n.svm.time $D/target-tools/release/f1_svm $ELF $FX/$n.f1px $RUN/program/$n.svm.json > $RUN/program/$n.svm.log 2>&1
done
