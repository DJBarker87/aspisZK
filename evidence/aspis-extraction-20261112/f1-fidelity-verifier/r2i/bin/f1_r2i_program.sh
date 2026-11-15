#!/bin/bash
# Status: target not yet established. Nine entry runs, and nine direct adapter runs.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f1/r2i; FX=$W/f1/fixtures/program; RUN=$D/runs/s1
mkdir -p $RUN/link
bash $D/bin/f1_run2.sh $D/build/f1run $D/target-host/release/examples/f1_host $RUN/selftest selftest
bash $D/bin/f1_run2.sh $D/build/f1run $D/target-host/release/examples/f1_host $RUN/scan scan
NAMES=$(python3 -c "import json; print(' '.join(f['name'] for f in json.load(open('$FX/program-fixtures.json'))['fixtures']))")
bash $D/bin/f1_run2.sh $D/build/f1run $D/target-host/release/examples/f1_host $RUN/program program $FX $NAMES
ulimit -s unlimited
for n in $NAMES; do
 F1_CLOCK=$(cat $FX/$n.clock) /usr/bin/time -v -o $RUN/link/$n.time $D/build/f1run link $FX/$n.f1px > $RUN/link/$n.txt 2> $RUN/link/$n.err
done
