#!/bin/bash
# Lane F3 (runs INSIDE one fv_slot.sh scope, to need one slot instead of six): the host build, the SBF harness
# build, the planted host build, the mutant sample, the SBF runs, the host runs, the comparison and the planted
# comparison, one after another, each step timed with /usr/bin/time -v into W/f3/runs/<label>/steps/.
# Usage: f3_all.sh <label> <tree under W/f3> <suffix of the SBF builds; equal to <label>: build both SBF programs here first>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; X=$1; S=$2; B=$3
R=$F/runs/$X; test ! -e $R || { echo "exists: $R"; exit 2; }
mkdir -p $R/steps; ST=$R/steps.txt
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps/$n.time "$@" > $R/steps/$n.out 2> $R/steps/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
echo "tree $S (files sha256 $(cd $F/$S && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1)); SBF builds F3-sbfdep-$B F3-sbfins-$B" >> $ST
if [ "$B" = "$X" ]; then
  step sbf-dep-build bash $F/bin/f3_build_sbf.sh F3-sbfdep-$X $S aspis || { echo "status: FAILED (sbf deployed build)" >> $ST; exit 1; }
  echo "deployed-configuration ELF from $S: $(cut -d' ' -f1 $F/out/F3-sbfdep-$X/so.sha256) (head 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea)" >> $ST
  step sbf-ins-build bash $F/bin/f3_build_sbf.sh F3-sbfins-$X $S aspis,f3-digest-log || { echo "status: FAILED (sbf instrumented build)" >> $ST; exit 1; }
  echo "instrumented ELF from $S: $(cut -d' ' -f1 $F/out/F3-sbfins-$X/so.sha256)" >> $ST
fi
step host-build bash $F/bin/f3_build_host.sh F3-host-$X $S || { echo "status: FAILED (host build)" >> $ST; exit 1; }
step tools-build bash $F/bin/f3_build_tools.sh F3-tools-$X $S || { echo "status: FAILED (tools build)" >> $ST; exit 1; }
step plant-build bash $F/bin/f3_build_host.sh F3-hostplant-$X ${S}plant "--cfg f3_plant"
step select python3 $F/bin/f3_select_mutants.py $W/rounds/nx6/mutants-deployed.txt 20261114 6 $R/sample.tsv
POOL=$W/out/PL-nx7/artifacts/aspis_pool.so
INS=$F/out/F3-sbfins-$B/artifacts/aspis_r1_cost_probe_program.so
DEP=$F/out/F3-sbfdep-$B/artifacts/aspis_r1_cost_probe_program.so
sha256sum $W/devnet/PIN2_TRANSACTIONS.json $POOL $INS $DEP $W/rounds/nx6/mutants-deployed.txt $R/sample.tsv $F/out/F3-tools-$X/f3_sbf $F/out/F3-host-$X/f3_host $F/out/F3-hostplant-$X/f3_host > $R/inputs.sha256 2>&1
step sbf-run env ASPIS_SOURCE_REVISION=0e08c52c3cae9d36492460f6e6586d86fab358dd $F/out/F3-tools-$X/f3_sbf $W/devnet/PIN2_TRANSACTIONS.json $POOL $INS $DEP $R/sample.tsv $R/sbf || { echo "status: FAILED (sbf run)" >> $ST; exit 1; }
step host-run bash -c "$F/out/F3-host-$X/f3_host $R/sbf/inputs.txt > $R/host.txt"
step compare python3 $F/bin/f3_compare.py $R/sbf/runs.json $R/host.txt $R/report.json
CMP=$?
if [ -x $F/out/F3-hostplant-$X/f3_host ]; then
  step plant-run bash -c "$F/out/F3-hostplant-$X/f3_host $R/sbf/inputs.txt > $R/host-plant.txt"
  step plant-compare python3 $F/bin/f3_compare.py $R/sbf/runs.json $R/host-plant.txt $R/report-plant.json
  PC=$?
else PC=none; fi
sha256sum $R/sample.tsv $R/sbf/runs.json $R/sbf/inputs.txt $R/host.txt $R/report.json $R/host-plant.txt $R/report-plant.json > $R/outputs.sha256 2>/dev/null
echo "comparison exit $CMP (0 = every record equal); planted comparison exit $PC (1 = the difference is reported)" >> $ST
[ "$CMP" = 0 ] && [ "$PC" = 1 ] && echo "status: PASSED" >> $ST || echo "status: FAILED" >> $ST
exit 0
