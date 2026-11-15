#!/bin/bash
# Lane F3, Pool (runs INSIDE one fv_slot.sh scope): from one tree, the deployed-configuration verifier and Pool and
# the two instrumented programs for SBF, the Pool host runner, the Pool SBF harness and the planted Pool host runner;
# then the SBF runs, the host runs, the comparison and the planted comparison. Each step timed with /usr/bin/time -v
# into W/f3/runs/<label>/steps/.
# Usage: f3_pool_all.sh <label> <tree under W/f3>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; X=$1; S=$2
R=$F/runs/$X; test ! -e $R || { echo "exists: $R"; exit 2; }
mkdir -p $R/steps; ST=$R/steps.txt
POOLF=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps/$n.time "$@" > $R/steps/$n.out 2> $R/steps/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
stack() { grep "Stack offset" $R/steps/$1.err | sed "s/17h[0-9a-f]*E/E/" | sort > $R/$1.stack.txt; }
echo "tree $S (files sha256 $(cd $F/$S && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1))" >> $ST
step verifier-dep-build bash $F/bin/f3_build_sbf.sh F3-vdep-$X $S aspis || { echo "status: FAILED (verifier deployed build)" >> $ST; exit 1; }
echo "deployed-configuration verifier ELF from $S: $(cut -d' ' -f1 $F/out/F3-vdep-$X/so.sha256) (head 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea)" >> $ST
step verifier-ins-build bash $F/bin/f3_build_sbf.sh F3-vins-$X $S aspis,f3-digest-log || { echo "status: FAILED (verifier instrumented build)" >> $ST; exit 1; }
echo "instrumented verifier ELF from $S: $(cut -d' ' -f1 $F/out/F3-vins-$X/so.sha256) (run 4: a022099c1d42f13a6f2b3fcbdb56475b716b05b19c364a007bc206fe9d3f03d3)" >> $ST
step pool-dep-build bash $F/bin/f3_build_pool_sbf.sh F3-pdep-$X $S $POOLF || { echo "status: FAILED (pool deployed build)" >> $ST; exit 1; }
echo "deployed-configuration Pool ELF from $S: $(cut -d' ' -f1 $F/out/F3-pdep-$X/so.sha256) (head 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a)" >> $ST
step pool-ins-build bash $F/bin/f3_build_pool_sbf.sh F3-pins-$X $S $POOLF,f3-tree-log || { echo "status: FAILED (pool instrumented build)" >> $ST; exit 1; }
echo "instrumented Pool ELF from $S: $(cut -d' ' -f1 $F/out/F3-pins-$X/so.sha256)" >> $ST
stack pool-dep-build; stack pool-ins-build
echo "Pool SBF stack messages: deployed $(wc -l < $R/pool-dep-build.stack.txt), instrumented $(wc -l < $R/pool-ins-build.stack.txt), identical: $(cmp -s $R/pool-dep-build.stack.txt $R/pool-ins-build.stack.txt && echo yes || echo NO)" >> $ST
step pool-host-build bash $F/bin/f3_build_pool_host.sh F3-phost-$X $S || { echo "status: FAILED (pool host build)" >> $ST; exit 1; }
step tools-build bash $F/bin/f3_build_tools2.sh F3-ptools-$X $S f3_pool_sbf || { echo "status: FAILED (tools build)" >> $ST; exit 1; }
step plant-build bash $F/bin/f3_build_pool_host.sh F3-phostplant-$X ${S}plant "--cfg f3_plant"
VER=$F/out/F3-vdep-$X/artifacts/aspis_r1_cost_probe_program.so
FRZ=$W/out/PL-frz-a/artifacts/aspis_pool.so   # the frozen Pool, 0553a8bd (devnet program 4hxEyoU8 of 12 November)
sha256sum $F/inputs/aspis/*.json $W/devnet/PIN2_TRANSACTIONS.json $F/out/F3-pins-$X/artifacts/aspis_pool.so $F/out/F3-pdep-$X/artifacts/aspis_pool.so $FRZ $VER $F/out/F3-ptools-$X/f3_pool_sbf $F/out/F3-phost-$X/f3_pool_host $F/out/F3-phostplant-$X/f3_pool_host > $R/inputs.sha256 2>&1
step sbf-run env ASPIS_SOURCE_REVISION=0e08c52c3cae9d36492460f6e6586d86fab358dd $F/out/F3-ptools-$X/f3_pool_sbf $F/inputs/aspis $W/devnet/PIN2_TRANSACTIONS.json $F/out/F3-pins-$X/artifacts/aspis_pool.so $F/out/F3-pdep-$X/artifacts/aspis_pool.so $FRZ $VER $R/sbf || { echo "status: FAILED (sbf run)" >> $ST; exit 1; }
step host-run bash -c "$F/out/F3-phost-$X/f3_pool_host $R/sbf/inputs.txt > $R/host.txt"
step compare python3 $F/bin/f3_pool_compare.py $R/sbf/runs.json $R/host.txt $R/report.json
CMP=$?
if [ -x $F/out/F3-phostplant-$X/f3_pool_host ]; then
  step plant-run bash -c "$F/out/F3-phostplant-$X/f3_pool_host $R/sbf/inputs.txt > $R/host-plant.txt"
  step plant-compare python3 $F/bin/f3_pool_compare.py $R/sbf/runs.json $R/host-plant.txt $R/report-plant.json
  PC=$?
else PC=none; fi
sha256sum $R/sbf/runs.json $R/sbf/inputs.txt $R/host.txt $R/report.json $R/host-plant.txt $R/report-plant.json > $R/outputs.sha256 2>/dev/null
echo "comparison exit $CMP (0 = every record equal); planted comparison exit $PC (1 = the difference is reported)" >> $ST
[ "$CMP" = 0 ] && [ "$PC" = 1 ] && echo "status: PASSED" >> $ST || echo "status: FAILED" >> $ST
exit 0
