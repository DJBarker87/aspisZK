#!/bin/bash
# Lane F3 chain 2: mutant sample, the SBF runs, the host runs, the comparison; and the planted host build (tree
# src-f3plant, RUSTFLAGS --cfg f3_plant) run on the same inputs and compared, which must report a difference.
# Each run and build in its own fv_slot.sh scope; the selection and the comparison are small Python steps.
# Usage (nohup): f3_chain2.sh <run label> <build suffix of chain 1> <tree name>
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; X=$1; B=$2; S=$3
L=$F/chain2-$X.log; R=$F/runs/$X
test ! -e $R || { echo "exists: $R" >> $L; touch $F/chain2-$X.done; exit 2; }
mkdir -p $R
echo "$(date -u +%FT%TZ) start" >> $L
( bash $W/fv_slot.sh F3-hostplant-$X 1800 bash $F/bin/f3_build_host.sh F3-hostplant-$X ${S}plant "--cfg f3_plant" >> $L 2>&1 ) &
PLANT=$!
python3 $F/bin/f3_select_mutants.py $W/rounds/nx6/mutants-deployed.txt 20261114 6 $R/sample.tsv >> $L 2>&1
POOL=$W/out/PL-nx7/artifacts/aspis_pool.so
INS=$F/out/F3-sbfins-$B/artifacts/aspis_r1_cost_probe_program.so
DEP=$F/out/F3-sbfdep-$B/artifacts/aspis_r1_cost_probe_program.so
sha256sum $W/devnet/PIN2_TRANSACTIONS.json $POOL $INS $DEP $W/rounds/nx6/mutants-deployed.txt $R/sample.tsv $F/out/F3-tools-$B/f3_sbf $F/out/F3-host-$B/f3_host > $R/inputs.sha256
bash $W/fv_slot.sh F3-sbfrun-$X 3600 env ASPIS_SOURCE_REVISION=0e08c52c3cae9d36492460f6e6586d86fab358dd taskset --cpu-list 0-3 \
  $F/out/F3-tools-$B/f3_sbf $W/devnet/PIN2_TRANSACTIONS.json $POOL $INS $DEP $R/sample.tsv $R/sbf >> $L 2>&1
echo "sbf run exit $?" >> $L
bash $W/fv_slot.sh F3-hostrun-$X 1800 bash -c "taskset --cpu-list 0-3 $F/out/F3-host-$B/f3_host $R/sbf/inputs.txt > $R/host.txt" >> $L 2>&1
echo "host run exit $?" >> $L
python3 $F/bin/f3_compare.py $R/sbf/runs.json $R/host.txt $R/report.json > $R/compare.txt 2>&1
echo "compare exit $?" >> $L
wait $PLANT
if [ -x $F/out/F3-hostplant-$X/f3_host ]; then
  bash $W/fv_slot.sh F3-plantrun-$X 1800 bash -c "taskset --cpu-list 0-3 $F/out/F3-hostplant-$X/f3_host $R/sbf/inputs.txt > $R/host-plant.txt" >> $L 2>&1
  echo "plant host run exit $?" >> $L
  python3 $F/bin/f3_compare.py $R/sbf/runs.json $R/host-plant.txt $R/report-plant.json > $R/compare-plant.txt 2>&1
  echo "plant compare exit $? (a difference must be reported: exit 1)" >> $L
else
  echo "plant build FAILED" >> $L
fi
sha256sum $R/sbf/runs.json $R/sbf/inputs.txt $R/host.txt $R/report.json $R/host-plant.txt $R/report-plant.json > $R/outputs.sha256 2>/dev/null
echo "$(date -u +%FT%TZ) end" >> $L
touch $F/chain2-$X.done
