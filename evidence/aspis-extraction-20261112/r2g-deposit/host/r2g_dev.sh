#!/bin/bash
# Round 2g (runs INSIDE fv_slot.sh): on a dev tree, the Pool crate's tests at the deployed features, the statement
# crate's tests, and the SBF builds of the verifier (deployed features, measurement ids) and the Pool.
# Usage: r2g_dev.sh <label> <tree under W/f3>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1; S=$2
R=$F/r2g/runs/$L; mkdir -p $R/steps; ST=$R/steps.txt
ENVV="HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4"
POOLF=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps/$n.time "$@" > $R/steps/$n.out 2> $R/steps/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
echo "tree $S files sha256 $(cd $F/$S && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1)" >> $ST
step pool-tests bash -c "cd $F/$S && taskset --cpu-list 0-3 env -i $ENVV CARGO_TARGET_DIR=$F/r2g/target/test-$L cargo +1.94.1 test --release --offline --locked -p aspis-pool --features $POOLF"
grep -E "test result|FAILED|panicked|x2g" $R/steps/pool-tests.out | head -20 >> $ST
step statement-tests bash -c "cd $F/$S && taskset --cpu-list 0-3 env -i $ENVV CARGO_TARGET_DIR=$F/r2g/target/test-$L cargo +1.94.1 test --release --offline --locked -p aspis-statement --features r0,pool-v1-kernel --lib incremental_merkle"
grep -E "test result|FAILED|panicked" $R/steps/statement-tests.out | head -5 >> $ST
step verifier-sbf bash $F/bin/f3_build_sbf.sh R2G-$L-verifier $S aspis
echo "  verifier: $(cut -d' ' -f1 $F/out/R2G-$L-verifier/so.sha256 2>/dev/null) (expected 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea)" >> $ST
step pool-sbf bash $F/bin/f3_build_pool_sbf.sh R2G-$L-pool $S $POOLF
echo "  pool: $(cut -d' ' -f1 $F/out/R2G-$L-pool/so.sha256 2>/dev/null) $(cat $F/out/R2G-$L-pool/so.size 2>/dev/null | awk '{print $5}') bytes" >> $ST
echo done >> $ST
