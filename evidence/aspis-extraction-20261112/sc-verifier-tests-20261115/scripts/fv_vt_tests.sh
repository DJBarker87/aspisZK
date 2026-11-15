#!/bin/bash
# Runs INSIDE one fv_slot.sh scope. Differential tests of the rewritten functions (vt lane) on src-2
# (commit 4dceeaab48e plus the test modules of evidence/aspis-extraction-20261112/tests/differential/*.patch).
# Steps 1, 1b, 2, 3 and 3b of fv_round_checks.sh with the same commands, features and environment (own target
# directories under W/x8), then the new tests alone, one thread, with their printed case counts and wall times, in the
# deployed-settings configuration and in the client configuration.
# Time is expected in compilation (five cold target directories) and in the client-configuration tests (about 13
# minutes in the round 2b gate); the new tests take seconds.
# Usage: fv_x8_tests.sh <run name>
W=/home/dombarker/project-offloads/future-version-20261111
S=$W/sc-vtests/src-2; T=$W/sc-vtests/target
OUT=$W/sc-vtests/runs/$1; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT; ST=$OUT/steps.txt; : > $ST
ENVV="HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4"
bad=0
EXTRA=""
step() { local name=$1; shift; local t0=$(date +%s); "$@" > $OUT/$name.log 2>&1; local rc=$?; echo "$name exit $rc; wall $(( $(date +%s) - t0 )) s" >> $ST; return $rc; }
cargo_in() { local target=$1; shift; bash -c "cd $S && taskset --cpu-list 0-3 env -i $ENVV $EXTRA CARGO_TARGET_DIR=$T/$target cargo +1.94.1 $*"; }
echo "tree $S: $(cat $S/FROZEN_COMMIT) plus tests; files sha256 $(cd $S && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1)" >> $ST
# 1 verifier crate, deployed settings with the prover
step unit-tests cargo_in native-test "test --release --offline --locked -p aspis-r1-cost-probe --features 'prover aspis' --lib" || bad=1
grep -E "test result|FAILED|panicked" $OUT/unit-tests.log | head -5 >> $ST
# 1b core and statement crates
step core-tests cargo_in native-test "test --release --offline --locked -p aspis-core --lib" || bad=1
grep -E "test result|FAILED|panicked" $OUT/core-tests.log | head -5 >> $ST
step statement-tests cargo_in native-test "test --release --offline --locked -p aspis-statement --features r0,pool-v1-kernel --lib" || bad=1
grep -E "test result|FAILED|panicked" $OUT/statement-tests.log | head -5 >> $ST
# 2 client configuration (the gate's filter, then the new verifier tests in this configuration)
step client-config cargo_in native-client "test --release --offline --locked -p aspis-r1-cost-probe --features r1p-check --lib -- prover sim" || bad=1
grep -E "test result|FAILED|panicked" $OUT/client-config.log | head -5 >> $ST
# 3 program crate tests, deployed and two-transaction settings (outcome lists kept for comparison)
step program-tests-deployed cargo_in native-ptest "test --release --offline --locked -p aspis-r1-cost-probe-program --features aspis --lib"
grep -E "test result" $OUT/program-tests-deployed.log >> $ST
grep -E "^test .* \.\.\. " $OUT/program-tests-deployed.log | sort > $OUT/program-tests-deployed.outcomes
step program-tests-two-transaction cargo_in native-ptest "test --release --offline --locked -p aspis-r1-cost-probe-program --features pool-adapter,private-leaf-salts --lib"
grep -E "test result" $OUT/program-tests-two-transaction.log >> $ST
grep -E "^test .* \.\.\. " $OUT/program-tests-two-transaction.log | sort > $OUT/program-tests-two-transaction.outcomes
# 3b Pool crate tests, deployed feature list
step pool-tests cargo_in native-pooltest "test --release --offline --locked -p aspis-pool --features r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit" || bad=1
grep -E "test result|FAILED|panicked" $OUT/pool-tests.log | head -8 >> $ST
# ---- new differential tests (branch streamc/verifier-tests-20261115), one thread, overflow checks off then on
for m in off on; do
  if [ $m = on ]; then EXTRA="RUSTFLAGS='-C overflow-checks=on'"; else EXTRA=""; fi
  tg=native-new-$m
  F="--release --offline --locked --lib -- differential_ --nocapture --test-threads=1"
  step new-core-$m cargo_in $tg "test -p aspis-core --features fast-kmul,lazy-horner,fast-square $F" || bad=1
  step new-probe-default-$m cargo_in $tg "test -p aspis-r1-cost-probe $F" || bad=1
  step new-probe-aspis-$m cargo_in $tg "test -p aspis-r1-cost-probe --features aspis $F" || bad=1
  step new-probe-validated-decode-$m cargo_in $tg "test -p aspis-r1-cost-probe --features validated-decode $F" || bad=1
  step new-statement-$m cargo_in $tg "test -p aspis-statement $F" || bad=1
  step new-prog-aspis-$m cargo_in $tg "test -p aspis-r1-cost-probe-program --features aspis $F" || bad=1
  step new-prog-twotx-$m cargo_in $tg "test -p aspis-r1-cost-probe-program --features pool-adapter,private-leaf-salts $F" || bad=1
  for l in $OUT/new-*-$m.log; do n=$(basename $l .log); { echo "$n: $(grep -E 'test result|FAILED|panicked at' $l | head -6 | tr '\n' ' ')"; grep -E '^test .*\.\.\. ' $l | sort | sed 's/^/  /'; grep -E 'cases' $l | sed 's/^/  /' | cut -c1-300; } >> $ST; done
done
sha256sum $OUT/*.log $OUT/*.outcomes > $OUT/files.sha256
[ $bad = 0 ] && echo "status: PASSED" >> $ST || echo "status: FAILED" >> $ST
exit $bad
