#!/bin/bash
# Runs INSIDE one fv_slot.sh scope. Usage: fv_vt_run.sh <run name> <kind>
# kinds: focus (differential_stage2_entry alone, 1 thread, overflow checks off)
#        par   (program-crate tests at DEFAULT parallelism, overflow checks off, deployed and two-transaction settings)
#        on    (the new differential tests, 1 thread, overflow checks ON, all seven configurations)
# Time is expected in compilation of the test binaries and in the differential sweeps; every step has a 30-minute timeout.
W=/home/dombarker/project-offloads/future-version-20261111
S=$W/sc-vtests/src-4; T=$W/sc-vtests/target
OUT=$W/sc-vtests/runs/$1; KIND=$2; test ! -e $OUT || { echo "exists: $OUT"; exit 2; }
mkdir -p $OUT; ST=$OUT/steps.txt; : > $ST
ENVV="HOME=/home/dombarker USER=dombarker PATH=/home/dombarker/.cargo/bin:/usr/bin:/bin CARGO_HOME=/home/dombarker/.cargo CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4"
bad=0; EXTRA=""
step() { local name=$1; shift; local t0=$(date +%s); TF=$OUT/$name.time; "$@" > $OUT/$name.log 2>&1; local rc=$?; echo "$name exit $rc; wall $(( $(date +%s) - t0 )) s; maxrss_kb $(grep 'Maximum resident' $OUT/$name.time | awk '{print $NF}'); cgroup_peak $(cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak 2>/dev/null)" >> $ST; return $rc; }
cargo_in() { local target=$1; shift; bash -c "cd $S && /usr/bin/time -v -o $TF timeout 1800 taskset --cpu-list 0-3 env -i $ENVV $EXTRA CARGO_TARGET_DIR=$T/$target cargo +1.94.1 $*"; }
echo "tree $S: $(cat $S/FROZEN_COMMIT); files sha256 $(cd $S && find crates programs tools -type f | sort | xargs sha256sum | sha256sum | cut -d' ' -f1)" >> $ST
summ() { l=$OUT/$1.log; { echo "$1: $(grep -E 'test result|panicked at' $l | head -4 | tr '\n' ' ')"; grep -E '^test .*\.\.\. ' $l | sort | sed 's/^/  /' | cut -c1-200; } >> $OUT/$1.summary; }
case $KIND in
focus)
  step focus-stage2-entry cargo_in t4-off "test -p aspis-r1-cost-probe-program --features aspis --release --offline --locked --lib -- differential_stage2_entry --nocapture --test-threads 1" || bad=1
  grep -E 'stage2 entry|test result' $OUT/focus-stage2-entry.log | cut -c1-400 >> $ST ;;
par)
  step par-deployed cargo_in t4-off "test -p aspis-r1-cost-probe-program --features aspis --release --offline --locked --lib" ; grep -E 'test result' $OUT/par-deployed.log >> $ST
  grep -E "^test .* \.\.\. " $OUT/par-deployed.log | sort > $OUT/par-deployed.outcomes
  step par-twotx cargo_in t4-off "test -p aspis-r1-cost-probe-program --features pool-adapter,private-leaf-salts --release --offline --locked --lib" || bad=1; grep -E 'test result' $OUT/par-twotx.log >> $ST
  grep -E "^test .* \.\.\. " $OUT/par-twotx.log | sort > $OUT/par-twotx.outcomes ;;
on)
  EXTRA="RUSTFLAGS='-C overflow-checks=on'"
  F="--release --offline --locked --lib -- differential_ --nocapture --test-threads 1"
  step on-core cargo_in t4-on "test -p aspis-core --features fast-kmul,lazy-horner,fast-square $F" || bad=1
  step on-probe-default cargo_in t4-on "test -p aspis-r1-cost-probe $F" || bad=1
  step on-probe-aspis cargo_in t4-on "test -p aspis-r1-cost-probe --features aspis $F" || bad=1
  step on-probe-validated-decode cargo_in t4-on "test -p aspis-r1-cost-probe --features validated-decode $F" || bad=1
  step on-statement cargo_in t4-on "test -p aspis-statement $F" || bad=1
  step on-prog-aspis cargo_in t4-on "test -p aspis-r1-cost-probe-program --features aspis $F" || bad=1
  step on-prog-twotx cargo_in t4-on "test -p aspis-r1-cost-probe-program --features pool-adapter,private-leaf-salts $F" || bad=1
  for n in on-core on-probe-default on-probe-aspis on-probe-validated-decode on-statement on-prog-aspis on-prog-twotx; do summ $n; grep -E 'cases' $OUT/$n.log | cut -c1-300 | sed "s/^/  [$n] /" >> $OUT/cases.txt; done ;;
esac
sha256sum $OUT/*.log $OUT/*.outcomes 2>/dev/null > $OUT/files.sha256
[ $bad = 0 ] && echo "status: PASSED" >> $ST || echo "status: FAILED" >> $ST
exit $bad
