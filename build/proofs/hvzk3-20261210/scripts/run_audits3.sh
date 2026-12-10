#!/usr/bin/env bash
cd ~/project-offloads/hvzk3-20261210
mkdir -p audit-out audit-src
cp ~/project-offloads/hvzk2-20261209/cone-root/audit-src/*.lean audit-src/ 2>/dev/null
cp /tmp/Hvzk3Audit.lean audit-src/
BASE=~/project-offloads/base-20261125/work2
PK=$(ls -d $BASE/aeneas/backends/lean/.lake/packages/*/.lake/build/lib/lean | sort | tr '\n' ':')
export LEAN_PATH=$HOME/project-offloads/hvzk3-20261210/objects:$HOME/project-offloads/hvzk2-20261209/cone-root/objects:$BASE/aeneas-direct:${PK%:}
export LEAN=$BASE/toolchain/bin/lean
one() {
  f=$1; b=$(basename $f .lean)
  systemd-run --user --scope -q -p MemoryAccounting=yes -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256 \
    /usr/bin/time -f "TIME %e %M %W" -o audit-out/$b.time timeout 1800 $LEAN --root=audit-src -j1 -M7000 -DElab.async=false $f > audit-out/$b.out 2> audit-out/$b.err
  echo $? > audit-out/$b.exit
}
export -f one
ls audit-src/*.lean | xargs -P 2 -I{} bash -c 'one {}'
echo done > AUDITS_DONE
