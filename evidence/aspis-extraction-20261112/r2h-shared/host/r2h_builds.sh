#!/bin/bash
# Lane R2H (runs INSIDE fv_slot.sh, FV_CAP_G=4): the NX9 check's ELF step (scratchpad nx9-trace-check.sh, step 1) on one
# tree under W/r2h: the measurement verifier (features aspis, the round gate's measurement ids, as nx9-meas) and the
# Pool (deployed features), then the comparison with the head's ELFs.
# Usage: r2h_builds.sh <label> <tree under W/r2h>
set -u
W=/home/dombarker/project-offloads/future-version-20261111; R=$W/r2h; L=$1; S=$2
B=$(cd $(dirname $0) && pwd)
echo "tree $S commit $(cat $R/$S/FROZEN_COMMIT) files sha256 $(cat $R/$S/FROZEN_TREE_SHA256)"
t0=$(date +%s); bash $B/r2h_frz_build.sh R2H-$L-meas $S aspis 37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q > $R/out/R2H-$L-meas.log 2>&1; echo "meas-exit $? wall $(( $(date +%s) - t0 )) s"
t0=$(date +%s); bash $B/r2h_pool_build.sh R2H-$L-pool $S > $R/out/R2H-$L-pool.log 2>&1; echo "pool-exit $? wall $(( $(date +%s) - t0 )) s"
V=$(sha256sum $R/out/R2H-$L-meas/artifacts/aspis_r1_cost_probe_program.so | cut -d" " -f1)
P=$(sha256sum $R/out/R2H-$L-pool/artifacts/aspis_pool.so | cut -d" " -f1)
echo "verifier $V $(stat -c %s $R/out/R2H-$L-meas/artifacts/aspis_r1_cost_probe_program.so) bytes"
echo "pool $P $(stat -c %s $R/out/R2H-$L-pool/artifacts/aspis_pool.so) bytes"
[ "$V" = 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea ] && echo "verifier identical to the head (33d66a28): YES" || echo "verifier identical to the head (33d66a28): NO"
[ "$P" = 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a ] && echo "Pool identical to the head (6302e355): YES" || echo "Pool identical to the head (6302e355): NO"
echo R2H-BUILDS-DONE
