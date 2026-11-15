#!/bin/bash
# Lane F3, deposit analysis, job B (runs INSIDE fv_slot.sh): the host trace runners and the harness binaries.
set -u
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3; L=$1
R=$F/runs/d$L; mkdir -p $R/steps-b; ST=$R/steps-b.txt
INV=pair-forest-deposit-invariant-audit
step() { local n=$1; shift; local t0=$(date +%s); /usr/bin/time -v -o $R/steps-b/$n.time "$@" > $R/steps-b/$n.out 2> $R/steps-b/$n.err; local rc=$?
  echo "$n exit $rc; wall $(( $(date +%s) - t0 )) s; peak rss kB $(grep 'Maximum resident' $R/steps-b/$n.time | awk '{print $NF}')" >> $ST; return $rc; }
step tr-hd bash $F/bin/f3_build_pool_trace.sh F3-d$L-tr-hd src-hd
step tr-hdinv bash $F/bin/f3_build_pool_trace.sh F3-d$L-tr-hdinv src-hd $INV
step tr-fz bash $F/bin/f3_build_pool_trace.sh F3-d$L-tr-fz src-fz
step tr-fzinv bash $F/bin/f3_build_pool_trace.sh F3-d$L-tr-fzinv src-fz $INV
step tools bash $F/bin/f3_build_tools3.sh F3-d$L-tools src-hd - f3_pool_sbf f3_pool_seq
step worst bash $F/bin/f3_build_tools3.sh F3-d$L-worst src-hd trace one_tx_worst
echo done >> $ST
