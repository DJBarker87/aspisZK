#!/bin/bash
# Status: target not yet established. One read/control pass, called every 60 seconds by one local waiter.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
D=$W/f1/r2i
for pair in 'program program-1 svmrun-1' 'verify verify-1 verify-1' 'intermediate intermediate-1 tracebuild-1'; do
 read -r mode a b <<< "$pair"
 if [ -f $W/receipts/F1R-$a/exit ] && [ -f $W/receipts/F1R-$b/exit ] && [ ! -f $D/$mode-check.started ]; then
  if [ "$(cat $W/receipts/F1R-$a/exit)" = 0 ] && [ "$(cat $W/receipts/F1R-$b/exit)" = 0 ]; then
   date -u > $D/$mode-check.started
   nohup env FV_CAP_G=2 bash $W/fv_slot.sh F1R-$mode-check-1 180 python3 $D/bin/f1_r2i_compare.py $W $mode > $D/$mode-check-1.log 2>&1 < /dev/null &
  fi
 fi
done
for a in program-1 verify-1 intermediate-1 selfcheck-1 program-check-1 verify-check-1 intermediate-check-1; do
 if [ -f $W/receipts/F1R-$a/exit ]; then printf '%s=%s ' "$a" "$(cat $W/receipts/F1R-$a/exit)"; else printf '%s=running/queued ' "$a"; fi
done
printf '\n'
for a in program-check-1 verify-check-1 intermediate-check-1 svmcontrol-1; do
 if [ -f $W/receipts/F1R-$a/exit ]; then
  if [ ! -f $D/$a.reported ]; then tail -2 $W/receipts/F1R-$a/stdout.log; tail -3 $W/receipts/F1R-$a/stderr.log; date -u > $D/$a.reported; fi
 elif [ -f $W/receipts/F1R-$a/admission.log ]; then tail -1 $W/receipts/F1R-$a/admission.log; fi
done
python3 - "$D" <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1]);print('verify lines',sum(len(f.read_text().splitlines()) for f in (p/'runs/s2').glob('v-verify-part.*/verify-lean.jsonl')), 'of 326;', 'link files',len(list((p/'runs/s1/link').glob('*.txt'))),'of 9;', 'digest lists',len(list((p/'runs/s3/digests/digests-lean').glob('*.digests'))),'of 14;', 'step traces',len(list((p/'runs/s3/trace-lean').glob('*.trace'))),'of 14')
PY
if [ -f $W/receipts/F1R-program-check-1/exit ] && [ -f $W/receipts/F1R-verify-check-1/exit ] && [ -f $W/receipts/F1R-intermediate-check-1/exit ]; then echo ALL_CHECKS_FINISHED; fi
