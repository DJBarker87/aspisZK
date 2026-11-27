#!/bin/bash
set -eu
export STREAMB_CAP_G=2
"$HOME/streamb-slots/turn.sh"
systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 python3 - "$@" <<'PY'
import pathlib,sys
w=pathlib.Path.home()/'project-offloads/satisfier-20261127/receipts'
for label in sys.argv[1:]:
 p=w/label
 print(label, 'done' if (p/'DONE').exists() else 'pending')
 if not (p/'DONE').exists():
  for n in ('admission','output'):
   if (p/n).exists():
    print(n, (p/n).read_text().replace(str(pathlib.Path.home()), '$BUILD_HOME')[-2500:])
 if (p/'DONE').exists():
  for n in ('ledger.tsv','failure'):
   if (p/n).exists():
    t=(p/n).read_text().replace(str(pathlib.Path.home()), '$BUILD_HOME')
    print(t)
  if (p/'output').exists():
   t=(p/'output').read_text().replace(str(pathlib.Path.home()), '$BUILD_HOME')
   print(t[-16000:])
PY
