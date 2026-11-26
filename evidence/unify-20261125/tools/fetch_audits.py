#!/usr/bin/env python3
"""Fetch successful headline audit output into a temporary directory only."""
import argparse,csv,io,pathlib,re,subprocess,tarfile
p=argparse.ArgumentParser();p.add_argument('endpoint');p.add_argument('destination');a=p.parse_args()
e=pathlib.Path('evidence/unify-20261125');latest={r['target']:r for r in csv.DictReader((e/'LEDGER.tsv').open(),delimiter='\t')}
rows=[r for m,r in latest.items() if (m=='UnifyHeadlineAudit' or m.startswith('UnifyAudit_')) and r['exit']=='0']
assert rows,'no successful headline audit receipts'
for r in rows:assert re.fullmatch(r'[A-Za-z0-9_-]+',r['run']) and re.fullmatch(r'[A-Za-z0-9_.]+',r['target'])
paths=['receipts/'+r['run']+'/output' for r in rows]
command='export W="$HOME/project-offloads/codex-pv-unify-20261125"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 tar -cf - -C "$W" '+' '.join(paths)
raw=subprocess.check_output(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,command],stderr=subprocess.DEVNULL)
destination=pathlib.Path(a.destination);destination.mkdir(exist_ok=True,parents=True)
with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
 for r,path in zip(rows,paths):
  (destination/(r['target']+'.output')).write_bytes(archive.extractfile(path).read())
print('fetched',len(rows),'successful audit outputs to a temporary directory')
