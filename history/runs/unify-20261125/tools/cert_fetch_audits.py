#!/usr/bin/env python3
"""Fetch accepted certificate audit output to an uncommitted temporary directory."""
import argparse,csv,io,pathlib,re,subprocess,tarfile
p=argparse.ArgumentParser();p.add_argument('endpoint');p.add_argument('destination');a=p.parse_args()
e=pathlib.Path('evidence/unify-20261125')
rows=[r for r in csv.DictReader((e/'LEDGER-cert.tsv').open(),delimiter='\t') if r['exit']=='0' and (r['target']=='UnifyCertificateAudit' or r['target'].startswith('UnifyCertAudit_'))]
assert rows,'no accepted certificate audit'
for r in rows:assert re.fullmatch(r'[A-Za-z0-9_-]+',r['run']) and re.fullmatch(r'[A-Za-z0-9_.]+',r['target'])
paths=['receipts/'+r['run']+'/output' for r in rows]
cmd='export W="$HOME/project-offloads/codex-pv-unify-cert-20261125"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 tar -cf - -C "$W" '+' '.join(paths)
raw=subprocess.check_output(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,cmd],stderr=subprocess.DEVNULL)
dest=pathlib.Path(a.destination);dest.mkdir(exist_ok=True,parents=True)
with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
 for r,path in zip(rows,paths):(dest/(r['target']+'.output')).write_bytes(archive.extractfile(path).read())
print('fetched',len(rows),'certificate audit outputs')
