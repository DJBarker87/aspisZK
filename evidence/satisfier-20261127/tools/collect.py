#!/usr/bin/env python3
"""Collect short sanitized ledgers. Raw host output is not a deliverable."""
import csv,pathlib,subprocess,os,sys,re
E=pathlib.Path(__file__).resolve().parents[1]
host=os.environ['BUILD_SSH']
labels=sys.argv[1:]
# Reading selected receipt files occurs in an admitted capped host scope.
remote='''import pathlib,sys
h=pathlib.Path.home();w=h/'project-offloads/satisfier-20261127/receipts'
for label in sys.argv[1:]:
 p=w/label/'ledger.tsv'
 if p.exists(): print(p.read_text(),end='')
'''
# Use a retained source script rather than placing receipt logic only on host.
rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
cmd=['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',host,
 'export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh"; systemd-run --user --scope --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 python3 - '+' '.join(labels)]
r=subprocess.run(cmd,input=remote,text=True,capture_output=True,check=True)
rows=list(csv.reader(r.stdout.splitlines(),delimiter='\t'))
rows=[x for x in rows if x and x[0]!='run']
assert all(len(x)==8 for x in rows)
old=E/'LEDGER.tsv';saved={}
if old.exists():
 for row in csv.DictReader(old.open(),delimiter='\t'):saved[row['run']]=list(row.values())
for row in rows:saved[row[0]]=row
with old.open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('run','target','exit','wall_seconds','peak_rss_kib','swap','source_revision','source_sha256'));w.writerows(saved[k] for k in sorted(saved))
print('Collected',len(rows),'receipts;',sum(k.startswith('j') for k in saved),'Lean invocations')
