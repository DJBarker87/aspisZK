#!/usr/bin/env python3
"""Fetch raw receipts in memory only; write one sanitized ledger and selected audits."""
import csv, io, os, pathlib, re, subprocess, sys
E=pathlib.Path('evidence/clean-20261126')
labels=sys.argv[1:]
if not all(re.fullmatch(r'j[0-9]+',x) for x in labels): raise ValueError('bad label')
ssh=['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',os.environ['BUILD_SSH']]
# The first source export used a deployment label. This is its exact archive revision.
revisions={'pass02':'70c78dcd459'}
rows=[]; audits=[]
for label in labels:
 base='project-offloads/clean-20261126/receipts/'+label+'/'
 result=subprocess.run(ssh+['cat '+base+'ledger.tsv'],text=True,capture_output=True,check=True)
 row=list(csv.DictReader(io.StringIO(result.stdout),delimiter='\t'))[0]
 row['source_revision']=revisions.get(row['source_revision'],row['source_revision'])
 rows.append(row)
 if row['exit']=='0':
  output=subprocess.run(ssh+['cat '+base+'output'],text=True,capture_output=True,check=True).stdout
  # Drop launcher metadata; the remainder consists solely of Lean declaration checks/axioms.
  output='\n'.join(x for x in output.splitlines() if not x.startswith('Running as unit:'))
  if re.search(r'/(?:home|Users)/', output) or os.environ['BUILD_SSH'] in output: raise ValueError('unsafe audit text')
  audits.append((label,output.strip()))
with (E/'LEDGER.tsv').open('w') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
with (E/'AUDIT-CHECKS.txt').open('w') as f:
 f.write('\n\n'.join(label+'\n'+audit for label,audit in audits)+'\n')
print(f'collected {len(rows)} Lean receipts; {sum(r["exit"]=="0" for r in rows)} successful')
