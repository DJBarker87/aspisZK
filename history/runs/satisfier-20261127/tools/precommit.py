#!/usr/bin/env python3
"""Check staged lane scope and private-path exclusions before committing."""
import os,pathlib,re,subprocess
paths=subprocess.check_output(['git','diff','--cached','--name-only','--diff-filter=ACMR'],text=True).splitlines()
private=[]
if os.environ.get('BUILD_SSH'):
 private += [x.encode() for x in os.environ['BUILD_SSH'].split('@')]
for p in paths:
 assert p.startswith('evidence/satisfier-20261127/'),p
 if p.endswith('.lean'):assert p.startswith('evidence/satisfier-20261127/lean/'),p
 b=subprocess.check_output(['git','show',':'+p])
 assert len(b)<=20*1024**2,p
 assert not re.search(rb'/(?:home|Users)/[A-Za-z0-9_.-]+',b),p
 assert all(x not in b for x in private if x),p
print('Staged scope and privacy scan passed:',len(paths),'files')
