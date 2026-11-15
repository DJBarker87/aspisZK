#!/usr/bin/env python3
"""Status: target not yet established. Compare the full deployed test outcomes
against the previous round run, including all historical failures.
"""
import re,sys
from pathlib import Path
def load(p):
 return dict(re.findall(r'^test (\S+) \.\.\. (ok|FAILED|ignored)$',Path(p).read_text(),re.M))
a,b=map(load,sys.argv[1:]);assert len(a)==107,a
plant=b.copy();key=next(iter(a));plant[key]='FAILED' if a[key]!='FAILED' else 'ok'
assert a!=plant
assert a==b,{'missing':sorted(set(a)-set(b)),'added':sorted(set(b)-set(a)),'changed':[k for k in a.keys()&b.keys() if a[k]!=b[k]]}
print('Status: target not yet established');print('outcomes identical',len(b),'historical failures',sum(v=='FAILED' for v in b.values()),'changed-outcome plant rejected')
