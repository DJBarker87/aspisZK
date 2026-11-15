#!/usr/bin/env python3
"""Status: target not yet established. Enforce unchanged warning inventory/offsets."""
import csv, io, sys
from pathlib import Path

def validate(text):
    rows=list(csv.DictReader(io.StringIO('\n'.join(l for l in text.splitlines() if not l.startswith('#'))),delimiter='\t'))
    for program, expected in [('verifier',34),('pool',28)]:
        selected=[r for r in rows if r['program']==program]
        assert len(selected)==expected,(program,len(selected),expected)
        assert len({r['function'] for r in selected})==expected,'duplicate warning function'
        for r in selected:
            assert r['status']=='same' and r['reference offset']==r['candidate offset'],r
text=Path(sys.argv[1]).read_text()
lines=text.splitlines()
# Both plants run through the same validator before the actual table.
for kind in ['larger','new']:
    planted=lines.copy()
    fields=planted[1].split('\t')
    if kind=='larger':
        fields[3]=str(int(fields[2])+8);fields[4]='larger';planted[1]='\t'.join(fields)
    else:
        fields[1]+='::planted';fields[2]='-';fields[4]='new';planted.insert(2,'\t'.join(fields))
    try: validate('\n'.join(planted))
    except AssertionError: print(kind+' warning plant: rejected')
    else: raise AssertionError(kind+' plant escaped')
validate(text)
print('Status: target not yet established')
print('gate (R2IB-stack-exact): pass (verifier 34, Pool 28; all offsets equal)')
