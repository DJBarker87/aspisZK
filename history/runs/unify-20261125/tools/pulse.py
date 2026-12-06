#!/usr/bin/env python3
"""Read consolidated local receipts without recompiling or changing evidence."""
import collections,csv,pathlib
e=pathlib.Path('evidence/unify-20261125')
def table(name):return list(csv.DictReader((e/name).open(),delimiter='\t'))
manifest={r['module']:r for r in table('MANIFEST.tsv')};ledger=table('LEDGER.tsv');latest={r['target']:r for r in ledger}
states={m:('compiled' if latest[m]['exit']=='0' else 'failed') for m in manifest if m in latest and latest[m]['source_sha256']==manifest[m]['sha256']}
while True:
 new={m:'blocked' for m,r in manifest.items() if m not in states and any(states.get(d) in ('failed','blocked') for d in r['imports'].split(','))}
 if not new:break
 states.update(new)
counts=collections.Counter(states.values())
print('modules',len(manifest),'compiled',counts['compiled'],'failed',counts['failed'],'blocked',counts['blocked'],'pending',len(manifest)-len(states))
for m,s in states.items():
 if s=='failed':print('FAIL',m,latest[m]['run'])
print('last',ledger[-1]['run'],ledger[-1]['target'],'exit',ledger[-1]['exit'])
