#!/usr/bin/env python3
"""Host-only: register added support modules without copying shared objects."""
import pathlib,csv,re
L=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111/p0/bind')
p=L/'records/impact.tsv';rows=list(csv.DictReader(p.open(),delimiter='\t'));fields=list(rows[0]);by={r['module']:r for r in rows}
for src in (L/'src').rglob('*.lean'):
 m=str(src.relative_to(L/'src'))[:-5].replace('/','.')
 if m.startswith('Bind') and m not in ['BindRawDecodeCounterexample','BindRecordedGates','BindRecordedTeeth','BindRound3Audit','BindCorrectedTopAudit','BindClosureStatementAudit']:continue
 if m not in by:
  r=dict.fromkeys(fields,'');r.update(module=m,Core_import='round3-support',source=str(src));rows.append(r);by[m]=r
 by[m]['imports']=','.join(re.findall(r'^import (\S+)',src.read_text(),re.M))
q=p.with_suffix('.tsv.new')
with q.open('w') as f:
 w=csv.DictWriter(f,fieldnames=fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
q.replace(p)
