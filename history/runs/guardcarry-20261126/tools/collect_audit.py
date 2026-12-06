#!/usr/bin/env python3
import csv,pathlib,re,sys
E=pathlib.Path(__file__).resolve().parents[1];t=sys.stdin.read();roots=list(csv.DictReader((E/'ROOTS.tsv').open(),delimiter='\t'));rows=[]
for r in roots:
 n=r['declaration'];p=re.compile(r'(?ms)^'+re.escape(n)+r'(?=\s|:).*?(?=^\''+re.escape(n)+r"' (?:depends on axioms:|does not depend on any axioms))")
 check=p.search(t);ax=re.search(r"'"+re.escape(n)+r"' (depends on axioms:\s*\[[^]]*\]|does not depend on any axioms)",t,re.S)
 rows.append((r['module'],n,'ok' if check and ax else 'unavailable',' '.join(check.group(0).split()) if check else '-', ' '.join(ax.group(1).split()) if ax else '-'))
with (E/'AUDIT-66.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','declaration','status','check_output','axioms']);w.writerows(rows)
print('audited',sum(r[2]=='ok' for r in rows),'of',len(rows))
