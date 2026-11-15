#!/usr/bin/env python3
"""Status: target not yet established. Exact comparison first; relocation separately."""
from pathlib import Path
import difflib,hashlib,json,re,sys
W=Path('/home/dombarker/project-offloads/future-version-20261111')
X=W/'x7f';old=W/'r2i/x7/runs/f75314f3394';new=X/'runs/f75314f3394';out=X/'comparison';out.mkdir()
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def diff(a,b,n):return ''.join(difflib.unified_diff(a.splitlines(True),b.splitlines(True),fromfile='R2I/'+n,tofile='X7F/'+n))
# Only literal root relocations; never normalise verdicts, counts, classes, or arbitrary hashes.
def reloc(s):
 for a,b in [(str(W/'r2i/x7'),'<DRIVER>'),(str(X/'trust-rehearsal'),'<DRIVER>/bin/trust'),(str(X/'bin'),'<DRIVER>/bin'),(str(X/'runs'),'<DRIVER>/runs'),(str(W/'r2i/src-f75314f3394'),'<SOURCE>'),(str(X/'src-f75314f3394'),'<SOURCE>')]:s=s.replace(a,b)
 return s
summary=['Status: target not yet established'];hashes=['program\tfile\tR2I sha256\tX7F sha256\tbyte identical']
for p in ['verifier','pool']:
 ns=json.loads((X/f'bin/fv_emit_cfg_{p}.json').read_text())['ns']
 for f in ['Funs.lean','Types.lean','FunsExternal_Template.lean','TypesExternal_Template.lean']:
  a=old/p/'aeneas/raw'/ns/f;b=new/p/'aeneas/raw'/ns/f
  hashes.append(f'{p}\t{f}\t{H(a)}\t{H(b)}\t{a.read_bytes()==b.read_bytes()}');assert a.read_bytes()==b.read_bytes()
 a=(old/p/'externals.tsv').read_text();b=(new/p/'externals.tsv').read_text()
 (out/f'externals-{p}.diff').write_text(diff(a,b,p+'/externals.tsv'))
 aa=a.splitlines();bb=b.splitlines();assert len(aa)==len(bb)
 changed=[]
 for i,(u,v) in enumerate(zip(aa,bb),1):
  if u==v:continue
  x,y=u.split('\t'),v.split('\t');assert x[:3]+x[4:]==y[:3]+y[4:]
  assert (x[3],y[3]) in [('runtime wrapper','return-data boundary (form 5)'),('CPI read boundary','return-data boundary (form 6)')]
  changed.append(i)
 assert len(changed)==1
 summary.append(f'{p} externals: only class column changes, line {changed[0]}')
(out/'lean-hashes.tsv').write_text('\n'.join(hashes)+'\n')
pairs=[(old/p/'charon/out.llbc',new/p/'charon/out.llbc') for p in ['verifier','pool']] + [(W/'r2i/x7/bin/fv_emit_rac_reasons.py',X/'bin/fv_emit_rac_reasons.py')]
for n in ['gates/x-lib/src/emissions.tsv','gates/x-lib/run/emissions.tsv','gates/x-lib/run/pos-dep/whole/aeneas/raw/AspisY2Dep/Funs.lean','gates/x-lib/run/pos-dep/whole/aeneas/raw/AspisY2Dep/Types.lean']:
 a,b=old/n,new/n
 assert reloc(a.read_text())==reloc(b.read_text()), n
 pairs.append((a,b))
provenance={H(a):H(b) for a,b in pairs}
(out/'provenance-hashes.tsv').write_text('R2I sha256\tX7F sha256\tR2I input\tX7F input\n'+'\n'.join(f'{H(a)}\t{H(b)}\t{a}\t{b}' for a,b in pairs)+'\n')
def prov(s):
 s=reloc(s)
 for a,b in provenance.items():s=s.replace(a,b)
 return s
def outcome(s,n):
 s=prov(s)
 if n.endswith('/native/exit.txt'):
  s=re.sub(r' peak_kb \d+ wall \S+', '', s)
 elif n=='gates/x-lib/run/steps.tsv':
  s='\n'.join('\t'.join(l.split('\t')[:2]) for l in s.splitlines())+'\n'
 elif n=='gates/x-lib/run/table.tsv':
  s='\n'.join('\t'.join('NOT EVALUATED: object file (truncated relocated path)' if c.startswith("NOT EVALUATED: object file '") else c for c in l.split('\t')) for l in s.splitlines())+'\n'
 return s
raw=[];norm=[];verdict=[];outcomes=[];unexpected=[];inventory=['file\texact identical\trelocation identical']
# Every text gate report recursively, including teeth; keep differing lines verbatim.
A={str(p.relative_to(old/'gates')) for p in (old/'gates').rglob('*') if p.is_file() and not any(x=='target' or x.startswith('target-') for x in p.relative_to(old/'gates').parts) and p.suffix in ['.txt','.tsv','.json','.sha256']}
B={str(p.relative_to(new/'gates')) for p in (new/'gates').rglob('*') if p.is_file() and not any(x=='target' or x.startswith('target-') for x in p.relative_to(new/'gates').parts) and p.suffix in ['.txt','.tsv','.json','.sha256']}
for n in ['gates.txt','steps/tables-verifier.log','steps/tables-pool.log']+['gates/'+p for p in sorted(A|B)]:
 a=(old/n).read_text() if (old/n).exists() else '<ABSENT>\n';b=(new/n).read_text() if (new/n).exists() else '<ABSENT>\n'
 inventory.append(f'{n}\t{a==b}\t{reloc(a)==reloc(b)}')
 if n.startswith('gates') and outcome(a,n)!=outcome(b,n):unexpected.append(n)
 outcomes.append(diff(outcome(a,n),outcome(b,n),n))
 raw.append(diff(a,b,n));norm.append(diff(reloc(a),reloc(b),n));verdict.append(diff(prov(a),prov(b),n))
(out/'after-outcome-comparison.diff').write_text(''.join(outcomes))
(out/'after-explicit-provenance.diff').write_text(''.join(verdict))
(out/'all-differing-lines.diff').write_text(''.join(raw));(out/'after-relocation.diff').write_text(''.join(norm));(out/'report-inventory.tsv').write_text('\n'.join(inventory)+'\n')
a=(old/'gates.txt').read_text();b=(new/'gates.txt').read_text()
summary += [f'gates.txt exact identical: {a==b}',f'gates.txt after literal relocation: {reloc(a)==reloc(b)}',f'gate reports compared: {len(A|B)}',f'report file inventory equal: {A==B}']
(out/'summary.txt').write_text('\n'.join(summary)+'\n');print('\n'.join(summary))

(out/'unexpected-report-differences.txt').write_text('Status: target not yet established\n'+'\n'.join(unexpected)+'\n')
assert A==B, 'gate report inventory changed'
assert not unexpected, unexpected
