"""Status: target not yet established. Collect F1B receipts and finite-run evidence."""
from pathlib import Path
import sys,shutil,hashlib,json
w=Path(sys.argv[1]);d=w/'f1/r2ib';o=d/'results';rr=o/'receipts';rr.mkdir(exist_ok=True)
rows=['Status: target not yet established','attempt\texit\twall\tpeak RSS KiB\tswaps\tcgroup peak B\tcap\targv']
for r in sorted((w/'receipts').glob('F1B-*')):
 if not (r/'exit').exists():continue
 dst=rr/r.name
 if dst.exists():shutil.rmtree(dst)
 shutil.copytree(r,dst)
 vals={}
 for l in (r/'time.log').read_text().splitlines():
  if ': ' in l:
   k,v=l.strip().rsplit(': ',1);vals[k]=v
 rows.append('\t'.join([r.name,(r/'exit').read_text().strip(),vals.get('Elapsed (wall clock) time (h:mm:ss or m:ss)','?'),vals.get('Maximum resident set size (kbytes)','?'),vals.get('Swaps','?'),(r/'cgroup_memory_peak').read_text().strip(),(r/'slot.txt').read_text().splitlines()[-1],' '.join((r/'argv.txt').read_text().splitlines())]))
(o/'host-attempts.tsv').write_text('\n'.join(rows)+'\n')
for n in ['compile.tsv','link.tsv','closure.tsv','f1run.sha256']:
 p=d/'build'/n
 if p.exists():shutil.copy2(p,o/n)
if (o/'compile-logs').exists():shutil.rmtree(o/'compile-logs')
shutil.copytree(d/'build/logs',o/'compile-logs')
for n in ['s1','svm']:
 src=d/'runs'/n;dst=o/'runs'/n
 if dst.exists():shutil.rmtree(dst)
 if src.exists():shutil.copytree(src,dst)
# Full digest logs are small for nine inputs; preserve them without filtering.
files=[]
for root in [d/'bin',d/'pkg',d/'rust',d/'runs',d/'build/src']:
 for p in sorted(root.rglob('*')):
  if p.is_file() and '__pycache__' not in p.parts:files.append(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(d)))
(o/'host-files.sha256').write_text('\n'.join(files)+'\n')
inputs=[]
for label in ['r2i/x7/runs/f75314f3394','r2ib/x7/runs/d634ff96a62']:
 base=w/label/'verifier'
 inputs += [base/'externals.tsv']+list((base/'aeneas/raw/AspisX1').glob('*.lean'))
inputs += [w/'r2ib/out/deployable-d634ff96a62/artifacts/aspis_r1_cost_probe_program.so',w/'r2ib/out/pool-d634ff96a62/artifacts/aspis_pool.so',w/'f1/r2i/native/f1_svm',d/'build/f1run',d/'native/f1_host']
inputs += list((w/'f1/fixtures/program').glob('*.f1px'))+list((w/'f1/fixtures/program').glob('*.clock'))+[w/'f1/fixtures/program/program-fixtures.json']
(o/'inputs.sha256').write_text('\n'.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p) for p in inputs)+'\n')
shutil.copy2(w/'f1/fixtures/program/program-fixtures.json',o/'program-fixtures.json')
print('\n'.join(rows))
