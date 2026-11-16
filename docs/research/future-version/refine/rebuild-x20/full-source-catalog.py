from pathlib import Path
import subprocess,hashlib,json,collections,time
D=Path('/tmp/rebuild-x20');ls=subprocess.check_output(['git','ls-files','-s','*.lean']).decode().splitlines();byoid=collections.defaultdict(list)
for l in ls:
 info,p=l.split('\t',1);byoid[info.split()[1]].append(p)
proc=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE);bysha=collections.defaultdict(list);total=0
for oid,paths in byoid.items():
 proc.stdin.write((oid+'\n').encode());proc.stdin.flush();hdr=proc.stdout.readline();n=int(hdr.split()[2]);b=proc.stdout.read(n);assert len(b)==n;assert proc.stdout.read(1)==b'\n';total+=n;bysha[hashlib.sha256(b).hexdigest()]+=paths
proc.stdin.close();proc.wait();missing=json.loads((D/'source-plan.json').read_text())['missing'];matches=[]
for r in missing:
 for h in r['host']:
  if h['sha256'] in bysha:matches.append(dict(module=r['module'],host=h,committed=bysha[h['sha256']]))
report=dict(tracked_lean_files=len(ls),unique_blobs=len(byoid),bytes_hashed=total,alias_matches=matches)
(D/'full-source-catalog-check.json').write_text(json.dumps(report,indent=2));(D/'committed-lean-sha256.json').write_text(json.dumps(bysha));print(report)
