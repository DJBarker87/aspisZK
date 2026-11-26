#!/usr/bin/env python3
"""Compare non-import bodies after normalizing the recorded proof-only width edit."""
import csv,hashlib,pathlib,re,subprocess
R=pathlib.Path(__file__).resolve().parents[3];E=R/'evidence/p4carry-20261126'
rows=[r for r in csv.DictReader((E/'CLOSURE-2.tsv').open(),delimiter='\t') if r['kind']=='carry'];proc=subprocess.Popen(['git','cat-file','--batch'],cwd=R,stdin=subprocess.PIPE,stdout=subprocess.PIPE);out=[]
for r in rows:
 p=r['path'];proc.stdin.write(('117e571c4ec:'+p+'\n').encode());proc.stdin.flush();h=proc.stdout.readline().split();old=proc.stdout.read(int(h[2]));assert proc.stdout.read(1)==b'\n';new=(R/p).read_bytes()
 if r['module'] in ('AspisPrivacyCertificate63_70iw','AspisPrivacyCertificate63_70jh','AspisPrivacyCertificate63_70kj'):
  a=b'have len : e.1.2.length = 65 := shape.1'; b=b'have len : e.1.2.length = 66 := shape.1'
  assert old.count(a)==1 and new.count(b)==1; old=old.replace(a,b)
 if r['module']=='AspisPrivacyCertificate63_70kk':
  a=b'have len : (nativeTreeAddress36s s0.publicInput H d tree l idx).length = 65 := (shape H d).1'; b=a.replace(b'= 65',b'= 66')
  assert old.count(a)==1 and new.count(b)==1; old=old.replace(a,b)
 old=re.sub(rb'^import[^\n]*\n',b'',old,flags=re.M);new=re.sub(rb'^import[^\n]*\n',b'',new,flags=re.M)
 out.append((r['module'],p,hashlib.sha256(old).hexdigest(),hashlib.sha256(new).hexdigest(),'same' if old==new else 'different'))
proc.terminate()
with (E/'HEADERS-2.tsv').open('w',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','source_path','source_nonimport_sha256','current_nonimport_sha256','status'));w.writerows(out)
print('changed non-import bodies:',sum(x[-1]!='same' for x in out))
