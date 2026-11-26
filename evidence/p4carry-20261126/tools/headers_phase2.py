#!/usr/bin/env python3
"""Stronger-than-header check while carried edits consist only of imports."""
import csv,hashlib,pathlib,re,subprocess
R=pathlib.Path(__file__).resolve().parents[3];E=R/'evidence/p4carry-20261126'
rows=[r for r in csv.DictReader((E/'CLOSURE-2.tsv').open(),delimiter='\t') if r['kind']=='carry'];proc=subprocess.Popen(['git','cat-file','--batch'],cwd=R,stdin=subprocess.PIPE,stdout=subprocess.PIPE);out=[]
for r in rows:
 p=r['path'];proc.stdin.write(('117e571c4ec:'+p+'\n').encode());proc.stdin.flush();h=proc.stdout.readline().split();old=proc.stdout.read(int(h[2]));assert proc.stdout.read(1)==b'\n';new=(R/p).read_bytes()
 old=re.sub(rb'^import[^\n]*\n',b'',old,flags=re.M);new=re.sub(rb'^import[^\n]*\n',b'',new,flags=re.M)
 out.append((r['module'],p,hashlib.sha256(old).hexdigest(),hashlib.sha256(new).hexdigest(),'same' if old==new else 'different'))
proc.terminate()
with (E/'HEADERS-2.tsv').open('w',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','source_path','source_nonimport_sha256','current_nonimport_sha256','status'));w.writerows(out)
print('changed non-import bodies:',sum(x[-1]!='same' for x in out))
