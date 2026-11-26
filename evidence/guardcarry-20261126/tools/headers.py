#!/usr/bin/env python3
import csv,hashlib,pathlib,re,subprocess
R=pathlib.Path(__file__).resolve().parents[3];E=R/'evidence/guardcarry-20261126';rows=list(csv.DictReader((E/'CARRY.tsv').open(),delimiter='\t'));out=[]
p=subprocess.Popen(['git','cat-file','--batch'],cwd=R,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
for r in rows:
 path=r['source_path'];p.stdin.write(('9148bce9487:'+path+'\n').encode());p.stdin.flush();h=p.stdout.readline().split();old=p.stdout.read(int(h[2]));assert p.stdout.read(1)==b'\n';new=(R/path).read_bytes()
 old=re.sub(rb'^import[^\n]*\n',b'',old,flags=re.M);new=re.sub(rb'^import[^\n]*\n',b'',new,flags=re.M)
 sha=lambda b:hashlib.sha256(b).hexdigest();out.append((r['module'],path,sha(old),sha(new),'same' if old==new else 'different'))
p.terminate()
with (E/'HEADERS.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','source_path','source_nonimport_sha256','current_nonimport_sha256','status']);w.writerows(out)
print('changed non-import bodies',sum(r[-1]!='same' for r in out))
