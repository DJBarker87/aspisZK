"""Status: target not yet established. cmp teeth before the inherited S3 job reaches its cmp loop."""
from pathlib import Path
import sys,subprocess,re
p=Path(sys.argv[1]);out=p/'plants/s3-before';out.mkdir(parents=True,exist_ok=True)
for kind,folder,pattern in [('digest','runs/s3/digests/digests-lean','*.digests'),('trace','runs/s3/trace-lean','*.trace')]:
 src=next(f for f in sorted((p/folder).glob(pattern)) if f.stat().st_size)
 data=src.read_bytes();ls=data.splitlines(True)
 if kind=='digest':
  i=len(ls)//2;at=ls[i].rfind(b'\t')+1;old=ls[i][at];ls[i]=ls[i][:at]+(b'0' if old!=48 else b'1')+ls[i][at+1:]
 else:
  i=next(i for i,l in enumerate(ls) if re.search(rb'\t.*[0-9a-f]',l));at=re.search(rb'[0-9a-f]',ls[i][ls[i].index(b'\t')+1:]).start()+ls[i].index(b'\t')+1;old=ls[i][at];ls[i]=ls[i][:at]+(b'0' if old!=48 else b'1')+ls[i][at+1:]
 dest=out/(kind+'.planted');dest.write_bytes(b''.join(ls))
 rc=subprocess.run(['cmp','-s',str(src),str(dest)]).returncode
 assert rc==1,(kind,rc)
 print('PLANT',kind,'changed output byte: cmp exit',rc,'reported; source',src.name,flush=True)
print('Status: target not yet established')
