#!/usr/bin/env python3
"""Status: target not yet established. Lossless compression of source archives
and completed trace artifacts only. No private wallet/account key paths.
"""
import csv,gzip,hashlib,os
from pathlib import Path
w=Path('/home/dombarker/project-offloads/future-version-20261111/r2i')
paths=list(w.glob('source-*.tar'))+[w/'results/sequence-1/sequence.json']+list((w/'results/f3-1').glob('*/runs.json'))+list((w/'results/litesvm-1').glob('*/*.fixture'))
rows=[]
for p in paths:
 raw=p.read_bytes();digest=hashlib.sha256(raw).hexdigest()
 assert hashlib.sha256(raw+b'R2I_PLANT').hexdigest()!=digest
 out=Path(str(p)+'.gz');new=Path(str(out)+'.new')
 with new.open('wb') as f:
  with gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0) as z:z.write(raw)
 assert hashlib.sha256(gzip.decompress(new.read_bytes())).hexdigest()==digest
 os.replace(new,out)
 rows.append(['Status: target not yet established',str(p),digest,len(raw),str(out),hashlib.sha256(out.read_bytes()).hexdigest(),out.stat().st_size])
 p.unlink()
with (w/'results/compressed.tsv').open('w') as f:
 c=csv.writer(f,delimiter='\t',lineterminator='\n');c.writerow(['status','original','original_sha256','original_bytes','compressed','compressed_sha256','compressed_bytes']);c.writerows(rows)
print('Status: target not yet established');print('files',len(rows),'bytes reclaimed',sum(r[3]-r[6] for r in rows))
