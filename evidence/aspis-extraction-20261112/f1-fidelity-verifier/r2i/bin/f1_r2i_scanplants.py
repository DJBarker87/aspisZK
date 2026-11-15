"""Status: target not yet established. Classifier plants before S2 reaches its classification."""
from pathlib import Path
import sys,importlib.util
p=Path(sys.argv[1]);spec=importlib.util.spec_from_file_location('scan',p/'bin/f1_scan_classify.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
src=next((p/'runs/s3/digests/digests-rust').glob('transfer-none*.digests'));ls=src.read_text().splitlines();calls=[(l.split('\t')[0].split(','),l.split('\t')[1]) for l in ls];s=m.find_pairs(calls);assert s is not None
out=p/'plants/scan';out.mkdir(parents=True,exist_ok=True)
for tag,i,expected in [('next-input',s+16,'MISMATCH'),('advance-output',s+1,'no')]:
 rows=list(ls);a,b=rows[i].split('\t')
 if tag=='next-input':a=('0' if a[0]!='0' else '1')+a[1:]
 else:b=('0' if b[0]!='0' else '1')+b[1:]
 rows[i]=a+'\t'+b;f=out/(tag+'.digests');f.write_text('\n'.join(rows)+'\n');r=m.classify(str(f));assert expected in r,r;print('PLANT',tag,'reported as',expected)
real=m.classify(str(src));assert real[1]=='yes' and real[6]=='ok';print('REAL scan control selected state matches next input')
