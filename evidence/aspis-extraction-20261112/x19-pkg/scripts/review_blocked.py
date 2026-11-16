#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
# Usage through fv_slot.sh: review_blocked.py W OUT PREVIOUS
import pathlib,sys,subprocess
import package
w,out,previous=map(pathlib.Path,sys.argv[1:4]); scripts=pathlib.Path(__file__).parent
audit=pathlib.Path(str(previous)+'-work')/'dump'
subprocess.run([sys.executable,str(scripts/'package.py'),str(w),str(out),str(audit)],check=True)
subprocess.run([sys.executable,str(scripts/'smoke.py'),str(out)],check=True)
rows=[]
for p in sorted((out/'src').rglob('*.lean')):
 q=previous/p.relative_to(out)
 assert p.read_bytes()==q.read_bytes(), 'native source changed: '+str(p)
 rows.append(package.sha(p.read_bytes())+'  '+str(p.relative_to(out)))
(out/'native-source-reuse.sha256').write_text('\n'.join(rows)+'\n')
assert 'NativePlant 1' in (previous/'native/exits.tsv').read_text()
plant=(previous/'native/NativePlant.log').read_text()
assert 'X19_planted_missing_constant' in plant and ': error' in plant
joint=(previous/'native/JointSmoke.log').read_text()
assert "environment already contains 'instDiscriminantPoolV1PairForestTerminalStatementV1Isize'" in joint
(out/'native-status.txt').write_text('Status: target not yet established\nNative plant FIRED on missing constant.\nNative individual programs PASS (reused final01, all source bytes identical).\nNative joint FAIL (reused final01).\nAxioms plant and real NOT RUN: joint environment unavailable.\nNo installable result.\n')
data,inputs=package.load(w,audit); shared,_=package.decide(data)
print(package.gates(data,shared,out))
with (out/'final.sha256').open('w') as f:
 for p in sorted(out.rglob('*')):
  if p.is_file() and p.name!='final.sha256': f.write(package.sha(p.read_bytes())+'  '+str(p.relative_to(out))+'\n')
