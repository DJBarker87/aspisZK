#!/usr/bin/env python3
"""Pin referenced library sources/objects without compiling or copying caches."""
import difflib,hashlib,json,os,pathlib,resource,time
start=time.monotonic();w=pathlib.Path(os.environ['W']);base=pathlib.Path.home()/'project-offloads/future-version-20261111';old=base/'x3/aeneas-src/backends/lean';new=base/'x20/aeneas-lib';objects=base/'x20/aeneas-objs'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
manifest=json.loads((old/'lake-manifest.json').read_text());mathlib=next(p['rev'] for p in manifest['packages'] if p['name']=='mathlib');assert mathlib=='9d581dfff2e41de989072ea63abf3daf69311520'
paths=['Aeneas/Data/Discriminant.lean'];rows=[]
for rel in paths:
 op=old/rel;np=new/rel
 rows.append(dict(kind='source',path='x20/aeneas-lib/'+rel,sha256=digest(np),baseline_path='x3/aeneas-src/backends/lean/'+rel,baseline_sha256=digest(op),diff=''.join(difflib.unified_diff(op.read_text().splitlines(True),np.read_text().splitlines(True),fromfile='x3/'+rel,tofile='x20/'+rel))))
for rel in ['Aeneas.olean','Aeneas/Data/Discriminant.olean']:
 rows.append(dict(kind='object',path='x20/aeneas-objs/'+rel,sha256=digest(objects/rel),baseline_path='',baseline_sha256='',diff=''))
rows.append(dict(kind='mathlib_manifest',path='x3/aeneas-src/backends/lean/lake-manifest.json',sha256=digest(old/'lake-manifest.json'),baseline_path='',baseline_sha256='',diff='Mathlib '+mathlib))
usage=resource.getrusage(resource.RUSAGE_SELF)
r=dict(run='metadata-library-1',target='LIBRARY_SNAPSHOT',exit=0,wall_seconds=round(time.monotonic()-start,3),peak_rss_kib=usage.ru_maxrss,swap=usage.ru_nswap,source_revision=(w/'SOURCE_REVISION').read_text().strip(),source_sha256=digest(pathlib.Path(__file__)),command='turn.sh; systemd-run --user --scope MemoryHigh=1G MemoryMax=2G MemorySwapMax=0 python3 $W/tools/library_snapshot.py')
print(json.dumps(dict(library=rows,receipt=r)))
