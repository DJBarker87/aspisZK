# Run on the pinned host; stdout is a JSON evidence bundle. Read-only except
# for caller redirection under W/r33 or the local evidence directory.
import hashlib,json,pathlib,re
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
L=pathlib.Path('/home/dombarker/project-offloads/codex-cx-replay-l187-20261109')
hashfile=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules=json.loads((W/'r33/part2-modules.json').read_text())
source_dirs=[W/'r33/src',W/'x3/aspis-lib6',W/'x3/chain4-trimmed',W/'x3/trimmed4',L/'src']
object_dirs=[W/'r33/out',W/'x3/map4-old/out',W/'x3/l187-carried4',L/'base_ref']
imports={m:re.findall(r'^import (\S+)',(W/'r33/src'/f'{m}.lean').read_text(),re.M) for m in modules}
inputs={}
for m in sorted(set(modules).union(*(set(ms) for ms in imports.values()))):
    src=next((d/(m+'.lean') for d in source_dirs if (d/(m+'.lean')).exists()),None)
    obj=next((d/(m+'.olean') for d in object_dirs if (d/(m+'.olean')).exists()),None)
    inputs[m]={'source':str(src),'source_sha256':hashfile(src) if src else None,
               'object':str(obj),'object_sha256':hashfile(obj) if obj else None}
receipts={}
for d in sorted((W/'receipts').glob('R33-2d-*')):
    if re.search(r'R33-2d-(cleanrun|cleanfacts|cleantag|cleanwords|acceptance-link|failure|cleanjoin|joined|numeric|model|audit-part2|constant-walk|replay)',d.name):
        receipts[d.name]={p.name:p.read_text(errors='replace') for p in d.iterdir() if p.is_file()}
scripts={str(p):{'sha256':hashfile(p),'text':p.read_text()} for p in
         [W/'fv_slot.sh',W/'r33/compile.sh',W/'r33/replay-2d.sh',W/'r33/focused-assembly.sh',W/'r33/focused-assembly-tail.sh',W/'r33/collect-part2.py'] if p.exists()}
classification=W/'lean-src/headline-iii.txt'
print(json.dumps({'base_revision':'00eb674c3dfdcf2b7d1fd35b4b371502d12b13f3',
 'accepted_prefix_revision':'3d2c623e48a','r6_source_commit':'8a493a87b55966aa2bcc16ec0348d874dbd14f15',
 'new_modules':modules,'direct_imports':imports,'inputs':inputs,'scripts':scripts,'receipts':receipts,
 'two_transaction_classification':{'source':str(classification),'sha256':hashfile(classification),'text':classification.read_text()}},indent=2))
