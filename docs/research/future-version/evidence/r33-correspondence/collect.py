import hashlib,json,pathlib,re
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
L=pathlib.Path('/home/dombarker/project-offloads/codex-cx-replay-l187-20261109')
hashfile=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
sdirs=[W/'r33/src',W/'x3/aspis-lib6',W/'x3/chain4-trimmed',W/'x3/trimmed4',L/'src']
odirs=[W/'r33/out',W/'x3/map4-old/out',W/'x3/l187-carried4',L/'base_ref']
modules=set(); todo=['AspisR33Correspondence']; imports={}
while todo:
    m=todo.pop()
    if m in modules:continue
    modules.add(m)
    p=next((d/(m+'.lean') for d in sdirs if (d/(m+'.lean')).exists()),None)
    ims=re.findall(r'^import (\S+)',p.read_text(),re.M) if p else []
    imports[m]=ims
    todo += [i for i in ims if i.startswith('AspisR33')]
names=modules.union(*(set(x) for x in imports.values()))
inputs={}
for m in sorted(names):
    src=next((d/(m+'.lean') for d in sdirs if (d/(m+'.lean')).exists()),None)
    obj=next((d/(m+'.olean') for d in odirs if (d/(m+'.olean')).exists()),None)
    inputs[m]={'source':str(src),'source_sha256':hashfile(src) if src else None,
               'object':str(obj),'object_sha256':hashfile(obj) if obj else None}
receipts={d.name:{p.name:p.read_text(errors='replace') for p in d.iterdir() if p.is_file()}
    for d in sorted((W/'receipts').glob('R33NV-*'))}
scripts={str(p):{'sha256':hashfile(p),'text':p.read_text()} for p in
    [W/'fv_slot.sh',W/'r33/compile.sh',W/'r33/collect-nv.py']}
print(json.dumps({'source_revision':'cd932a54f41da7f2f3243a522fd50ed2eac1c610',
 'r6_source_commit':'8a493a87b55966aa2bcc16ec0348d874dbd14f15',
 'direct_imports':imports,'inputs':inputs,'receipts':receipts,'scripts':scripts},indent=2))
