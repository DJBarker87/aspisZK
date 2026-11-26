#!/usr/bin/env python3
"""Exercise stale-object rejection without invoking Lean or touching host objects."""
import csv,hashlib,json,os,pathlib,subprocess,sys,tempfile
core=pathlib.Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory(prefix='rootswitch-guard-preflight-') as tmp:
    w=pathlib.Path(tmp);(w/'src').mkdir();(w/'receipts').mkdir();(w/'objects').mkdir();(w/'objects-emission').mkdir()
    rows=[]
    for m,imports,cone,layout in [('Root','New,Old','1','1'),('New','','1','0'),('Old','','0','1')]:
        b=('import '+imports.replace(',','\nimport ')+'\n' if imports else '-- fixture\n').encode()
        (w/'src'/(m+'.lean')).write_bytes(b)
        rows.append(dict(module=m,imports=imports,cone=cone,layout_cone=layout,sha256=sha(b),host_source='src/'+m+'.lean'))
    with (w/'EMISSION-MANIFEST.tsv').open('w') as f:
        cw=csv.DictWriter(f,list(rows[0]),delimiter='\t');cw.writeheader();cw.writerows(rows)
    env=dict(os.environ,W=str(w),PYTHONPATH=str(core))
    def run(code):return subprocess.run([sys.executable,'-c',code],env=env,capture_output=True,text=True)
    def receipt(m,emission,context=''):
        p=w/'receipts'/m;p.mkdir(exist_ok=True);obj=w/('objects-emission' if emission else 'objects')/(m+'.olean');obj.write_bytes(b'fixture object')
        r=dict(run=m,target=m,exit=0,source_sha256=rows[['Root','New','Old'].index(m)]['sha256'],object_sha256=sha(obj.read_bytes()))
        if emission:r['context_sha256']=context or run('from emission_core import context;print(context("'+m+'"))').stdout.strip()
        (p/'result.json').write_text(json.dumps(r))
    receipt('Old',False)
    # A prior layout object for an emission-cone dependency is insufficient.
    receipt('New',False)
    r=run('from emission_core import check;check("Root")');assert r.returncode and 'EMISSION CONE FALLBACK FORBIDDEN' in r.stderr
    receipt('New',True,context='stale')
    r=run('from emission_core import check;check("Root")');assert r.returncode and 'EMISSION CONE FALLBACK FORBIDDEN' in r.stderr
    receipt('New',True)
    r=run('from emission_core import check;check("Root")');assert not r.returncode,r.stderr
    (w/'objects-emission/New.olean').write_bytes(b'drift')
    r=run('from emission_core import check;check("Root")');assert r.returncode and 'emission object drift' in r.stderr
    receipt('New',True);(w/'objects/Old.olean').write_bytes(b'drift')
    r=run('from emission_core import check;check("Root")');assert r.returncode and 'layout object drift' in r.stderr
    # A 700-module fixture exceeds the real import depth and must stay iterative.
    deep=[]
    for i in range(700):
        m='Depth'+str(i);deep.append(dict(module=m,imports='Depth'+str(i-1) if i else '',cone='1',layout_cone='0',sha256='0'*64,host_source='unused'))
    with (w/'EMISSION-MANIFEST.tsv').open('w') as f:
        cw=csv.DictWriter(f,list(deep[0]),delimiter='\t');cw.writeheader();cw.writerows(deep)
    r=run('from emission_core import context;assert len(context("Depth699"))==64');assert not r.returncode,r.stderr
print('PASS: old-cone fallback, stale-context receipt, emission object drift and layout object drift rejected; matched overlay and 700-module depth accepted; no Lean called')
