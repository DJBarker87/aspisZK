#!/usr/bin/env python3
"""Shared phase identity and fail-closed object checks for the emission walk."""
import csv, hashlib, json, os, pathlib
W=pathlib.Path(os.environ['W'])
def table(n):return list(csv.DictReader((W/n).open(),delimiter='\t'))
ROWS={r['module']:r for r in table('EMISSION-MANIFEST.tsv')}
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def source(m):
    return W/ROWS[m]['host_source'] if m in ROWS else W/'src'/(m+'.lean')
def deps(m):
    return [d for d in ROWS[m]['imports'].split(',') if d in ROWS] if m in ROWS else [
        l.split()[1] for l in source(m).read_text().splitlines() if l.startswith('import ') and l.split()[1] in ROWS]
_CONTEXTS={}
def context(m):
    # The selected graph reaches depth 628: never recurse in Python here.
    stack=[(m,False)];active=set()
    while stack:
        d,finish=stack.pop()
        if d in _CONTEXTS:continue
        if not finish:
            assert d not in active,('import cycle',d)
            active.add(d);stack.append((d,True))
            stack.extend((x,False) for x in reversed(deps(d)) if x not in _CONTEXTS)
        else:
            sha=ROWS[d]['sha256'] if d in ROWS else digest(source(d))
            _CONTEXTS[d]=hashlib.sha256(json.dumps(['item29-with-switched-roots',d,sha,
                [(x,_CONTEXTS[x]) for x in deps(d)]],separators=(',',':')).encode()).hexdigest()
            active.remove(d)
    return _CONTEXTS[m]
def receipts():return [json.loads(p.read_text()) for p in (W/'receipts').glob('*/result.json')]
def matching(m,rs):
    return [r for r in rs if r['target']==m and r.get('context_sha256')==context(m)
            and r['source_sha256']==digest(source(m))]
def object_path(m,emission=True):return W/('objects-emission' if emission else 'objects')/pathlib.Path(*m.split('.')).with_suffix('.olean')
def check(m):
    rs=receipts();todo=[m];seen=set()
    while todo:
        d=todo.pop()
        if d in seen:continue
        seen.add(d)
        if d in ROWS:
            row=ROWS[d];assert digest(source(d))==row['sha256'],('source drift',d)
            if d!=m and row['cone']=='1':
                good=[r for r in matching(d,rs) if r['exit']==0];obj=object_path(d)
                assert good and obj.exists(),('EMISSION CONE FALLBACK FORBIDDEN',m,d)
                assert any(digest(obj)==r['object_sha256'] for r in good),('emission object drift',d)
            elif d!=m and row['layout_cone']=='1':
                good=[r for r in rs if not r.get('context_sha256') and r['target']==d and r['exit']==0
                      and r['source_sha256']==row['sha256']];obj=object_path(d,False)
                assert good and obj.exists(),('LAYOUT CONE FALLBACK FORBIDDEN',m,d)
                assert any(digest(obj)==r['object_sha256'] for r in good),('layout object drift',d)
        todo.extend(deps(d))
    return rs
