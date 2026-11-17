#!/usr/bin/env python3
"""Retain landing-record axiom evidence, including conflicting historical sets.
Failed receipt subtrees are excluded. No inferred/missing baseline is a pass.
"""
import importlib.util,re,json,gzip
from pathlib import Path
spec=importlib.util.spec_from_file_location('audit','docs/research/future-version/refine/rebuild-x20/tools/check_import_resolution.py');a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
t=a.Tree('726eedd279f5285538e9eda3f446117c5faabc04');out={};records={}
pat=re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
def add(name,axes,p,pointer,context):
 if any(x in axes for x in ['sorryAx','ofReduceBool']):return
 r=dict(record=p,pointer=pointer,axioms=sorted(set(axes)))
 for key in ['source_sha256','module','attempt','successful_attempt','source_file']:
  if key in context:r[key]=context[key]
 out.setdefault(name,[]).append(r)
def walk(v,p,pointer='',context=None):
 context={} if context is None else context
 if isinstance(v,dict):
  for r in [v,v.get('receipt',{}),v.get('receipts',{})]:
   if isinstance(r,dict):
    ex=r.get('exit',r.get('exit_code'))
    if ex is not None and str(ex).strip() not in ['0','None']:return
  context={**context,**{k:v[k] for k in ['source_sha256','module','attempt','successful_attempt','source_file'] if k in v}}
  name=v.get('declaration',v.get('theorem',v.get('name')))
  axes=v.get('axioms')
  if isinstance(name,str) and isinstance(axes,list) and all(isinstance(x,str) for x in axes):add(name,axes,p,pointer,context)
  for k,x in v.items():
   if '.' in k and isinstance(x,list) and all(isinstance(y,str) for y in x) and ('AXIOM' in p.upper()):add(k,x,p,pointer+'/'+k,context)
   walk(x,p,pointer+'/'+str(k),context)
 elif isinstance(v,list):
  for i,x in enumerate(v):walk(x,p,pointer+'/'+str(i),context)
 elif isinstance(v,str):
  for m in pat.finditer(v):add(m[1],[] if m[2] is None else [x.strip() for x in m[2].split(',') if x.strip()],p,pointer,context)
for p in sorted(t.paths):
 if not p.startswith(a.RECORD) or '/rebuild-x20/' in p or '/REBUILD-X20.' in p or not p.endswith(('.json','.json.gz','.md','.txt')):continue
 b=t.read(p)
 if p.endswith('.gz'):b=gzip.decompress(b)
 records[p]=a.sha(t.read(p))
 try:v=json.loads(b) if p.endswith(('.json','.json.gz')) else b.decode()
 except (ValueError,UnicodeDecodeError):continue
 walk(v,p)
for name,rows in out.items():
 unique={json.dumps(r,sort_keys=True):r for r in rows};out[name]=list(unique.values())
D=Path('docs/research/future-version/refine/rebuild-x20/round5')
with gzip.open(D/'landing-axioms-final.json.gz','wt') as f:json.dump(dict(revision=t.revision,records=records,declarations=out),f,sort_keys=True)
print('declarations',len(out),'evidence rows',sum(map(len,out.values())),'records',len(records))
t.close()
