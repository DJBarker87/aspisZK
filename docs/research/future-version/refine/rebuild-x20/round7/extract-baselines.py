#!/usr/bin/env python3
"""Retain landing-record axiom evidence, including conflicting historical sets.
Failed receipt subtrees are excluded. No inferred/missing baseline is a pass.
"""
import importlib.util,re,json,gzip
from pathlib import Path
spec=importlib.util.spec_from_file_location('audit','docs/research/future-version/refine/rebuild-x20/tools/check_import_resolution.py');a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
t=a.Tree('ac47293cd0f8a503795a45c21b711a23f72e7fc2');out={};records={};rejected=[]
parser_spec=importlib.util.spec_from_file_location('printed_axioms',Path(__file__).parent.parent/'round5/printed_axioms.py');printed=importlib.util.module_from_spec(parser_spec);parser_spec.loader.exec_module(printed)
pat=re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
def add(name,axes,p,pointer,context,display_text=None):
 if any(x in axes for x in ['sorryAx','ofReduceBool']):return
 try:tokens=printed.parse(', '.join(axes) if display_text is None else display_text)
 except AssertionError as error:
  rejected.append(dict(record=p,pointer=pointer,declaration=name,display_text=display_text,raw_axiom_entries=axes,error=str(error)));return
 if any(t['name'] in ['sorryAx','ofReduceBool','Lean.ofReduceBool'] for t in tokens):
  rejected.append(dict(record=p,pointer=pointer,declaration=name,display_text=display_text,raw_axiom_entries=axes,error='Failed/forbidden-axiom historical display is not a landing baseline.'));return
 r=dict(record=p,pointer=pointer,axioms=sorted({t['name'] for t in tokens}),raw_axiom_entries=axes,display_tokens=tokens)
 if display_text is not None:r['display_text']=display_text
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
  h=v.get('source_sha256',v.get('source-sha256'))
  if h is None and isinstance(v.get('target'),str) and '.lean' in v['target']:h=v.get('sha256')
  if isinstance(h,str):
   matched=re.search(r'[0-9a-f]{64}',h)
   if matched:context['source_sha256']=matched[0]
  name=v.get('declaration',v.get('theorem',v.get('name')))
  axes=v.get('axioms')
  if isinstance(name,str) and isinstance(axes,list) and all(isinstance(x,str) for x in axes):add(name,axes,p,pointer,context)
  for k,x in v.items():
   if '.' in k and isinstance(x,list) and all(isinstance(y,str) for y in x) and ('AXIOM' in p.upper()):add(k,x,p,pointer+'/'+k,context)
   walk(x,p,pointer+'/'+str(k),context)
 elif isinstance(v,list):
  for i,x in enumerate(v):walk(x,p,pointer+'/'+str(i),context)
 elif isinstance(v,str):
  for m in pat.finditer(v):add(m[1],[] if m[2] is None else [m[2]],p,pointer,context,display_text='' if m[2] is None else m[2])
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
D=Path('docs/research/future-version/refine/rebuild-x20/round7')
with gzip.open(D/'landing-axioms.json.gz','wt') as f:json.dump(dict(revision=t.revision,records=records,declarations=out),f,sort_keys=True)
(D/'landing-axiom-rejected-displays.json').write_text(json.dumps(rejected,indent=2)+'\n')
print('declarations',len(out),'evidence rows',sum(map(len,out.values())),'records',len(records))
t.close()
