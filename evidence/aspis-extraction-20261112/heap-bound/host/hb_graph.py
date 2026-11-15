# Status: target not yet established
import json,sys,re,collections,hashlib
from pathlib import Path
j=json.load(open(sys.argv[1]));t=j['translated'];out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
def name(n):return '::'.join(v['Ident'][0] if 'Ident' in v else '{impl}' for v in n)
funs={f['def_id']:f for f in t['fun_decls'] if f};names={i:name(f['item_meta']['name']) for i,f in funs.items()}
def walk(x):
 if isinstance(x,dict):
  yield x
  for v in x.values():yield from walk(v)
 elif isinstance(x,list):
  for v in x:yield from walk(v)
# Trait call over-approximation: all implementations in the emitted unit of the named trait/method.
# Values in trait refs have a separate hash-cons table; never resolve through type ids.
refs={};spans={}
for node in walk(j):
 v=node.get('Value')
 if isinstance(v,list) and len(v)==2 and isinstance(v[1],dict) and 'data' in v[1] and 'file_id' in v[1]['data']:spans[v[0]]=v[1]
def span(x):
 while isinstance(x,dict):
  if 'Untagged' in x:x=x['Untagged']
  elif 'Value' in x:x=x['Value'][1]
  elif 'Deduplicated' in x:x=spans.get(x['Deduplicated'],{})
  else:return x.get('data',{})
 return {}
refs={} 
for node in walk(j):
 v=node.get('Value')
 if isinstance(v,list) and len(v)==2 and isinstance(v[1],dict) and 'trait_decl_ref' in v[1]:refs[v[0]]=v[1]
def unref(r):
 while isinstance(r,dict):
  if 'Value' in r:r=r['Value'][1]
  elif 'Deduplicated' in r:r=refs.get(r['Deduplicated'],{})
  elif 'skip_binder' in r:r=r['skip_binder']
  else:return r
 return {}
methods=collections.defaultdict(set)
for imp in t['trait_impls']:
 if imp:
  for method in imp.get('methods',[]):
   if method and isinstance(method.get('kind'),dict) and 'TraitMethod' in method['kind']:
    methods[tuple(method['kind']['TraitMethod'])].add(method['skip_binder']['id'])
edges={};sites={}
for i,f in funs.items():
 edges[i]=set();sites[i]=[]
 for node in walk(f.get('body')):
  r=node.get('Regular')
  if isinstance(r,dict) and isinstance(r.get('kind'),dict) and isinstance(r['kind'].get('Fun'),int):
   edges[i].add(r['kind']['Fun'])
  if isinstance(r,dict) and isinstance(r.get('kind'),dict) and 'Trait' in r['kind']:
   tr,k=r['kind']['Trait'];ref=unref(tr)
   tid=ref.get('trait_decl_ref',{}).get('id')
   if tid is not None:edges[i].update(methods[(tid,k)])
 roots=[i for i,n in names.items() if n.endswith('::process_r1_cost_probe_instruction') or n.endswith('::process_instruction')]
assert len(roots)==1,roots
root=roots[0];parent={root:None};q=collections.deque([root])
while q:
 i=q.popleft()
 for c in sorted(edges[i]):
  if c not in parent:parent[c]=i;q.append(c)
def path(i):
 p=[]
 while i is not None:p.append(names.get(i,str(i)));i=parent[i]
 return ' -> '.join(reversed(p))
with (out/'reachable.tsv').open('w') as f:
 f.write('status\tid\tname\tbody\tspan\tpath\n')
 for i in sorted(parent):
  fn=funs.get(i,{});f.write('\t'.join(['Status: target not yet established',str(i),names.get(i,'?'),'body' if isinstance(fn.get('body'),dict) else str(fn.get('body')),json.dumps(fn.get('item_meta',{}).get('span')),path(i)])+'\n')
with (out/'alloc-calls.tsv').open('w') as f:
 f.write('status\tcaller\tcallee\tspan\tpath\n')
 for i in sorted(parent):
  for c in sorted(edges[i]):
   if re.search(r'alloc|Vec|Box|String|to_vec|collect|clone|format|push|extend|reserve|return_data|invoke',names.get(c,''),re.I):
    f.write('\t'.join(['Status: target not yet established',names[i],names.get(c,'?'),json.dumps(funs[i]['item_meta']['span']),path(i)+' -> '+names.get(c,'?')])+'\n')
(out/'schema-sample.json').write_text(json.dumps({'files':[{k:v for k,v in f.items() if k!='contents'} for f in t['files']],'root':funs[root],'example':next(f for i,f in funs.items() if names[i].endswith('::verify_unobserved')) if any(n.endswith('::verify_unobserved') for n in names.values()) else None},indent=1))
# Allocation syntax within reached function source spans, for manual size/cfg review.
files={f['id']:f for f in t['files']};candidates={}
pat=re.compile(r'Vec::(?:new|with_capacity)|Box::new|vec!|\.to_vec\(|\.collect(?:::|\()|\.clone\(|format!|String::|\.push\(|\.extend(?:_from_slice)?\(|\.try_reserve|\.into_boxed_slice\(|heap::filled')
for i in parent:
 f=funs.get(i,{});sp=span(f.get('body',{}).get('Structured',{}).get('span',f.get('item_meta',{}).get('span',{}))) if isinstance(f.get('body'),dict) else span(f.get('item_meta',{}).get('span',{}))
 file=files.get(sp.get('file_id'),{});content=file.get('contents')
 if not content and len(sys.argv)>3:
  fp=Path(sys.argv[3])/file.get('name',{}).get('Local','?')
  if fp.is_file() and ('crates/' in str(fp) or 'programs/' in str(fp)):content=fp.read_text()
 if not content:continue
 lines=content.splitlines();beg=sp['beg']['line'];end=sp['end']['line']
 for line in range(beg,min(end,len(lines))+1):
  code=lines[line-1].strip()
  if pat.search(code) and not code.startswith('//'):
   key=(str(file.get('name')),line)
   row=(file['name'].get('Local',str(file['name'])),line,names[i],code,path(i))
   if key not in candidates or len(row[-1])<len(candidates[key][-1]):candidates[key]=row
with (out/'source-candidates.tsv').open('w') as f:
 f.write('status\tfile\tline\tfunction\tsource\tpath\n')
 for row in sorted(candidates.values()):f.write('Status: target not yet established\t'+'\t'.join(map(str,row))+'\n')
print('Status: target not yet established',len(funs),'functions',len(parent),'reachable',len(roots),'roots',hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest())
# A planted edge to an allocation sentinel must appear in the closure.
sentinel=max(funs)+1;edges[sentinel]=set();edges[root].add(sentinel)
seen={root};q=[root]
for i in q:
 for c in edges[i]:
  if c not in seen:seen.add(c);q.append(c)
assert sentinel in seen
print('Planted direct allocation edge reached. This tests graph traversal only; SDK opaque bodies need manual expansion; trait edges are an over-approximation.')
