#!/usr/bin/env python3
"""Status: target not yet established. Bounded LLBC boundary-argument provenance."""
import json
DISPATCH='aspis_pool::pair_forest_dispatch::invoke_pair_forest_terminal_with_runtime_v1'
METHOD='invoke_for_return_data_v1'
def name(meta):return '::'.join(e['Ident'][0] if 'Ident' in e else '{impl}' for e in meta)
def walk(x):
 if isinstance(x,dict):
  yield x
  for k,v in x.items():
   if k!='on_unwind':yield from walk(v)
 elif isinstance(x,list):
  for v in x:yield from walk(v)
def expected(raw):
 tr=raw['translated'];funs={f['def_id']:f for f in tr['fun_decls'] if f}
 fd=next(f for f in funs.values() if name(f['item_meta']['name'])==DISPATCH)
 body=fd['body']['Structured'];locals_={l['index']:l['name'] for l in body['locals']['locals']}
 refs={}
 # Trait hash-consing table, indexed only by the trait-reference payload shape.
 def collect(x):
  if isinstance(x,dict):
   if 'Value' in x and isinstance(x['Value'],list) and len(x['Value'])==2 and isinstance(x['Value'][0],int):
    k,v=x['Value']
    if isinstance(v,dict) and 'trait_decl_ref'in v:refs[k]=v
   for v in x.values():collect(v)
  elif isinstance(x,list):
   for v in x:collect(v)
 collect(raw)
 def hc(x):return refs[x['Deduplicated']] if 'Deduplicated'in x else x['Value'][1]
 traits={t['def_id']:t for t in tr['trait_decls'] if t}
 selected=[];assigns={};calls={}
 for node in walk(body['body']):
  if 'Assign'in node:
   lhs,rhs=node['Assign'];i=lhs['kind'].get('Local')
   if i is not None:assigns.setdefault(i,[]).append(rhs)
  if 'Call'in node:
   c=node['Call'];calls[c['dest']['kind'].get('Local')]=c['call'];kind=c['call']['func'].get('Regular',{}).get('kind',{})
   if 'Trait'in kind:
    ref,index=kind['Trait'];td=traits[hc(ref)['trait_decl_ref']['id']]
    if td['methods'][index]['skip_binder']['name']==METHOD:selected.append(c['call'])
 assert len(selected)==1,('dispatch boundary calls',len(selected))
 call=selected[0];assert len(call['args'])==3
 def operand(o,seen):
  assert set(o) in ({'Move'},{'Copy'}),o
  return place(next(iter(o.values())),seen)
 def place(p,seen):
  kind=p['kind']
  if 'Projection'in kind:
   base,projection=kind['Projection'];assert projection=='Deref',projection
   return place(base,seen)
  assert 'Local'in kind,kind
  i=kind['Local']
  if locals_[i] in ('runtime','instruction','infos'):return locals_[i]
  assert i not in seen,('alias cycle',i)
  seen=seen|{i}
  if i in calls:
   c=calls[i];fid=c['func']['Regular']['kind'].get('Fun');n=name(funs[fid]['item_meta']['name'])
   assert n.startswith('core::array::') and n.endswith('::as_slice'),n
   assert len(c['args'])==1
   return operand(c['args'][0],seen)
  aliases=assigns.get(i,[]);assert len(aliases)==1,(i,len(aliases))
  rv=aliases[0]
  if 'Ref'in rv:return place(rv['Ref']['place'],seen)
  if 'Use'in rv:return operand(rv['Use'][0],seen)
  raise AssertionError(('unhandled argument alias',i,rv))
 origins=[operand(a,set()) for a in call['args']]
 assert origins==['runtime','instruction','infos'],origins
 return dict(caller=DISPATCH,self=origins[0],instruction=origins[1],account_infos=origins[2],instruction_operand=call['args'][1],account_infos_operand=call['args'][2])
