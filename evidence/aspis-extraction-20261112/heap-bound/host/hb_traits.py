# Status: target not yet established
import json,sys,collections
j=json.load(open(sys.argv[1]))['translated']
def walk(x):
 if isinstance(x,dict):
  yield x
  for v in x.values():yield from walk(v)
 elif isinstance(x,list):
  for v in x:yield from walk(v)
for f in j['fun_decls']:
 if f and any(x in str(f['item_meta']['name']) for x in ['verify_terminal_v1','process_pair_forest_terminal_asq8']):
  for n in walk(f.get('body')):
   if 'Regular' in n: print('CALL',json.dumps(n['Regular'])[:2200])
for t in j['trait_impls']:
 if t and 'aspis_pool' in str(t['item_meta']['name']):print('IMPL',json.dumps(t)[:6500])
