#!/usr/bin/env python3
"""Status: target not yet established. Exact combined-call count and LLBC argument binding."""
import copy,json,re,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from r2ib_bindings import expected, walk, name, DISPATCH
text=Path(sys.argv[1]).read_text()
pattern=r'(?m)^  [^\n]*\tinvoke_for_return_data_v1\t[^\n]*$'
raw=json.loads(Path(sys.argv[2]).read_text())
planted_raw=copy.deepcopy(raw)
fd=next(f for f in planted_raw['translated']['fun_decls'] if f and name(f['item_meta']['name'])==DISPATCH)
calls=[node['Call']['call'] for node in walk(fd['body']['Structured']['body'])
       if 'Call' in node and 'Trait' in node['Call']['call']['func'].get('Regular',{}).get('kind',{})]
assert len(calls)==1
wrong_local=next(l for l in fd['body']['Structured']['locals']['locals'] if l['name']=='registry_accounts')
calls[0]['args'][2]={'Copy':{'kind':{'Local':wrong_local['index']},'ty':copy.deepcopy(wrong_local['ty'])}}
try:expected(planted_raw)
except AssertionError:print('wrong dispatch account-info slice in actual LLBC plant: rejected by provenance checker')
else:raise AssertionError('wrong LLBC argument plant escaped')
binding=expected(raw)
def validate(t):
 rows=re.findall(pattern,t)
 assert len(rows)==1,('combined-boundary inventory row count',len(rows))
 fields=rows[0].split('\t');assert len(fields)==5,('missing argument-binding column',fields)
 assert json.loads(fields[4])==binding,'inventory arguments do not bind to dispatch instruction/infos'
row=re.findall(pattern,text)[0]
fields=row.split('\t')
wrong=json.loads(fields[4]);wrong['instruction']='other_instruction';fields[4]=json.dumps(wrong)
for name,plant in [
 ('removed-row',re.sub(pattern,'',text)),
 ('two-row',text+'\n'+row+'\n'),
 ('wrong-argument',text.replace(row,'\t'.join(fields)))]:
 try:validate(plant)
 except AssertionError:print(name+' plant: rejected by count/argument validator')
 else:raise AssertionError(name+' plant escaped')
validate(text)
print('Status: target not yet established')
print('exactly one combined-boundary inventory row; instruction and account-info operands trace to dispatch instruction/infos locals')
print('gate (R2I-RAC coverage): pass')
