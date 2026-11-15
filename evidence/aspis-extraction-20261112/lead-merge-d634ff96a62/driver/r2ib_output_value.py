#!/usr/bin/env python3
"""Status: target not yet established. Bounded emitted-array/output forwarding check."""
import re,sys
from pathlib import Path
text=Path(sys.argv[1]).read_text()
def declaration(t,name):
 m=re.search(r'(?ms)^def '+re.escape(name)+r'\b.*?(?=^def |^end |\Z)',t)
 assert m,('missing declaration',name)
 return m.group()
def validate(t):
 for name in ['r1_pool_adapter.emit_result','r1_pool_adapter.owned.stage2_owned','r1_pool_adapter.owned.stage2','r1_pool_adapter.process']:
  d=declaration(t,name);header=d.split(':=',1)[0];compact=' '.join(header.split())
  typ='Option (Array Std.U8 792#usize)' if name.endswith('.process') else 'Array Std.U8 792#usize'
  assert typ in compact,(name,'output type',compact)
  assert 'alloc.vec.Vec' not in header,(name,'Vec output')
  if name.endswith('.emit_result'):assert 'to_vec' not in d, 'allocation in emitted result body'
 entry=declaration(t,'process_r1_cost_probe_instruction')
 assert 'r1_pool_adapter.process program_id accounts data' in entry,'entry does not call value-returning process'
 pattern=r'\|\s*some\s+(\w+)\s*=>\s*let\s+(\w+)\s*←\s*lift\s*\(Array\.to_slice\s+\1\)\s*set_return_data_v1\s+\2\b'
 assert re.search(pattern,entry),'entry does not forward returned array slice to boundary'
 assert entry.count('set_return_data_v1')==1,'entry boundary count'
process=declaration(text,'r1_pool_adapter.process')
plant=text.replace(process,process.replace('Array Std.U8 792#usize','alloc.vec.Vec Std.U8',1))
entry=declaration(text,'process_r1_cost_probe_instruction')
wrong=re.sub(r'Array\.to_slice\s+(\w+)', 'Array.to_slice planted_wrong_output',entry,count=1)
assert wrong!=entry,'forwarding plant could not locate array conversion'
for name,p in [('Vec output',plant),('wrong forwarding argument',text.replace(entry,wrong))]:
 try:validate(p)
 except AssertionError:print(name+' plant: rejected')
 else:raise AssertionError(name+' plant escaped')
validate(text)
print('Status: target not yet established')
print('process: Option (Array Std.U8 792#usize); emit_result/stage2_owned/stage2: Array Std.U8 792#usize; entry forwards returned array to set_return_data_v1')
print('gate (R2IB-output-value): pass')
