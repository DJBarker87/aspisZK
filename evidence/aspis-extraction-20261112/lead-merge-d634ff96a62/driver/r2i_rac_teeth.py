#!/usr/bin/env python3
"""Status: target not yet established. Focused semantic controls for form 6 in
the account-sensitive checker, using that checker's real event/read functions.
"""
import sys
from pathlib import Path
b=Path(__file__).resolve().parent;llbc=Path(sys.argv[1])
def load(path):
 source=path.read_text().split('by_name = {n: i for i, n in FNAME.items()}')[0]
 ns={'__name__':'r2i_rac_unit','__file__':str(path)};before=sys.argv
 try:
  sys.argv=[str(path),str(llbc),'--root','r2i_semantic_control']
  exec(compile(source,str(path),'exec'),ns)
 finally:sys.argv=before
 return ns

def probe(ns,writable,account,field):
 ns['READS'].clear();ns['CALLSITES'].clear();ns['PRECALL'].clear()
 state=ns['State']({},frozenset(),frozenset(),frozenset())
 args=[('instr',((0,writable),)),('arr',(('acct',0),))]
 result=ns['external_model']('aspis_pool::account_write::invoke_for_return_data_v1','invoke_for_return_data_v1',args,args,state,'R2I form 6 call')
 state=result[0][0];ns['record_read'](state,account,field,'R2I post-call read')
 bad=any(any(k.startswith(('NONE','UNKNOWN')) for k in x['reasons']) for x in ns['READS'].values())
 return bad,len(state.calls),len(result),list(ns['READS'].values())
# Missing registration is the planted violation, before the positive controls.
old=load(b/'r2i_rac_before.py');bad,calls,_,_=probe(old,True,0,'owner');assert not bad and calls==0
print('Status: target not yet established');print('missing form-6 registration plant rejected: writable owner read was incorrectly treated as pre-call')
new=load(b/'fv_emit_rac_reasons.py')
# Challenge the new model-argument binding guard before the positive controls.
expected_args=[('instr',((0,False),)),('arr',(('acct',0),))]
for field,wrong_args in [
 ('instruction',[('instr',((1,False),)),expected_args[1]]),
 ('account-info',[expected_args[0],('arr',(('acct',1),))])]:
 state=new['State']({},frozenset(),frozenset(),frozenset())
 new['_RETURN_PENDING']=(expected_args, {'unit_control':'dispatch arguments'})
 try:
  new['external_model']('aspis_pool::account_write::invoke_for_return_data_v1','invoke_for_return_data_v1',wrong_args,wrong_args,state,'R2IB wrong modeled arguments')
 except AssertionError:
  print('wrong modeled '+field+' argument plant rejected (same abstract type)')
 else:
  raise AssertionError('wrong modeled '+field+' argument escaped')
 finally:
  new['_RETURN_PENDING']=None
  new['_RETURN_BINDINGS'].clear()
for writable,account,field,want in [(True,0,'owner',True),(False,0,'owner',False),(True,1,'owner',False),(True,0,'key',False)]:
 bad,calls,count,reads=probe(new,writable,account,field)
 assert bad==want and calls==1 and count==2 and reads,(writable,account,field,bad,calls,count,reads)
 print('control',writable,account,field,'unsafe read rejected' if bad else 'runtime exemption retained')
print('gate (R2I-RAC teeth): pass')
