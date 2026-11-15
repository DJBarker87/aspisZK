#!/usr/bin/env python3
"""Status: target not yet established. Check the five-line production edit and base copies."""
import subprocess
from pathlib import Path
ROOT=Path('/Users/dominic/ZK/.worktrees/r2i-returndata')
OLD='f75314f33946a170d44430cc4575102a6a034b53'
BASE='677d4b17d78c19f2841d8f564bea8f485e5591d4'
def show(rev,path):
    return subprocess.check_output(['git','-C',str(ROOT),'show',rev+':'+path],text=True)
adapter='programs/r1-cost-probe/src/r1_pool_adapter.rs'
owned='programs/r1-cost-probe/src/r1_pool_adapter_owned.rs'
new={p:(ROOT/p).read_text() for p in [adapter,owned]}
expected={p:show(OLD,p) for p in new}
expected[adapter]=expected[adapter].replace('Result<Vec<u8>, ProgramError>', 'Result<[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES], ProgramError>').replace('Result<Option<Vec<u8>>, ProgramError>','Result<Option<[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES]>, ProgramError>').replace('Ok(encoded.to_vec())','Ok(encoded)')
for prefix in ['fn stage2_owned(', 'pub(super) fn stage2(']:
    lines=expected[owned].splitlines(keepends=True)
    expected[owned]=''.join(l.replace('Result<Vec<u8>, ProgramError>','Result<[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES], ProgramError>') if l.startswith(prefix) else l for l in lines)
def validate(values):
    assert values==expected,'production scope/type mismatch'
plant=dict(new);plant[adapter]=plant[adapter].replace('Ok(encoded)','Ok(encoded.to_vec())')
try: validate(plant)
except AssertionError: print('allocation-return plant: rejected')
else: raise AssertionError('allocation plant escaped')
validate(new)
for p in ['programs/r1-cost-probe/src/lib.rs','programs/aspis-pool/src/account_write.rs']:
    assert (ROOT/p).read_text()==show(OLD,p),p
pool='programs/aspis-pool/src/pair_forest_dispatch.rs'
assert (ROOT/pool).read_text().split('mod r2i_differential {')[0]==show(OLD,pool).split('mod r2i_differential {')[0]
# Exact source function bodies (including comments), without changing module bindings.
def body(text,name,start=0):
    n=text.index('fn '+name+'(',start);a=text.index('{',n);d=1;b=a+1
    while d:
        d+=(text[b]=='{')-(text[b]=='}');b+=1
    return text[a:b]
test=(ROOT/'programs/r1-cost-probe/src/r1_pool_adapter_differential_tests.rs').read_text()
base=show(BASE,adapter);start=test.index('mod r2ib_close_base')
for name in ['close_checkpoint','process']:
    assert body(test,name,start)==body(base,name),name
print('Status: target not yet established')
print('production scope: exactly five replaced lines, no moved production lines; entry/boundaries/Pool unchanged')
print('new base close/process reference bodies: verbatim')
