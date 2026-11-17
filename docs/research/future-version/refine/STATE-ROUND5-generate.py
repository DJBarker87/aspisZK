#!/usr/bin/env python3
"""Generate source-shaped logging adapters; all adapters need Lean simulation proofs."""
import re, sys, pathlib, hashlib
source = pathlib.Path(sys.argv[1]).read_text()
assert hashlib.sha256(source.encode()).hexdigest() == 'af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13'
out = pathlib.Path('docs/research/future-version/lean/refine')
defs={}
for m in re.finditer(r'(?m)^def\s+([\w.]+)\b',source):
    end=source.find('\n/--',m.end())
    defs[m[1]]=source[m.start():end if end>=0 else len(source)].rstrip()
def header(n): return defs[n].split(':=',1)[0]
def binders(n):
    s=header(n).split(n,1)[1]; groups=[]; i=0
    while i<len(s):
        if s[i] in '({':
            start=i; stack=[s[i]];i+=1
            while stack:
                if s[i] in '({[':stack.append(s[i])
                elif s[i] in ')}]':stack.pop()
                i+=1
            groups.append(s[start:i])
        elif s[i]==':':break
        else:i+=1
    return groups
def names(n):
    return [w for b in binders(n) if not b.startswith('{') for w in b[1:-1].split(':',1)[0].split()]
def app(n,logged=False):
    return n+' '+' '.join(('(logged '+a+')' if a in ['processorPoolCpiRuntimeV1Inst','PoolCpiRuntimeV1Inst'] else '(runtime,log)' if a=='runtime' else a) if logged else a for a in names(n))
def deps(n):
    return [x for x in dict.fromkeys(re.findall(r'\b(?:processor|pair_forest)\.[\w]+',defs[n].split(':=',1)[1])) if x!=n and x in defs and 'processor.PoolCpiRuntimeV1 R' in header(x)]
starts=['pair_forest.create_initialize_accounts_v1','pair_forest.create_checkpoint_account_if_needed_v1','pair_forest.prepare_deposit_writable_page_v1','pair_forest.settle_deposit_transfer_v1']
order=[]
def walk(n):
    if n in order:return
    for x in deps(n):walk(x)
    order.append(n)
for n in starts:walk(n)
preamble='''/-! Status: target not yet established. Computed source logs, not a physical endpoint assertion. -/
namespace AspisRefine.State.Log5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
noncomputable section
'''
s='import AspisCombinedLog30\n\n'+preamble
for n in order:
    nm=n.replace('.','_')+'_simulation'
    s+='\ntheorem '+nm+'\n  '+'\n  '.join(binders(n))+' (log : List (CallRecord R)) :\n  Projects eraseState\n    ('+app(n,True)+')\n    ('+app(n)+') := by\n  unfold '+n+'\n  project_eval\n'
    if deps(n):s+='  all_goals first\n'+''.join('  | exact '+x.replace('.','_')+'_simulation '+' '.join('_' for _ in names(x))+' _\n' for x in deps(n))
    s+='\n#check @'+nm+'\n#print axioms '+nm+'\n'
s+='end\nend AspisRefine.State.Log5\n';(out/'AspisStateRuntimeLogs5.lean').write_text(s)
# Direct writes: preserve all source control flow and replace only boundary calls.
writes={'pair_forest.write_initialize_accounts_v1':'initializeWrites','pair_forest.write_checkpoint_accounts_v1':'checkpointWrites','pair_forest.write_deposit_accounts_v1':'depositWrites'}
s='import AspisStateRuntimeLogs5\n\n'+preamble+'open Aeneas.Std.Result\n'
for n,nm in writes.items():
    v=defs[n].replace('def '+n,'def '+nm+' {R : Type}')
    v=v.replace('Result (core.result.Result Unit solana_program_error.ProgramError)','Trace R (core.result.Result Unit solana_program_error.ProgramError)',1)
    v=v.replace('account_write.write_account_data_v1','AspisRefine.Pool.Combined30.write').replace('pair_forest.write_root_page_v1','rootWrites')
    s+='\n'+v+'\n\ntheorem '+nm+'_simulation {R : Type}\n  '+'\n  '.join(binders(n))+' (log : List (Entry R)) :\n  Projects Prod.fst ('+nm+' '+' '.join(names(n))+' log)\n    ('+n+' '+' '.join(names(n))+') := by\n  unfold '+nm+' '+n+'\n  terminal_project\n'
    if 'rootWrites' in v:s+='  all_goals exact rootWrites_simulation _ _ _\n'
    s+='\n#check @'+nm+'_simulation\n#print axioms '+nm+'_simulation\n'
s+='end\nend AspisRefine.State.Log5\n';(out/'AspisStateWriteLogs5.lean').write_text(s)
# Creation/settlement trace wrappers and handlers.
s='import AspisStateWriteLogs5\n\n'+preamble+'open Aeneas.Std.Result\n'
wrappers={n:n.split('.')[-1]+'Trace' for n in starts}
for n,nm in wrappers.items():
    h=header(n).replace('def '+n,'def '+nm).replace('Result (','Trace R (',1)
    s+='\n'+h+':=\n  collect ('+app(n,True).replace('(runtime,log)','(runtime,[])')+') Entry.pool\n'
    s+='\ntheorem '+nm+'_simulation\n  '+'\n  '.join(binders(n))+' (log : List (Entry R)) :\n  Projects Prod.fst ('+nm+' '+' '.join(names(n))+' log)\n    ('+app(n)+') := by\n  apply collect_projects\n  exact '+n.replace('.','_')+'_simulation '+' '.join('_' for _ in names(n))+' _\n'
for kind in ['initialize','checkpoint','deposit']:
    n='pair_forest.process_pair_forest_'+kind+'_with_runtime_v1';nm=kind+'Trace'
    v=defs[n].replace('def '+n,'def '+nm).replace('Result (','Trace R (',1)
    for a,b in {**writes,**wrappers}.items():v=v.replace(a,b)
    s+='\n'+v+'\n\ntheorem '+nm+'_simulation\n  '+'\n  '.join(binders(n))+' (log : List (Entry R)) :\n  Projects Prod.fst ('+nm+' '+' '.join(names(n))+' log)\n    ('+app(n)+') := by\n  unfold '+nm+' '+n+'\n  terminal_project\n  all_goals first\n'
    for a,b in {**writes,**wrappers}.items():
        if b in v:s+='  | exact '+b+'_simulation '+' '.join('_' for _ in names(a))+' _\n'
    s+='\n#check @'+nm+'_simulation\n#print axioms '+nm+'_simulation\n'
s+='end\nend AspisRefine.State.Log5\n';(out/'AspisStateHandlerLogs5.lean').write_text(s)
s='import AspisStateHandlerLogs5\n\n'+preamble+'open Aeneas.Std.Result\n'
for n,nm in [('processor.dispatch_pool_instruction_v1','dispatchTrace5'),('processor.process_instruction','processTrace5')]:
    v=defs[n].replace('def '+n,'def '+nm).replace('Result (','Trace processor.SolanaPoolCpiRuntimeV1 (',1)
    for kind in ['initialize','checkpoint','deposit']:
        v=v.replace('pair_forest.process_pair_forest_'+kind+'_with_runtime_v1',kind+'Trace')
    v=v.replace('pair_forest.process_pair_forest_terminal_v1','AspisRefine.Pool.Combined30.run').replace('processor.dispatch_pool_instruction_v1','dispatchTrace5')
    # Final source file has end namespace after the last definition.
    v=v.removesuffix('\n\nend AspisX2')
    s+='\n'+v+'\n\ntheorem '+nm+'_simulation\n  '+'\n  '.join(binders(n))+' (log : List (Entry processor.SolanaPoolCpiRuntimeV1)) :\n  Projects Prod.fst ('+nm+' '+' '.join(names(n))+' log)\n    ('+app(n)+') := by\n  unfold '+nm+' '+n+'\n  terminal_project\n  all_goals first\n'
    if nm=='dispatchTrace5':
        for kind in ['initialize','checkpoint','deposit']:s+='  | exact '+kind+'Trace_simulation _ _ _ _ _ _ _\n'
        s+='  | exact run_simulation _ _ _ _ _ _ _ _\n'
    else:s+='  | exact dispatchTrace5_simulation _ _ _ _\n'
    s+='\n#check @'+nm+'_simulation\n#print axioms '+nm+'_simulation\n'
s+='''
/-- An actual successful processor evaluation has a computed ordered combined
log. There are no call-log or write-log assumptions. -/
theorem process_success_logged
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (success : processor.process_instruction program accounts data = .ok (.Ok ())) :
    ∃ log, processTrace5 program accounts data [] = .ok (.Ok (),log) := by
  have hp := processTrace5_simulation program accounts data []
  unfold Projects at hp
  rw [success] at hp
  obtain ⟨⟨answer,log⟩,hc,he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  exact ⟨log, by simpa only [← ha] using hc⟩

set_option pp.fullNames true in
#check @process_success_logged
#print axioms process_success_logged
end
end AspisRefine.State.Log5
'''
(out/'AspisStateDispatcherLogs5.lean').write_text(s)
