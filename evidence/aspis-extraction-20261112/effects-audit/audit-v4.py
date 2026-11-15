#!/usr/bin/env python3
"""Status: target not yet established. Text inventory and deliberately bounded duplicate-call diagnostic; no proof."""
import argparse,csv,re,json,hashlib,collections
from pathlib import Path
STATUS='Status: target not yet established'
def rows(path):
 return list(csv.DictReader(path.open(),delimiter='\t'))
def write(path,rs,fields):
 with path.open('w') as f:
  w=csv.DictWriter(f,fieldnames=['status']+fields,delimiter='\t',lineterminator='\n');w.writeheader()
  for r in rs:w.writerow({'status':STATUS,**r})
def decls(text):
 # Generated Rust source comments delimit declaration contexts, including multiline def names.
 starts=list(re.finditer(r'/-- .*?\n\s*Source: \'([^\']+)\', lines (\d+):\d+-(\d+):\d+.*?-/',text,re.S))
 out=[]
 for i,m in enumerate(starts):
  end=starts[i+1].start() if i+1<len(starts) else len(text)
  body=text[m.end():end];n=re.search(r'\bdef\s+([\w.]+)',body)
  if n:out.append((m.start(),end,n.group(1),m.group(1),int(m.group(2)),int(m.group(3))))
 return out
def classify(r):
 n=r['lean_name'];c=r['class']
 if r['kind']=='type':return 'other','-','Opaque type, not an executable external; effects classified at operations.'
 if '.get_return_data' in n:return 'changes','f','Zero-argument return-data read; concrete runtime is Unit and invoke returns self unchanged. RuntimeReturnData names SBF semantics but cannot link this constant to the preceding CPI.'
 if 'runtime_stack_height' in n:return 'constant','d','Depth is restored on synchronous CPI return; caller invocation depth is fixed. RuntimeStackHeight row limits transfer to accepted executions; no rejection claim.'
 if 'Solana_sysvarSysvar.get' in n:return 'constant','d','Clock/Rent runtime sysvar snapshot is fixed for this instruction; row binds cluster values, not host stubs.'
 if c=='write boundary':return 'changes','c','AccountWriteBoundary byte/lamport contract; gates viii and viii-prime forbid affected-field rereads; no state returned.'
 if c=='CPI read boundary':return 'changes','b','Form C (driver form 4) returns AccountCopyV1 owner/lamports/data by value; RuntimeCpi + S2TrustedSdkBorrow; gates viii/viii-prime constrain subsequent reads.'
 if 'solana_program.program.invoke' in n:return 'changes','e','RuntimeCpi specifies callee account post-state; viii-prime handles later account reads. Return-data joining is NOT supplied (see flagged get_return_data trace).'
 if 'sol_log' in n:return 'changes','e','RuntimeLog row states transaction-log output only. Signature returns Unit, no log transcript; observable logs remain a trust-contract output.'
 if 'set_return_data' in n:return 'changes','e','RuntimeReturnData row names SBF runtime semantics, host stub excluded. Unit signature omits output store; subsequent get is separately class f.'
 if 'alloc.vec.Vec.' in n:return 'changes','e','AllocatorABICompilerSourceToELF and LF-2: heap/reallocation/failure not threaded; only Rust-accepted-run direction, no availability/abort equivalence.'
 if 'solana_system_interface.instruction' in n or 'solana_instruction.account_meta.AccountMeta.new' in n:return 'changes','e','SdkInstructionBuilders explicitly allocates (serialization for System builders); produce bytes/metas or abort on allocation failure; LF-2 accepted-run direction only.'
 if 'solana_account_info.AccountInfo.Insts.CoreCloneClone' in n:return 'changes','e','S2TrustedSdkBorrow: Rc clone shares cells and changes reference counts; no allocation/content refresh or mutable borrow exposed.'
 if 'solana_account_info.AccountInfo.' in n or 'core.cell.Ref.Insts' in n:return 'changes','c','S2TrustedSdkBorrow account/borrow-cell read; snapshots before writes, refreshed copies after CPI; gates viii/viii-prime and xi confine mutable borrows. Ref deref observes borrowed data.'
 return 'pure','-','Deterministic returned value from explicit arguments at these concrete uses (callbacks are supplied as arguments); resource accounting is outside this value classification.'
def inventory(base,out):
 effects=[];sites=[]
 for p,prefix,mapfile in [('verifier','AspisX1','ASPIS-VERIFIER-TRUST-MAP-80a44547ef4.tsv'),('pool','AspisX2','ASPIS-POOL-EXTERNALS-TRUST-MAP-80a44547ef4.tsv')]:
  mp={r['rust_path']:r for r in rows(base/mapfile)}
  fun=(base/p/'Funs.lean').read_text();ds=decls(fun);lines=fun.splitlines()
  for r in rows(base/p/'externals.tsv'):
   kind,mech,why=classify(r);local=r['lean_name'].removeprefix(prefix+'.')
   template=(base/p/r['lean_file']).read_text()
   m=re.search(r'^axiom\s+'+re.escape(local)+r'(?=\s|:)(.*?)(?=\n\s*\n|\Z)',template,re.M|re.S)
   if not m:raise ValueError(('missing signature',p,local))
   sig=' '.join(m.group(0).split());trust=mp.get(r['rust_path'])
   if not trust:raise ValueError(('unmapped',p,r['rust_path']))
   effects.append(dict(program=p,rust_path=r['rust_path'],lean_name=r['lean_name'],declaration_kind=r['kind'],lean_signature=sig,trust_class=trust['trust_row'],kind=kind,mechanism=mech,evidence=why,external_source=r['source']))
   if kind!='changes':continue
   for match in re.finditer(r'(?<![\w.])'+re.escape(local)+r'(?![\w.])',fun):
    ln=fun.count('\n',0,match.start())+1
    if lines[ln-1].lstrip().startswith(('--','/--')):continue
    ctx=next((d for d in ds if d[0]<=match.start()<d[1]),None)
    if not ctx:raise ValueError(('no context',ln,local))
    a,z,name,src,start,end=ctx
    source=base/'rust'/src; candidates=[]
    if source.exists() and start==end:
     sl=source.read_text().splitlines(); bal=0; opened=False
     for j in range(start-1,len(sl)):
      bal+=sl[j].count('{')-sl[j].count('}');opened=opened or '{' in sl[j]
      if opened and bal==0:end=j+1;break
    if source.exists():
     method=local.rsplit('.',1)[-1];method={'deref':'','sol_log':'msg'}.get(method,method)
     candidates=[str(j) for j,l in enumerate(source.read_text().splitlines(),1) if start<=j<=end and method and not re.search(r'\bfn\s+'+re.escape(method)+r'\b',l) and re.search(r'\b'+re.escape(method)+r'!?\s*\(',l)]
    sites.append(dict(program=p,lean_name=r['lean_name'],lean_site=f'{p}/Funs.lean:{ln}',caller=name,rust_source_range=f'{src}:{start}-{end}',rust_call_line_candidates=','.join(candidates),mechanism=mech,review='return-data dependency: see findings' if '.get_return_data' in local else 'contract/boundary; no additional dependency flag',call_text=lines[ln-1].strip()))
 write(out/'effects.tsv',effects,list(effects[0]));write(out/'calls.tsv',sites,list(sites[0]))
 counts={p:{k:dict(collections.Counter(r[k] for r in effects if r['program']==p)) for k in ['kind','mechanism']} for p in ['verifier','pool']}
 (out/'counts.json').write_text(json.dumps({'status':STATUS,**counts},indent=2)+'\n')
 return effects

def duplicates(path,effects,program):
 text=path.read_text();ds=decls(text);flags=[]
 names=[r['lean_name'].split('.',1)[1] for r in effects if r['program']==program and r['kind']=='changes' and ('Unit' not in r['lean_signature'] or 'get_return_data' in r['lean_name'])]
 # This is syntactic intra-declaration equality, not symbolic execution or alias analysis.
 for a,z,caller,src,start,end in ds:
  body=text[a:z];seen={}
  for n in names:
   for m in re.finditer(r'(?<![\w.])'+re.escape(n)+r'(?![\w.])',body):
    before=body[:m.start()];line=before.split('\n')[-1]
    if line.lstrip().startswith(('--','/--')):continue
    tail=body[m.start():];first=tail.splitlines()[0]
    indent=len(body[:m.start()].rsplit('\n',1)[-1])-len(body[:m.start()].rsplit('\n',1)[-1].lstrip())
    expr=[first]
    for nxt in tail.splitlines()[1:]:
     if not nxt.strip() or len(nxt)-len(nxt.lstrip())<=indent:break
     expr.append(nxt.strip())
    key=(n,' '.join(' '.join(expr).split()))
    bind=re.search(r'let\s+([a-zA-Z_]\w*)\s*←\s*$',before)
    if not bind:continue # tuple binders are inventoried but not diagnosed by this narrow scan
    after=body[m.end():];used=bool(re.search(r'\b'+re.escape(bind.group(1))+r'\b',after))
    ln=text.count('\n',0,a+m.start())+1
    if key in seen and used:
     first_ln, first_pos = seen[key]
     between=body[first_pos:m.start()]
     branching=bool(re.search(r'^\s*(?:if |then\b|else\b|match |\|)',between,re.M))
     account_read=('core.cell.Ref.' in n or 'solana_account_info.AccountInfo.' in n)
     barrier=bool(re.search(r'program\.invoke|account_write\.|write_lamports|write_zero_data',between))
     if not branching and (not account_read or barrier):
      flags.append({'caller':caller,'first':first_ln,'second':ln,'external':n,'rust':f'{src}:{start}-{end}'})
    if used:seen[key]=(ln,m.end())
 return flags
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('inputs',type=Path);ap.add_argument('out',type=Path);ap.add_argument('--plant',action='store_true');args=ap.parse_args();args.out.mkdir(parents=True,exist_ok=True)
 es=inventory(args.inputs,args.out)
 result={'status':STATUS,'unmodified':{}}
 # Positive control FIRST, then unchanged negatives. Exact modified body is retained.
 if args.plant:
  src=(args.inputs/'pool/Funs.lean').read_text()
  old='  let o ← solana_program.program.get_return_data\n  ok (o, self)'
  new='  let before ← solana_program.program.get_return_data\n  let empty ← lift (Array.to_slice (Std.Array.empty Std.U8))\n  solana_program.program.set_return_data empty\n  let o ← solana_program.program.get_return_data\n  match before with\n  | none => ok (o, self)\n  | some _ => ok (o, self)'
  assert src.count(old)==1
  planted=args.out/'planted-pool-Funs.lean';planted.write_text(src.replace(old,new))
  result['planted']=duplicates(planted,es,'pool');assert len(result['planted'])==1,result
 for p in ['verifier','pool']:
  result['unmodified'][p]=duplicates(args.inputs/p/'Funs.lean',es,p)
 deps=[]
 for p in ['verifier','pool']:
  txt=(args.inputs/p/'Funs.lean').read_text()
  for a,z,name,src,start,end in decls(txt):
   body=txt[a:z]
   if 'PairForestVerifierRuntimeV1Inst.invoke' in body and 'PairForestVerifierRuntimeV1Inst.get_return_data' in body:
    token='PairForestVerifierRuntimeV1Inst.get_return_data'
    ln=txt.count('\n',0,a+body.index(token))+1
    deps.append(dict(program=p,lean_site=f'{p}/Funs.lean:{ln}',rust_site=f'{src}:424',finding='get result used after CPI; concrete runtime is Unit, get external has no state input',support='pool/Funs.lean:23521; Rust pair_forest_dispatch.rs:295; pool/Funs.lean:23534; Rust pair_forest_dispatch.rs:291'))
 write(args.out/'dependencies.tsv',deps,['program','lean_site','rust_site','finding','support'])
 (args.out/'duplicate-scan.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result,indent=2))
