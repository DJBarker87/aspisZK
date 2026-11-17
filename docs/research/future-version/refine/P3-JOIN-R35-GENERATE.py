"""Symbolic pinned certificates. --check regenerates without writing.
No oracle-request SHA-256 computation or verifier replay runs here.
SHA-256 is used only for artifact identity checks.
"""
import json,hashlib,subprocess,base64,sys
from pathlib import Path
out=Path('docs/research/future-version/lean/refine'); rec=Path('docs/research/future-version/refine'); check='--check' in sys.argv
rev='12cac78c4605e422c6b91f1ed60983b245900976'; prefix='evidence/aspis-extraction-20261112/f1-fidelity-verifier/r2ib/results/'
def blob(rev,p):return subprocess.check_output(['git','show',rev+':'+p])
def emit(p,s):
 data=s.encode() if isinstance(s,str) else s
 if check:assert p.read_bytes()==data,str(p)
 else:p.write_bytes(data)
raw=blob(rev,prefix+'runs/s1/program/transfer-settle.lean.digests')
assert hashlib.sha256(raw).hexdigest()=='cc5f575e8a9ba98daa634ca42a6b2b128ae5e224c0dfe3d7a57ac138611e0453'
emit(rec/'P3-JOIN-R35-F1B.digests',raw)
env=blob(rev,prefix+'runs/s1/program/run-env.txt').decode()
assert 'e189ebe7673addfe1cfc14acb134a0c560971f2571ee654747819507c724a2eb' in env
emit(rec/'P3-JOIN-R35-F1B.json',json.dumps(dict(revision=rev,table=prefix+'runs/s1/program/transfer-settle.lean.digests',sha256=hashlib.sha256(raw).hexdigest(),attempt='F1B-program-1',run='s1/program/transfer-settle',producer_binary='/home/dombarker/project-offloads/future-version-20261111/f1/r2ib/build/f1run',producer_binary_sha256='e189ebe7673addfe1cfc14acb134a0c560971f2571ee654747819507c724a2eb',run_environment=env,classification='Measured finite execution table; SHA-256 agreement is measured, not proved.'),indent=2)+'\n')
rows=[([bytes.fromhex(x) for x in a.split(',')],bytes.fromhex(b)) for a,b in (l.split('\t') for l in raw.decode().splitlines())]
addresses={b''.join(a):i for i,(a,b) in enumerate(rows)}
assert len(rows)==1081 and len(addresses)==1081 and all(len(y)==32 for _,y in rows)
record=json.loads(blob('ea976ef67b607cd4895de3663cc24d4e05965f87','evidence/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/transfer-settle-recording.json'))
b=base64.b64decode(next(a for a in record['pre']['accounts'] if a['key']=='BXPm4FMDzSz9iyRui6DsMANWeSWhiQnSkRqwYCNgkVYf')['data_base64'])[688:]
head='''set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
'''
end='end AspisRefine.Pinned\n'
def write(n,s):
 if 'simp only [slice,' in s:
  opts='set_option linter.unusedSimpArgs false\nset_option linter.unusedTactic false\nset_option linter.unnecessarySeqFocus false\nset_option linter.unreachableTactic false\n'
  s=s.replace('set_option autoImplicit false',opts+'set_option autoImplicit false',1)
 emit(out/(n+'.lean'),s)
def answer(i):return f'(h _ (pairs{i//32:02}_subset pair{i:04}_mem))'
def lit(x):return 'octets ['+','.join(map(str,x))+']' if len(x)<=128 else '('+' ++ '.join('octets ['+','.join(map(str,x[a:a+128]))+']' for a in range(0,len(x),128))+')'
def state(i):return f'reply{i:04}'
# The table itself contains no theorem assertion of SHA correctness.
s='import AspisPinnedInput\n'+head
s+='''/-- Finite recorded agreement. Agreement for the real SHA-256 implementation
is a MEASURED fact of F1B-program-1 (producer binary and raw table hashes in
P3-JOIN-R35-F1B.json), not a proved SHA-256 theorem. This lemma merely exposes
a recorded lookup under the explicit agreement hypothesis. -/
'''
for i in range(1081):
 s+=f'theorem recorded_answer{i:04} (H : Bytes → State) (h : RecordedAgreement H) : H request{i:04} = reply{i:04} := {answer(i)}\n'
s+='#print axioms recorded_answer0095\n#print axioms recorded_answer1080\n';write('AspisPinnedRecordedAnswers',s+end)
# Inspect the three 8-word blocks; the remaining five are still queried.
words=[]
for i in [96,98,100]:words.extend(int.from_bytes(rows[i][1][j:j+4],'little')%262144 for j in range(0,32,4))
assert len(set(words[:22]))==22
qs=words[:22]
emit(rec/'P3-JOIN-R35-QUERY.json',json.dumps(dict(block_pairs=list(range(96,112,2)),advance_pairs=list(range(97,112,2)),all_first_24_words=words,queries=qs,selected_advance_pair=101,following_absorb_pair=112,following_prefix_matches=rows[112][0][0]==rows[101][1]),indent=2)+'\n')
# Tree topology is driven by the observed query words, not digest reverse search.
forest=[]
for k,(start,cap) in enumerate([(28359,296),(37831,296),(47303,254)]):
 order=sorted(range(22),key=lambda j:(qs[j]//4 if k==2 else qs[j],j));live=[];leaves=[]
 for pos in order:
  o=10055+832*pos
  pay,salt,tag=(b[o:o+480],b[o+608:o+640],113) if k==0 else ((b[o+480:o+608],b[o+640:o+672],241) if k==1 else (b[o+672:o+800],b[o+800:o+832],114))
  i=addresses[bytes([16,tag])+pay+salt];idx=qs[pos]//4 if k==2 else qs[pos]
  leaves.append(dict(pos=pos,index=idx,pair=i))
  if live and live[-1][0]==idx: assert live[-1][1]==i
  else:live.append((idx,i))
 init=live[:];levels=[];cursor=start
 for height in range(18):
  steps=[];nextlive=[];j=0
  while j<len(live):
   idx,prev=live[j];both=idx%2==0 and j+1<len(live) and live[j+1][0]==idx+1
   if both:
    right=live[j+1][1];left=prev;offset=None;j+=2
    l,r=rows[left][1],rows[right][1]
   else:
    offset=cursor;cursor+=32;sibling=b[offset:offset+32];j+=1
    l,r=(rows[prev][1],sibling) if idx%2==0 else (sibling,rows[prev][1])
   pair=addresses[bytes([18])+l+r]
   steps.append(dict(index=idx,previous=prev,both=both,other=right if both else None,offset=offset,pair=pair));nextlive.append((idx//2,pair))
  levels.append(dict(live=live,next=nextlive,start=steps[0]['offset'] if steps else cursor,end=cursor,steps=steps));live=nextlive
 assert live[0][0]==0 and len(live)==1
 count=(cursor-start)//32;assert count<=cap;assert b[cursor:start+32*cap]==bytes(32*(cap-count))
 forest.append(dict(kind=k,start=start,capacity=cap,count=count,order=order,leaves=leaves,initial=init,levels=levels,root_pair=live[0][1]))
emit(rec/'P3-JOIN-R35-TREES.json',json.dumps(forest,indent=2)+'\n')
# Each certificate level invokes a named symbolic step for every parent.
# Words are kept opaque; the kernel never unfolds a height-18 recurrence.
def liveval(live):return '['+','.join(f'({i},reply{p:04})' for i,p in live)+']'
for t in forest:
 k=t['kind'];start=t['start'];count=t['count'];prefixname=f'tree{k}'
 s='import AspisPinnedMergedCertificates\nimport AspisPinnedRecordedAnswers\n'+head
 for j in range(count):
  word=f'{prefixname}Word{j:03}';s+=f'def {word} : Bytes := {lit(b[start+32*j:start+32*j+32])}\n'
  s+=f'theorem {word}_length : {word}.length = 32 := by rfl\n'
 s+=f'def {prefixname}Tail{count:03} : Bytes := []\n'
 s+=f'theorem {prefixname}Tail{count:03}_length : {prefixname}Tail{count:03}.length = 0 := rfl\n'
 for j in reversed(range(count)):
  name=f'{prefixname}Tail{j:03}';word=f'{prefixname}Word{j:03}';nxt=f'{prefixname}Tail{j+1:03}'
  s+=f'def {name} : Bytes := {word} ++ {nxt}\ntheorem {name}_length : {name}.length = {32*(count-j)} := by\n  rw [{name}, List.length_append, {word}_length, {nxt}_length]\n'
 for height in range(19):
  live=t['initial'] if height==0 else t['levels'][height-1]['next']
  s+=f'def {prefixname}Live{height:02} : Live := {liveval(live)}\n'
 s+=f'#print axioms {prefixname}Tail000_length\n';write(f'AspisPinnedTree{k}Data',s+end)
 for height,level in enumerate(t['levels']):
  steps=level['steps'];m=len(steps);cursor=(level['end']-start)//32
  suffix=f'{prefixname}Tail{cursor:03}'
  s=f'import AspisPinnedTree{k}Data\n'+head
  s+=f'theorem {prefixname}Level{height:02}_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :\n'
  first=(t['levels'][height-1]['end']-start)//32 if height else 0
  s+=f'    (eval H (runLevel {prefixname}Live{height:02}.length {prefixname}Live{height:02} {prefixname}Tail{first:03})).2 =\n      some ({prefixname}Live{height+1:02},{suffix}) := by\n'
  n=len(level['live']);s+=f'  have step{m} : (eval H (runLevel {n-m} [] {suffix})).2 = some ([],{suffix}) := level_nil H _ _\n'
  for j in reversed(range(m)):
   st=steps[j];i=st['index'];prev=st['previous'];pair=st['pair'];remaining=level['live'][sum(2 if x['both'] else 1 for x in steps[:j]):];rest=remaining[2 if st['both'] else 1:];nextlist=level['next'][j+1:];outpair=f'({liveval(nextlist)},{suffix})'
   at=(st['offset']-start)//32 if not st['both'] else None
   before=(first+sum(not x['both'] for x in steps[:j]));after=before+(not st['both'])
   s+=f'  have step{j} : (eval H (runLevel {n-j} {liveval(remaining)} {prefixname}Tail{before:03})).2 = some ({liveval(level["next"][j:])},{suffix}) := by\n'
   if st['both']:
    s+=f'    exact level_pair H {n-j-1} {i} {i+1} reply{prev:04} reply{st["other"]:04} reply{pair:04} {liveval(rest)} {prefixname}Tail{before:03} {outpair} (by constructor <;> omega) (by change H request{pair:04} = reply{pair:04}; exact recorded_answer{pair:04} H h) step{j+1}\n'
   else:
    unpaired = f'(by change decide (paired {i} {rest[0][0]}) = false; rw [decide_eq_false_iff_not]; unfold paired; omega)' if rest else '(by rfl)'
    s+=f'    exact level_single H {n-j-1} {i} reply{prev:04} reply{pair:04} {liveval(rest)} {prefixname}Word{at:03} {prefixname}Tail{after:03} {outpair} {unpaired} {prefixname}Word{at:03}_length (by change H request{pair:04} = reply{pair:04}; exact recorded_answer{pair:04} H h) step{j+1}\n'
  s+=f'  exact step0\n#print axioms {prefixname}Level{height:02}_of_recorded\n';write(f'AspisPinnedTree{k}Level{height:02}',s+end)
 s=''.join(f'import AspisPinnedTree{k}Level{h:02}\n' for h in range(18))+head
 for height in reversed(range(19)):
  cursor=0 if height==0 else (t['levels'][height-1]['end']-start)//32
  s+=f'theorem {prefixname}Levels{height:02}_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :\n    (eval H (runLevels {18-height} {prefixname}Live{height:02} {prefixname}Tail{cursor:03})).2 = some ([(0,reply{t["root_pair"]:04})],[]) := by\n'
  if height==18:s+='  rfl\n'
  else:
   nxt=(t['levels'][height]['end']-start)//32
   s+=f'  exact levels_cons H {17-height} {prefixname}Live{height:02} {prefixname}Live{height+1:02} {prefixname}Tail{cursor:03} {prefixname}Tail{nxt:03} _ ({prefixname}Level{height:02}_of_recorded H h) ({prefixname}Levels{height+1:02}_of_recorded H h)\n'
 s+=f'#print axioms {prefixname}Levels00_of_recorded\n';write(f'AspisPinnedTree{k}Levels',s+end)
s='import AspisPinnedQueryCertificates\nimport AspisPinnedRecordedAnswers\n'+head
s+='open AspisV8R19.SamplerWords AspisV8R19.Q22WordScan\n'
s+='def queryNumbers : List Nat := ['+','.join(map(str,qs))+']\n'
s+='def pinnedQueries : Fin 22 → Fin 262144 := fun j =>\n  ⟨queryNumbers[j.val]!, by fin_cases j <;> simp [queryNumbers]⟩\n'
for j,i in enumerate([96,98,100]):
 s+=f'theorem query_words{j} : words 18 reply{i:04} = ['+','.join(map(str,words[8*j:8*j+8]))+'] := by rfl\n'
 accepted=[]
for j in range(3):
 accepted=words[:8*j];n=8 if j<2 else 6
 s+=f'theorem query_scan{j} : scan ⟨['+','.join(map(str,accepted))+f'],{8*j}⟩ (words 18 reply{96+2*j:04}) = (⟨['+','.join(map(str,words[:8*j+n]))+f'],{8*j+n}⟩,'+('false' if j<2 else 'true')+') := by\n'
 s+=f'  rw [query_words{j}]\n'
 for z in range(n):
  v=words[8*j+z];tail=words[8*j+z+1:8*j+8]
  s+='  rw [scan_fresh ['+','.join(map(str,accepted))+f'] {8*j+z} {v} ['+','.join(map(str,tail))+'] (by simp) (by omega) (by simp)]\n';accepted.append(v)
  s+='  simp only [List.nil_append, List.cons_append, Nat.reduceAdd]\n'
 if j<2:s+='  rfl\n'
 else:s+='  exact scan_complete _ _ _ (by simp)\n'
s+='def queryBlocks : List State := ['+','.join(state(i) for i in range(96,112,2))+']\n'
s+='def queryAdvances : List State := ['+','.join(state(i) for i in range(97,112,2))+']\n'
s+='''theorem query_selected :
    R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 queryBlocks queryAdvances reply0095 =
      (.ok queryNumbers,reply0101) := by
  unfold queryBlocks queryAdvances
  rw [R0C.V3.Q22.scanOut]
  simp only [R0C.V3.Q22.q0, show (0:Nat)<64 by omega, ite_true, query_scan0,
    Bool.false_eq_true, ite_false]
  rw [R0C.V3.Q22.scanOut]
  simp only [show (8:Nat)<64 by omega, ite_true, query_scan1,
    Bool.false_eq_true, ite_false]
  rw [R0C.V3.Q22.scanOut]
  simp only [show (16:Nat)<64 by omega, ite_true, query_scan2]
  rfl

/-- Actual eight-pair query continuation after the recorded absorb. The join
identifying this absorb from the preceding transcript is a separate obligation.
For real SHA-256, RecordedAgreement remains MEASURED, not proved. -/
def queryContinuation (s : State) :=
  (QuerySampler.chain SelectedTranscriptParams.params
    (fun bs xs => R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 bs xs s) 8 s [] []).toProgram

theorem query_continuation_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval (fun a => H a.toBytes) (queryContinuation reply0095)).2 =
      (.ok queryNumbers,reply0101) := by
  unfold queryContinuation
'''
for j in range(8):
 prev=95 if j==0 else 95+2*j
 s+=f'  rw [query_pair_step H _ {7-j} reply{prev:04} reply{96+2*j:04} reply{97+2*j:04} _ _\n    (by change H request{96+2*j:04} = reply{96+2*j:04}; exact recorded_answer{96+2*j:04} H h)\n    (by change H request{97+2*j:04} = reply{97+2*j:04}; exact recorded_answer{97+2*j:04} H h)]\n'
s+='  exact query_selected\n'
s+='''theorem query_following_absorb_prefix : request0112.take 32 = bytes reply0101 := by rfl
#print axioms query_selected
#print axioms query_continuation_of_recorded
#print axioms query_following_absorb_prefix
'''
s+='theorem query_trace_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :\n    (eval (fun a => H a.toBytes) (queryContinuation reply0095)).1.map (fun q => (q.1.toBytes,q.2)) =\n      ['+','.join(f'pair{i:04}' for i in range(96,112))+'] := by\n  unfold queryContinuation\n'
for j in range(8):
 prev=95 if j==0 else 95+2*j
 s+=f'  rw [query_pair_trace H _ {7-j} reply{prev:04} reply{96+2*j:04} reply{97+2*j:04} _ _\n    (by change H request{96+2*j:04} = reply{96+2*j:04}; exact recorded_answer{96+2*j:04} H h)\n    (by change H request{97+2*j:04} = reply{97+2*j:04}; exact recorded_answer{97+2*j:04} H h)]\n'
s+='  rfl\n#print axioms query_trace_of_recorded\n'
s+='''/-- Include the query absorb and every speculative pair read. This program
starts at the recorded request; its earlier transcript attachment is open. -/
def recordedQueryProgram : Program Bytes State AspisV8R19.Q22SamplerProgram.Result :=
  .ask request0095 (fun st => rename FS2.Duplex.Addr.toBytes (queryContinuation st))

theorem recorded_query_result (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H recordedQueryProgram).2 = (.ok queryNumbers,reply0101) := by
  rw [recordedQueryProgram, ask_result, recorded_answer0095 H h, eval_rename]
  exact query_continuation_of_recorded H h

theorem recorded_query_trace (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H recordedQueryProgram).1 =
      [pair0095,pair0096,pair0097,pair0098,pair0099,pair0100,pair0101,pair0102,
       pair0103,pair0104,pair0105,pair0106,pair0107,pair0108,pair0109,pair0110,pair0111] := by
  simp only [recordedQueryProgram, eval, recorded_answer0095 H h, eval_rename, mapView, Function.comp_def]
  rw [query_trace_of_recorded H h]
  rfl
#print axioms recorded_query_result
#print axioms recorded_query_trace
'''
write('AspisPinnedQueryContinuation',s+end)
segments=json.loads((rec/'P3-JOIN-R34-DATA.json').read_text())['segments']
# Spines contain segment names, never expanded concrete byte terms.
s='import AspisPinnedByteCertificates\n'+head
names=[x['name'] for x in segments]
for j,seg in enumerate(segments):
 a,z=seg['start'],seg['end'];name=seg['name']
 s+=f'def readBefore{j:03} : Bytes := (['+','.join(names[:j])+'] : List Bytes).flatten\n'
 s+=f'def readAfter{j:03} : Bytes := (['+','.join(names[j+1:])+'] : List Bytes).flatten\n'
 s+=f'theorem readSplit{j:03} : proofBytes = readBefore{j:03} ++ {name} ++ readAfter{j:03} := by\n'
 s+='  have spine : proofSegments = ['+','.join(names[:j])+f'] ++ {name} :: ['+','.join(names[j+1:])+'] := rfl\n'
 s+='  exact (congrArg List.flatten spine).trans (by\n    rw [List.flatten_append, List.flatten_cons]\n    exact (List.append_assoc _ _ _).symm)\n'
 s+=f'theorem readBefore{j:03}_length : readBefore{j:03}.length = {a} := by\n  unfold readBefore{j:03}\n  rw [List.length_flatten]\n  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, '+', '.join(n+'_length' for n in names[:j])+'] <;> omega\n'
 s+=f'theorem segmentRead{j:03} : slice proofBytes {a} {z-a} = {name} :=\n  slice_of_split _ _ _ _ _ _ readSplit{j:03} readBefore{j:03}_length {name}_length\n'
 s+=f'#print axioms segmentRead{j:03}\n'
write('AspisPinnedSegmentReads',s+end)
# A requested read is split only at the retained old segment boundaries.
def read_parts(a,n):
 cuts=sorted(set([a,a+n]+list(range(a+128,a+n,128))+[x['end'] for x in segments if a<x['end']<a+n]))
 return [(next(j for j,x in enumerate(segments) if x['start']<=lo and hi<=x['end']),lo,hi) for lo,hi in zip(cuts,cuts[1:])]
def local_read(name=''):
 return '  simp only [slice, '+(name+', ' if name else '')+'List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl\n'
def byte_compare(n,extra=''):
 lens='List.length_append, octets_length, List.length_cons, List.length_nil'+(' , '+extra if extra else '')
 return f'  all_goals apply eq_from_slices {2*n} 64 _ _ (by simp only [{lens}] <;> omega) (by simp only [{lens}] <;> omega)\n  all_goals intro i hi\n  all_goals interval_cases i\n'+local_read(extra).replace('  simp only', '  all_goals simp only')
def named_bytes(stem,lhs,rhs,extra=''):
 import re
 defs,n,rightdata=extra
 atoms=[];bydata={}
 def alias(expr):
  seq=[]
  def one(match):
   ns=tuple(int(x) for x in match[1].split(',') if x)
   if ns not in bydata:
    nm=f'{stem}Atom{len(atoms):03}';bydata[ns]=nm;atoms.append((nm,ns))
   nm=bydata[ns];seq.append((nm,len(ns)));return nm
  return re.sub(r'octets \[([0-9,]*)\]',one,expr),seq
 left_expr,left_seq=alias(lhs);right_expr,right_seq=alias(lit(rightdata));right=stem+'Right'
 text=''
 for nm,ns in atoms:
  text+=f'def {nm} : Bytes := '+lit(bytes(ns))+f'\ntheorem {nm}_length : {nm}.length = {len(ns)} := by rfl\n'
 text+=f'def {stem} : Bytes := {left_expr}\ndef {right} : Bytes := {right_expr}\n'
 text+=f'theorem {right}_source : {rhs} = {right} := by rfl\n'
 text+='attribute [local irreducible] '+' '.join(nm for nm,ns in atoms)+'\n'
 lengths=', '.join(nm+'_length' for nm,ns in atoms)
 for j in range(n):
  text+=f'theorem {stem}Cell{j:03} : slice {stem} {64*j} 64 = slice {right} {64*j} 64 := by\n'
  drops=[];active=set()
  for side,seq in [('L',left_seq),('R',right_seq)]:
   off=0
   for idx,(nm,size) in enumerate(seq):
    if off+size<=64*j:
     d=f'd{side}{idx}'
     text+=f'  have {d} : {nm}.drop {64*j-off} = [] := List.drop_eq_nil_of_le (by rw [{nm}_length] <;> omega)\n';drops.append(d)
    elif off<64*j+64:active.add(nm)
    off+=size
  args=', '.join([stem,right]+list(sorted(active))+[lengths]+drops)
  text+=local_read(args)
 text+=f'theorem {stem}_eq : {stem} = {rhs} := by\n  rw [{right}_source]\n'
 lens='List.length_append, List.length_cons, List.length_nil'
 text+=f'  apply eq_from_slices {n} 64 _ _ (by simp only [{stem}, {lengths}, {lens}] <;> omega) (by simp only [{right}, {lengths}, {lens}] <;> omega)\n  intro i hi\n  interval_cases i\n'
 for j in range(n):text+=f'  · exact {stem}Cell{j:03}\n'
 return text
def gen_read(s,name,a,n,value):
 parts=read_parts(a,n)
 for part,(j,lo,hi) in enumerate(parts):
  seg=segments[j];off=lo-seg['start'];size=hi-lo;rhs=value(lo,hi)
  s+=f'theorem {name}Part{part} : slice proofBytes {lo} {size} = {rhs} := by\n'
  s+=f'  rw [← slice_slice proofBytes {seg["start"]} {seg["end"]-seg["start"]} {off} {size} (by omega), segmentRead{j:03}]\n'
  s+=local_read(seg['name'])
 return s,parts
# Leaves are linked to the original opening reads; no semantic parser needed.
for t in forest:
 k=t['kind'];s=f'import AspisPinnedSegmentReads\nimport AspisPinnedTree{k}Data\n'+head
 for leaf in t['leaves']:
  pos=leaf['pos'];o=10055+832*pos;i=leaf['pair'];pa,ps,sa=(o,480,o+608) if k==0 else ((o+480,128,o+640) if k==1 else (o+672,128,o+800))
  for nm,a,n in [(f'leaf{k}_{pos}Payload',pa,ps),(f'leaf{k}_{pos}Salt',sa,32)]:
   s,parts=gen_read(s,nm,a,n,lambda lo,hi:lit(b[lo:hi]))
   s+=f'theorem {nm} : slice proofBytes {a} {n} = {lit(b[a:a+n])} := by\n'
   for part,(j,lo,hi) in enumerate(parts[:-1]):s+=f'  rw [slice_join proofBytes {lo} {hi-lo} {a+n-hi}]\n'
   s+='  rw ['+', '.join(f'{nm}Part{p}' for p in range(len(parts)))+']\n'
   s+=byte_compare((n+127)//128)
  s+=f'theorem tree{k}Leaf{pos:02}_address : leaf pinnedParsed {k} {pos} = request{i:04} := by\n'
  if k==0:
   s+=f'  change BinMerkle32Leaf.leafInput 113 ((slice proofBytes {o} 832).take 480) (slice (slice proofBytes {o} 832) 608 32) = _\n'
   s+=f'  have packed : (slice proofBytes {o} 832).take 480 = slice proofBytes {o} 480 := by simp only [slice, List.take_take]; rfl\n  rw [packed, slice_slice proofBytes {o} 832 608 32 (by omega), leaf{k}_{pos}Payload, leaf{k}_{pos}Salt]\n'
  else:
   relative=480 if k==1 else 672;saltoff=640 if k==1 else 800;tag=241 if k==1 else 114
   s+=f'  change BinMerkle32Leaf.leafInput {tag} (slice (slice proofBytes {o} 832) {relative} 128) (slice (slice proofBytes {o} 832) {saltoff} 32) = _\n  rw [slice_slice proofBytes {o} 832 {relative} 128 (by omega), slice_slice proofBytes {o} 832 {saltoff} 32 (by omega), leaf{k}_{pos}Payload, leaf{k}_{pos}Salt]\n'
  s+=f'  unfold BinMerkle32Leaf.leafInput request{i:04}\n'
  s+=byte_compare(5 if k==0 else 2, 'segment020, segment022' if i==136 else '')
  s+=f'#print axioms tree{k}Leaf{pos:02}_address\n'
 starts=[s.index(f'theorem leaf{k}_{l["pos"]}PayloadPart0') for l in t['leaves']]+[len(s)]
 common=s[:starts[0]]
 groups=[]
 for group in range(6):
  nm=f'AspisPinnedTree{k}LeafGroup{group:02}';groups.append(nm)
  write(nm,common+s[starts[4*group]:starts[min(4*group+4,22)]]+end)
 write(f'AspisPinnedTree{k}Leaves',''.join('import '+n+'\n' for n in groups))
# Each full slot is read by at-most-1024-byte pieces. Only byte identity in
# a piece is reduced; the runner uses opaque tails and symbolic level lemmas.
for t in forest:
 k=t['kind'];start=t['start'];count=t['count'];cap=t['capacity'];stop=start+32*cap;pad=32*(cap-count)
 s=f'import AspisPinnedSegmentReads\nimport AspisPinnedTree{k}Data\n'+head
 pieces=read_parts(start,32*cap)
 for part,(j,lo,hi) in enumerate(pieces):
  seg=segments[j];off=lo-seg['start'];size=hi-lo
  # all old node-region boundaries align to words
  assert (lo-start)%32==0 and (hi-start)%32==0
  low=(lo-start)//32;high=min((hi-start)//32,count)
  ws=[f'tree{k}Word{z:03}' for z in range(low,high)]
  zeros=max(0,(hi-start)//32-max(low,count))*32
  expr=(' ++ '.join(ws)+ ' ++ ' if ws else '')+f'List.replicate {zeros} 0'
  s+=f'def tree{k}Piece{part} : Bytes := {expr}\n'
  s+=f'theorem tree{k}Piece{part}_read : slice proofBytes {lo} {size} = tree{k}Piece{part} := by\n'
  s+=f'  rw [← slice_slice proofBytes {seg["start"]} {seg["end"]-seg["start"]} {off} {size} (by omega), segmentRead{j:03}]\n'
  s+=local_read(seg['name'])
 s+='attribute [local irreducible] '+ ' '.join([f'tree{k}Word{z:03}' for z in range(count)]+[f'tree{k}Piece{p}' for p in range(len(pieces))])+'\n'
 boundaries=sorted(set([(lo-start)//32 for _,lo,hi in pieces]+[(hi-start)//32 for _,lo,hi in pieces]))
 for z in boundaries:
  value=f'tree{k}Tail{z:03} ++ List.replicate {pad} 0' if z<count else f'List.replicate {32*(cap-z)} 0'
  s+=f'def tree{k}Padded{z:03} : Bytes := {value}\n'
 for part,(_,lo,hi) in enumerate(pieces):
  low=(lo-start)//32;high=(hi-start)//32
  s+=f'theorem tree{k}PaddedStep{part} : tree{k}Padded{low:03} = tree{k}Piece{part} ++ tree{k}Padded{high:03} := by\n'
  defs=[f'tree{k}Padded{low:03}',f'tree{k}Padded{high:03}',f'tree{k}Piece{part}']+[f'tree{k}Tail{z:03}' for z in range(low,min(high,count))]
  if low<count<=high:defs.append(f'tree{k}Tail{count:03}')
  s+='  simp only ['+', '.join(defs)+', List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]\n'
 s+=f'theorem tree{k}Padded_chain : tree{k}Padded000 = '+ ' ++ '.join([f'tree{k}Piece{part}' for part in range(len(pieces))]+['[]'])+' := by\n'
 s+='  rw ['+', '.join(f'tree{k}PaddedStep{part}' for part in range(len(pieces)))+f']\n  all_goals simp only [tree{k}Padded{cap:03}, List.replicate_zero, List.append_assoc, List.append_nil]\n'
 s+=f'theorem tree{k}Slot_read : slice proofBytes {start} {32*cap} = tree{k}Tail000 ++ List.replicate {pad} 0 := by\n'
 for part,(j,lo,hi) in enumerate(pieces[:-1]):s+=f'  rw [slice_join proofBytes {lo} {hi-lo} {stop-hi}]\n'
 s+='  rw ['+', '.join(f'tree{k}Piece{part}_read' for part in range(len(pieces)))+']\n'
 s+=f'  change _ = tree{k}Padded000\n  rw [tree{k}Padded_chain]\n  simp only [List.append_assoc, List.append_nil]\n'
 s+=f'#print axioms tree{k}Slot_read\n';write(f'AspisPinnedTree{k}SlotBytes',s+end)
for t in forest:
 k=t['kind'];s=f'import AspisPinnedTree{k}Data\nimport AspisPinnedQueryContinuation\nimport AspisPinnedCountCertificates\n'+head
 def nums(xs):return '['+','.join(map(str,xs))+']'
 for height,level in enumerate(t['levels']):
  steps=level['steps'];m=len(steps);n=len(level['live']);is_=[i for i,p in level['live']];ns=[i for i,p in level['next']];c=sum(not x['both'] for x in steps)
  s+=f'theorem tree{k}CountLevel{height:02} : countLevel {n} {nums(is_)} = ({nums(ns)},{c}) := by\n'
  s+=f'  have step{m} : countLevel {n-m} [] = ([],0) := count_nil _\n'
  for j in reversed(range(m)):
   st=steps[j];idx=st['index'];rem=is_[sum(2 if x['both'] else 1 for x in steps[:j]):];rest=rem[2 if st['both'] else 1:];cc=sum(not x['both'] for x in steps[j+1:])
   s+=f'  have step{j} : countLevel {n-j} {nums(rem)} = ({nums(ns[j:])},{cc+(not st["both"])}) := by\n'
   if st['both']:s+=f'    exact count_pair {n-j-1} {idx} {idx+1} {nums(rest)} {nums(ns[j+1:])} {cc} (by constructor <;> omega) step{j+1}\n'
   else:
    unpaired=f'(by change decide (paired {idx} {rest[0]}) = false; rw [decide_eq_false_iff_not]; unfold paired; omega)' if rest else '(by rfl)'
    s+=f'    exact count_single {n-j-1} {idx} {nums(rest)} {nums(ns[j+1:])} {cc} {unpaired} step{j+1}\n'
  s+='  exact step0\n'
 for height in reversed(range(19)):
  is_=[i for i,p in (t['initial'] if height==0 else t['levels'][height-1]['next'])];c=sum(not st['both'] for lv in t['levels'][height:] for st in lv['steps'])
  s+=f'theorem tree{k}NodeCount{height:02} : nodeCount {18-height} {nums(is_)} = {c} := by\n'
  if height==18:s+='  rfl\n'
  else:s+=f'  rw [nodeCount]\n  simp only [List.length_cons, List.length_nil]\n  rw [tree{k}CountLevel{height:02}]\n  all_goals simp only [tree{k}NodeCount{height+1:02}]\n'
 s+=f'theorem tree{k}Formed : AspisOneTx.wellFormedB 22 (tree{k}Live00.map Prod.fst) := by\n  simp [AspisOneTx.wellFormedB, tree{k}Live00, List.pairwise_cons]\n'
 s+=f'theorem tree{k}Sorted : AspisOneTx.sortedAll pinnedQueries {k} = {nums(t["order"])} := by\n  apply sorted_all_cert\n'
 s+='  · apply (List.perm_ext_iff_of_nodup (by simp [List.nodup_cons]) (List.nodup_range (n := 22))).mpr\n    intro x\n    simp only [List.mem_cons, List.mem_nil_iff, List.mem_range, or_false]\n    omega\n'
 s+=f'  · simp [index, pinnedQueries, queryNumbers, List.pairwise_cons]\n'
 s+=f'#print axioms tree{k}NodeCount00\n#print axioms tree{k}Formed\n#print axioms tree{k}Sorted\n';write(f'AspisPinnedTree{k}Counts',s+end)
# A leaf-ingestion bridge is independent of the level certificates. Query
# indices are certified on the 22-position carrier; each hash remains symbolic.
for t in forest:
 k=t['kind'];s=f'import AspisPinnedTree{k}Leaves\nimport AspisPinnedTree{k}Counts\nimport AspisHonestSparseLeaves\n'+head
 s+=f'theorem tree{k}HashLeaves_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :\n    (eval H (hashLeaves pinnedParsed pinnedQueries {k} (AspisOneTx.sortedAll pinnedQueries {k}) [])).2 = some tree{k}Live00 := by\n'
 s+=f'  rw [tree{k}Sorted]\n'
 s+=f'  have sorted : ('+nums(t['order'])+f'.map (index pinnedQueries {k})).Pairwise (· < ·) := by\n    simp [index, pinnedQueries, queryNumbers, List.pairwise_cons]\n'
 s+=f'  rw [HonestSparseLeaves.hashLeaves_forward H pinnedParsed pinnedQueries {k} _ [] sorted (by simp)]\n'
 s+='  simp only [List.reverse_nil, List.nil_append, List.map_cons, List.map_nil]\n'
 s+='  rw ['+', '.join(f'tree{k}Leaf{l["pos"]:02}_address, recorded_answer{l["pair"]:04} H h' for l in t['leaves'])+']\n'
 s+=f'  rfl\n#print axioms tree{k}HashLeaves_of_recorded\n';write(f'AspisPinnedTree{k}HashLeaves',s+end)
# Semantic rows: typed four-byte encodings discharge canonicality uniformly.
# Only bounded byte identities are checked concretely; parsing uses the existing
# symbolic semanticRows_cons equation for each of the 27 rows.
cursor=48;sem=[]
for row in range(27):
 tag,size=(1,32) if row==2 else ((3,32) if row==14 else ((2,896) if 15<=row<=24 else ((4,3712) if row==25 else ((5,928) if row==26 else (0,0)))))
 stored=size//2 if row>=14 else size
 assert b[cursor:cursor+5]==bytes([tag])+size.to_bytes(4,'little')
 phys=b[cursor+5:cursor+5+stored];assert row<14 or all(int.from_bytes(phys[j:j+4],'little')<2147483647 for j in range(0,len(phys),4))
 sem.append(dict(row=row,start=cursor,size=size,stored=stored,physical=phys));cursor+=5+stored
assert cursor==7031
for spec in sem:
 row=spec['row'];a=spec['start'];stored=spec['stored'];physical=spec['physical']
 s='import AspisPinnedSegmentReads\nimport AspisHonestCompactRows\nimport AspisHonestEncodingCanonical\n'+head
 s+='open HonestCompactRows\n'
 # Bound data chunks at 128 physical bytes, and at existing proof segments.
 cuts=sorted(set([0,stored]+list(range(128,stored,128))))
 chunknames=[]
 for j,(lo,hi) in enumerate(zip(cuts,cuts[1:])):
  nm=f'sem{row:02}Part{j:02}';chunknames.append(nm);data=physical[lo:hi]
  if row>=14:
   assert lo%4==0 and hi%4==0
   ns=[int.from_bytes(data[z:z+4],'little') for z in range(0,len(data),4)]
   s+=f'def {nm} : Bytes := (['+','.join(map(str,ns))+'] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))\n'
   s+=f'theorem {nm}_canonical : canonical {nm} := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _\n'
   s+=f'theorem {nm}_length : {nm}.length = {hi-lo} := by\n  simp only [{nm}, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]\n'
  else:
   s+=f'def {nm} : Bytes := {lit(data)}\ntheorem {nm}_length : {nm}.length = {hi-lo} := by rfl\n'
  s,parts=gen_read(s,nm,a+5+lo,hi-lo,lambda x,y:lit(b[x:y]))
  s+=f'theorem {nm}_read : slice proofBytes {a+5+lo} {hi-lo} = {nm} := by\n'
  for _,x,y in parts[:-1]:s+=f'  rw [slice_join proofBytes {x} {y-x} {a+5+hi-y}]\n'
  s+='  rw ['+', '.join(nm+f'Part{p}' for p in range(len(parts)))+']\n  all_goals rfl\n'
 s+=f'def sem{row:02}Physical : Bytes := '+(' ++ '.join(chunknames+['[]']))+'\n'
 s+=f'theorem sem{row:02}Physical_length : sem{row:02}Physical.length = {stored} := by\n  simp only [sem{row:02}Physical, List.length_append, List.length_nil'+''.join(', '+n+'_length' for n in chunknames)+']\n'
 if row>=14:
  s+=f'theorem sem{row:02}Physical_canonical : canonical sem{row:02}Physical := by\n  unfold sem{row:02}Physical\n'
  for nm in chunknames:s+=f'  apply HonestEncodingCanonical.append _ _ {nm}_canonical\n'
  s+='  simp [canonical]\n'
 if chunknames:s+='attribute [local irreducible] '+' '.join(chunknames)+'\n'
 s+=f'theorem sem{row:02}Physical_read : slice proofBytes {a+5} {stored} = sem{row:02}Physical := by\n'
 if stored:
  for lo,hi in zip(cuts[:-2],cuts[1:-1]):s+=f'  rw [slice_join proofBytes {a+5+lo} {hi-lo} {stored-hi}]\n'
  s+='  rw ['+', '.join(n+'_read' for n in chunknames)+']\n'
  s+='  simp only [sem'+f'{row:02}'+'Physical, List.append_nil, List.append_assoc]\n'
 else:s+='  rfl\n'
 # Header reads can cross the original segment split; gen_read handles that.
 nm=f'sem{row:02}Header';s,parts=gen_read(s,nm,a,5,lambda lo,hi:lit(b[lo:hi]))
 s+=f'theorem {nm}_read : slice proofBytes {a} 5 = header {row} := by\n'
 for j,(_,lo,hi) in enumerate(parts[:-1]):s+=f'  rw [slice_join proofBytes {lo} {hi-lo} {a+5-hi}]\n'
 s+='  rw ['+', '.join(f'{nm}Part{j}' for j in range(len(parts)))+']\n  all_goals rfl\n'
 s+=f'def sem{row:02}Logical : Bytes := header {row} ++ '+(f'expand {spec["size"]//32} sem{row:02}Physical' if row>=14 else f'sem{row:02}Physical')+'\n'
 s+=f'#print axioms sem{row:02}Physical_read\n';write(f'AspisPinnedSemanticRow{row:02}',s+end)
s=''.join(f'import AspisPinnedSemanticRow{i:02}\n' for i in range(27))+head+'open HonestCompactRows\n'
s+='def pinnedSemanticRows : List Bytes := ['+','.join(f'sem{i:02}Logical' for i in range(27))+']\n'
for row in reversed(range(28)):
 a=7031 if row==27 else sem[row]['start'];remaining=7031-a;lst='['+','.join(f'sem{i:02}Logical' for i in range(row,27))+']'
 s+=f'theorem semanticParse{row:02} : semanticRows {27-row} {row} (slice proofBytes {a} {remaining}) = some {lst} := by\n'
 if row==27:s+='  rfl\n';continue
 stored=sem[row]['stored'];next_a=a+5+stored
 s+=f'  rw [slice_join proofBytes {a} {5+stored} {7031-next_a}, slice_join proofBytes {a} 5 {stored}, sem{row:02}Header_read, sem{row:02}Physical_read]\n'
 s+=f'  rw [semanticRows_cons {26-row} {row} sem{row:02}Physical sem{row:02}Physical_length '+(f'(fun _ => sem{row:02}Physical_canonical)' if row>=14 else '(by omega)')+']\n'
 s+=f'  rw [semanticParse{row+1:02}]\n  rfl\n'
s+='attribute [local irreducible] semanticRows\ntheorem pinned_semantic_rows : pinnedParsed.semantic = pinnedSemanticRows := by\n  change (semanticRows 27 0 (slice proofBytes 48 6983)).getD [] = _\n  rw [semanticParse00]\n  rfl\n#print axioms semanticParse00\n#print axioms pinned_semantic_rows\n'
write('AspisPinnedSemanticParse',s+end)
s='import AspisPinnedSemanticParse\nimport AspisPinnedMergedCertificates\nimport AspisPinnedRecordedAnswers\n'+head+'open HonestCompactRows OraclePortBatchDraft\nattribute [local irreducible] semanticRows proofBytes SemanticRecordCodec.decodeState\n'
for k,a,i in [(0,16,464),(2,7751,1080)]:
 assert b[a:a+32]==rows[i][1]
 nm=f'committed{k}';s,parts=gen_read(s,nm,a,32,lambda lo,hi:lit(b[lo:hi]))
 s+=f'theorem committed{k}_read : slice proofBytes {a} 32 = {lit(b[a:a+32])} := by\n'
 for _,lo,hi in parts[:-1]:s+=f'  rw [slice_join proofBytes {lo} {hi-lo} {a+32-hi}]\n'
 s+='  rw ['+', '.join(f'{nm}Part{p}' for p in range(len(parts)))+']\n  all_goals rfl\n'
 s+=f'theorem committed{k}_root : committedRoot pinnedParsed {k} = reply{i:04} := by\n  change (SemanticRecordCodec.decodeState (slice proofBytes {a} 32)).getD (fun _ => 0) = _\n  rw [committed{k}_read, decode_word _ (by rfl)]\n  rfl\n'
assert sem[2]['physical']==rows[793][1]
s+='''theorem committed1_root : committedRoot pinnedParsed 1 = reply0793 := by
  change (SemanticRecordCodec.decodeState ((pinnedParsed.semantic[2]?.getD []).drop 5)).getD (fun _ => 0) = _
  rw [pinned_semantic_rows]
  change (SemanticRecordCodec.decodeState (sem02Logical.drop 5)).getD (fun _ => 0) = _
  have drop : sem02Logical.drop 5 = sem02Physical := by
    rw [sem02Logical, ← header_length 2, List.drop_left]
  rw [drop, decode_word _ sem02Physical_length]
  rfl
#print axioms committed0_root
#print axioms committed1_root
#print axioms committed2_root
'''
write('AspisPinnedCommittedRoots',s+end)
# A full slot joins hashes, exact stored words, counts/padding and the root.
for t in forest:
 k=t['kind'];cnt=t['count'];cap=t['capacity'];start=t['start'];pad=32*(cap-cnt);last=t['root_pair']
 s=f'import AspisPinnedTree{k}Levels\nimport AspisPinnedTree{k}HashLeaves\nimport AspisPinnedTree{k}SlotBytes\nimport AspisPinnedCommittedRoots\n'+head+'open OraclePortBatchDraft\nattribute [local irreducible] proofBytes semanticRows runLevels hashLeaves\n'+f'attribute [local irreducible] tree{k}Tail000\n'
 s+=f'''/-- Complete unchanged merged slot for tree {k}, conditional ONLY on finite
recorded agreement. Real SHA-256 agreement is MEASURED in F1B, not proved here.
This model result does not assert source refinement or full acceptance. -/
theorem merged_tree{k}_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (AspisOneTx.verifyMerged pinnedParsed pinnedQueries {k})).2 = true := by
  have count : nodeCount 18 (tree{k}Live00.map Prod.fst) = {cnt} := tree{k}NodeCount00
  have len : (tree{k}Tail000 ++ List.replicate {pad} (0 : Fin 256)).length = {32*cap} := by
    rw [List.length_append, tree{k}Tail000_length, List.length_replicate]
  have padding : (tree{k}Tail000 ++ List.replicate {pad} (0 : Fin 256)).drop {32*cnt} = List.replicate {pad} 0 := by
    rw [← tree{k}Tail000_length, List.drop_left]
  have take : (tree{k}Tail000 ++ List.replicate {pad} (0 : Fin 256)).take {32*cnt} = tree{k}Tail000 := by
    rw [← tree{k}Tail000_length, List.take_left]
  have inPlace : (eval H (AspisOneTx.verifyInPlaceB 22 (committedRoot pinnedParsed {k}) tree{k}Live00 tree{k}Tail000)).2 = true := by
    have guard : AspisOneTx.wellFormedB 22 (tree{k}Live00.map Prod.fst) ∧ tree{k}Tail000.length % 32 = 0 :=
      ⟨tree{k}Formed, by rw [tree{k}Tail000_length]⟩
    rw [AspisOneTx.verifyInPlaceB, ite_eq_left guard]
    simp only [eval_bind, tree{k}Levels00_of_recorded H h, committed{k}_root, eval, and_self, decide_true]
  simp only [AspisOneTx.verifyMerged, AspisOneTx.slotB, eval_bind, tree{k}HashLeaves_of_recorded H h]
  change (eval H (AspisOneTx.tailB 22 {cap} {start} pinnedParsed {k} tree{k}Live00)).2 = true
  apply tail_forward H 22 {cap} {start} {k} {cnt} pinnedParsed tree{k}Live00
    (tree{k}Tail000 ++ List.replicate {pad} 0) tree{k}Formed count
    tree{k}Slot_read (by omega) len padding
  rw [take]
  exact inPlace
#print axioms merged_tree{k}_of_recorded
'''
 write(f'AspisPinnedMergedTree{k}',s+end)
s=''.join(f'import AspisPinnedMergedTree{k}\n' for k in range(3))+head
s+='''/-- All three unchanged merged slots under the sole finite-answer condition.
For real SHA-256 that condition is MEASURED, not proved by this theorem. -/
theorem merged_all_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (AspisOneTx.verifyMergedAll pinnedParsed pinnedQueries)).2 = true := by
  simp only [AspisOneTx.verifyMergedAll, AspisOneTx.mergedPrograms, List.map_cons,
    List.map_nil, OraclePortShortCircuit.short, eval_bind,
    merged_tree0_of_recorded H h, merged_tree1_of_recorded H h,
    merged_tree2_of_recorded H h, ite_true, eval]
#print axioms merged_all_of_recorded
'''
write('AspisPinnedMergedAll',s+end)
print('checked' if check else 'emitted','provenance, lookup lemmas and tree/query shape inventory',[(x['count'],x['root_pair']) for x in forest])
# Early transcript messages, expanded by the symbolic append law. These are
# byte/layout certificates; they assert no semantic polynomial equation.
for spec in sem:
 row=spec['row'];a=spec['start'];stored=spec['stored'];physical=spec['physical'];logical=b[a:a+5]+(b''.join(physical[j:j+16]+bytes(16) for j in range(0,stored,16)) if row>=14 else physical)
 s=f'import AspisPinnedSemanticRow{row:02}\nimport AspisPinnedExpansionCertificates\n'+head+'open HonestCompactRows\n'
 s+=f'def sem{row:02}MessageBytes : Bytes := {lit(logical)}\n'
 s+=f'theorem sem{row:02}Header_bytes : header {row} = {lit(b[a:a+5])} := by rfl\n'
 chunks=[physical[j:j+128] for j in range(0,len(physical),128)]
 if row>=14:
  for j,data in enumerate(chunks):
   nm=f'sem{row:02}Part{j:02}';exp=b''.join(data[z:z+16]+bytes(16) for z in range(0,len(data),16));n=len(data)//16
   s+=f'theorem {nm}_expand : expand {n} {nm} = {lit(exp)} := by\n'
   s+=f'  have len : (expand {n} {nm}).length = {len(exp)} := Parser.model_expand_length _ _ (by rw [{nm}_length])\n'
   s+=f'  apply eq_from_slices {(len(exp)+63)//64} 64 _ _ (by rw [len] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)\n  intro i hi\n  interval_cases i\n'
   s+=local_read('expand, '+nm+', List.range_succ, List.range_zero, List.map_append, List.map_singleton, List.flatten_append, List.flatten_cons, List.flatten_nil, List.flatten_singleton').replace('  simp only','  all_goals simp only')
 expanded=[b''.join(data[z:z+16]+bytes(16) for z in range(0,len(data),16)) for data in chunks] if row>=14 else [physical]
 expanded_expr=lit(b[a:a+5])+' ++ ('+' ++ '.join(lit(x) for x in expanded)+')'
 s+=named_bytes(f'sem{row:02}ExpandedBytes',expanded_expr,f'sem{row:02}MessageBytes',(f'sem{row:02}MessageBytes',(len(logical)+63)//64,logical))
 s+='attribute [local irreducible] '+ ' '.join([f'sem{row:02}Physical',f'sem{row:02}MessageBytes']+[f'sem{row:02}Part{j:02}' for j in range(len(chunks))])+'\n'
 s+=f'theorem sem{row:02}Logical_bytes : sem{row:02}Logical = sem{row:02}MessageBytes := by\n  rw [sem{row:02}Logical, sem{row:02}Header_bytes]\n'
 if row>=14:
  s+=f'  rw [sem{row:02}Physical]\n  simp only [List.append_nil]\n'
  for j in reversed(range(1,len(chunks))):
   left=sum(len(x) for x in chunks[:j])//16;right=len(chunks[j])//16
   lengths=', '.join(f'sem{row:02}Part{z:02}_length' for z in range(j))
   s+=f'  rw [expand_append {left} {right} _ _ (by simp only [List.length_append, {lengths}])]\n'
  s+='  rw ['+', '.join(f'sem{row:02}Part{j:02}_expand' for j in range(len(chunks)))+']\n'
 else:
  s+=f'  rw [sem{row:02}Physical]\n'
  if chunks:s+=f'  unfold sem{row:02}Part00\n'
 s+=f'  with_unfolding_all exact sem{row:02}ExpandedBytes_eq\n'
 s+=f'theorem sem{row:02}Logical_length : sem{row:02}Logical.length = {len(logical)} := by\n  rw [sem{row:02}Logical_bytes]\n  simp only [sem{row:02}MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]\n'
 s+=f'#print axioms sem{row:02}Logical_bytes\n';write(f'AspisPinnedSemanticMessage{row:02}',s+end)
print('semantic message certificates emitted' if not check else 'semantic message certificates checked')
# Opening rows 27..31 use the same stored bytes, not a free message supplier.
for row,a,size in [(27,7031,464),(28,7495,32),(29,7527,224),(30,7751,256),(31,8007,2048)]:
 physical=b[a:a+size];payload=b''.join(physical[z:z+16]+bytes(16) for z in range(0,size,16)) if row==27 else physical
 logical=len(payload).to_bytes(4,'little')+payload
 s='import AspisPinnedSegmentReads\nimport AspisPinnedExpansionCertificates\n'+head
 s+=f'def row{row}Physical : Bytes := {lit(physical)}\n'
 s+=f'theorem row{row}Physical_length : row{row}Physical.length = {size} := by\n  simp only [row{row}Physical, List.length_append, octets_length, List.length_cons, List.length_nil]\n'
 vals=[lit(b[lo:hi]) for _,lo,hi in read_parts(a,size)]
 readexpr=vals[-1]
 for v in reversed(vals[:-1]):readexpr=v+' ++ ('+readexpr+')'
 s+=named_bytes(f'row{row}ReadBytes',readexpr,f'row{row}Physical',(f'row{row}Physical',(size+63)//64,physical))
 nm=f'row{row}Stored';s,parts=gen_read(s,nm,a,size,lambda lo,hi:lit(b[lo:hi]))
 s+=f'theorem row{row}Physical_read : slice proofBytes {a} {size} = row{row}Physical := by\n'
 for _,lo,hi in parts[:-1]:s+=f'  rw [slice_join proofBytes {lo} {hi-lo} {a+size-hi}]\n'
 s+='  rw ['+', '.join(nm+f'Part{p}' for p in range(len(parts)))+']\n'
 s+=f'  all_goals with_unfolding_all exact row{row}ReadBytes_eq\n'
 if row==27:
  chunks=[physical[z:z+128] for z in range(0,size,128)]
  for j,data in enumerate(chunks):
   nm=f'row27Part{j}';exp=b''.join(data[z:z+16]+bytes(16) for z in range(0,len(data),16));n=len(data)//16
   s+=f'def {nm} : Bytes := {lit(data)}\ntheorem {nm}_length : {nm}.length = {len(data)} := by rfl\n'
   s+=f'theorem {nm}_expand : expand {n} {nm} = {lit(exp)} := by\n'
   s+=f'  have len : (expand {n} {nm}).length = {len(exp)} := Parser.model_expand_length _ _ (by rw [{nm}_length])\n'
   s+=f'  apply eq_from_slices {(len(exp)+63)//64} 64 _ _ (by rw [len] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)\n  intro i hi\n  interval_cases i\n'
   s+=local_read('expand, '+nm+', List.range_succ, List.range_zero, List.map_append, List.map_singleton, List.flatten_append, List.flatten_cons, List.flatten_nil, List.flatten_singleton').replace('  simp only','  all_goals simp only')
  s+=f'theorem row27Physical_parts : row27Physical = '+ ' ++ '.join(f'row27Part{j}' for j in range(len(chunks)))+' := by\n'
  s+=f'  unfold row27Physical '+ ' '.join(f'row27Part{j}' for j in range(len(chunks)))+'\n  rfl\n'
 s+=f'def row{row}MessageBytes : Bytes := {lit(logical)}\n'
 s+=f'theorem row{row}Message_length : row{row}MessageBytes.length = {len(logical)} := by\n  simp only [row{row}MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]\n'
 expanded_chunks=[b''.join(chunk[z:z+16]+bytes(16) for z in range(0,len(chunk),16)) for chunk in chunks] if row==27 else [physical]
 frameexpr=lit(len(payload).to_bytes(4,'little'))+' ++ ('+' ++ '.join(lit(x) for x in expanded_chunks)+')'
 s+=named_bytes(f'row{row}FramedBytes',frameexpr,f'row{row}MessageBytes',(f'row{row}MessageBytes',(len(logical)+63)//64,logical))
 s+=f'theorem row{row}Model_bytes : rowBytes pinnedParsed {row} = row{row}MessageBytes := by\n'
 if row==27:
  s+='  change framed (expand 29 (slice proofBytes 7031 464)) = _\n  rw [row27Physical_read]\n'
  s+='  have len : (expand 29 row27Physical).length = 928 := Parser.model_expand_length _ _ (by rw [row27Physical_length])\n'
  s+='  unfold framed\n  rw [len, row27Physical_parts]\n'
  for j in reversed(range(1,len(chunks))):
   left=sum(len(x) for x in chunks[:j])//16;right=len(chunks[j])//16
   lengths=', '.join(f'row27Part{z}_length' for z in range(j))
   s+=f'  rw [expand_append {left} {right} _ _ (by simp only [List.length_append, {lengths}])]\n'
  s+='  rw ['+', '.join(f'row27Part{j}_expand' for j in range(len(chunks)))+']\n'
 else:
  s+=f'  change framed (slice proofBytes {a} {size}) = _\n  rw [row{row}Physical_read]\n  unfold framed\n  rw [row{row}Physical_length]\n  unfold row{row}Physical\n'
 s+=f'  have hdr : le32 {len(payload)} = {lit(len(payload).to_bytes(4,"little"))} := by rfl\n  rw [hdr]\n  with_unfolding_all exact row{row}FramedBytes_eq\n'
 s+=f'#print axioms row{row}Model_bytes\n';write(f'AspisPinnedOpeningMessage{row}',s+end)
# Exact erased carriers and their recorded absorb addresses.
for row in range(1,32):
 absorb=3*row+1 if row<=26 else 83+3*(row-27)
 prev=3*row if row<=26 else (82 if row==27 else absorb-1)
 msg=(rows[absorb][0][2] if row<27 else b''.join(rows[absorb][0][2:]))
 modelname=f'sem{row:02}MessageBytes' if row<27 else f'row{row}MessageBytes'
 s=f'import AspisPinned'+(f'SemanticMessage{row:02}' if row<27 else f'OpeningMessage{row}')+'\nimport AspisPinnedSemanticParse\nimport AspisPinnedRecordedAnswers\n'+head+'attribute [local irreducible] semanticRows\n'
 if row<27:
  assert msg==b[sem[row]['start']:sem[row]['start']+5]+(b''.join(sem[row]['physical'][z:z+16]+bytes(16) for z in range(0,sem[row]['stored'],16)) if row>=14 else sem[row]['physical'])
  s+=f'theorem frame{row:02}Model_bytes : rowBytes pinnedParsed {row} = {modelname} := by\n  change (pinnedParsed.semantic[{row}]?.getD []) = _\n  rw [pinned_semantic_rows]\n  exact sem{row:02}Logical_bytes\n'
 else:s+=f'theorem frame{row:02}Model_bytes : rowBytes pinnedParsed {row} = {modelname} := row{row}Model_bytes\n'
 s+=f'theorem frame{row:02}Bound : {modelname}.length ≤ SelectedTranscriptParams.D := by\n  change {modelname}.length ≤ 3717\n  simp only [{modelname}, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega\n'
 s+=f'def row{row:02}Carrier : SelectedTranscriptParams.Message := ⟨{modelname},frame{row:02}Bound⟩\n'
 s+=f'theorem row{row:02}Erased : LiteralTranscript.erase (pinnedInput.proof {row}) = .payload row{row:02}Carrier := by\n'
 s+=f'  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed {row}) = _\n'
 s+=f'  rw [Messages.baseMsgs, ite_eq_right (by omega : ({row}:Nat) ≠ 0), ite_eq_left (by omega : ({row}:Nat)<33)]\n'
 s+='  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl\n'
 s+=f'  rw [view, frame{row:02}Model_bytes]\n'
 s+=f'  have bounded : Messages.bounded {modelname} = row{row:02}Carrier := Subtype.ext (Messages.bounded_exact _ frame{row:02}Bound)\n  rw [bounded]\n  rfl\n'
 concrete=lit(rows[prev][1])+' ++ '+lit(bytes([0,160+row]))+' ++ '+lit(msg)
 s+=named_bytes(f'frame{row:02}Concrete',concrete,f'request{absorb:04}',(', '.join([modelname,f'request{absorb:04}']),(34+len(msg)+63)//64,b''.join(rows[absorb][0])))
 s+=f'attribute [local irreducible] {modelname}\n'
 s+=f'theorem frame{row:02}Address : RawTranscriptFrameBytes.absorb reply{prev:04} {row} row{row:02}Carrier.val = request{absorb:04} := by\n'
 s+=f'  have stateBytes : bytes reply{prev:04} = {lit(rows[prev][1])} := byteState_bytes _ (by rfl)\n'
 s+=f'  rw [RawTranscriptFrameBytes.absorb, stateBytes]\n  unfold row{row:02}Carrier {modelname} RawTranscriptFrameBytes.label\n  with_unfolding_all exact frame{row:02}Concrete_eq\n'
 s+=f'#print axioms row{row:02}Erased\n#print axioms frame{row:02}Address\n';write(f'AspisPinnedTranscriptFrame{row:02}',s+end)
for row in range(31):
 s='import AspisPinnedTranscriptCertificates\nimport AspisPinnedTranscriptData\nimport AspisPinnedRecordedAnswers\n'
 if row:s+=f'import AspisPinnedTranscriptState{row-1:02}\nimport AspisPinnedTranscriptFrame{row:02}\n'
 s+=head+'attribute [local irreducible] semanticRows AspisR33.transcriptR33\n'
 absorb=0 if row==0 else (3*row+1 if row<=26 else 83+3*(row-27))
 outpair=3 if row==0 else (82 if row==26 else absorb+2)
 prev=3*row if row<=26 else (82 if row==27 else absorb-1)
 s+=f'theorem transcript_state{row+1:02}_of_recorded (D : LiteralByteProtocol.Decoder)\n    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :\n    UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (pinnedTranscript D E H {row+1})) = reply{outpair:04} := by\n'
 s+=f'  rw [transcript_state_next]\n  change (eval H (LiteralByteSampler.samp {row} (pinnedTranscript D E H {row})\n    ((AspisR33.protocolR33 D E).msg pinnedInput.stored pinnedInput.proof {row} (pinnedTranscript D E H {row}))).toProgram).2.2 = _\n'
 s+=f'  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof {row} _ (by omega)]\n'
 if row==0:
  s+='  rw [pinned_message_zero]\n'
  s+='  apply initial_state H _ root _ reply0000 reply0001 reply0003\n'
  s+='  · rw [show (pinnedTranscript D E H 0).statement = pinnedInput.statement from AspisR33.transcript_statement ..]\n    change H request0000 = reply0000\n    exact recorded_answer0000 H h\n'
  s+='  · change H request0001 = reply0001\n    exact recorded_answer0001 H h\n'
  s+='  · change H request0003 = reply0003\n    exact recorded_answer0003 H h\n'
 else:
  s+=f'  have ha : H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf SelectedTranscriptParams.params\n      (LiteralTranscript.erasePrefix (pinnedTranscript D E H {row}))) {row} row{row:02}Carrier.val) = reply{absorb:04} := by\n'
  s+=f'    rw [transcript_state{row:02}_of_recorded D E H h, frame{row:02}Address]\n    exact recorded_answer{absorb:04} H h\n'
  if row==26:
   s+=f'  apply reseed_state H _ _ row26Carrier row26Erased reply0079 reply0081 reply0082 ha\n'
   s+='  · change H request0081 = reply0081\n    exact recorded_answer0081 H h\n'
   s+='  · rw [show (pinnedTranscript D E H 26).statement = pinnedInput.statement from AspisR33.transcript_statement ..]\n    change H request0082 = reply0082\n    exact recorded_answer0082 H h\n'
  else:
   s+=f'  apply payload_state H {row} _ _ row{row:02}Carrier (by omega) (by omega) (by omega) row{row:02}Erased reply{absorb:04} reply{outpair:04} ha\n'
   s+=f'  change H request{outpair:04} = reply{outpair:04}\n  exact recorded_answer{outpair:04} H h\n'
 s+=f'#print axioms transcript_state{row+1:02}_of_recorded\n';write(f'AspisPinnedTranscriptState{row:02}',s+end)
s='''import AspisPinnedTranscriptState30
import AspisPinnedTranscriptFrame31
import AspisPinnedQueryDecode
import AspisHonestCausalTranscript
'''+head+'attribute [local irreducible] semanticRows AspisR33.transcriptR33\n'
s+='''/-- The source-normalized literal query row, including its absorb and all
speculative reads. Selection uses the unchanged capped scanOut. -/
def pinnedQueryChallengeProgram : Program Bytes State LiteralTranscript.Challenge :=
  .ask request0095 (fun st => Operations.pairs
    (fun bs xs => UnifiedSampler.liftQuery (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 bs xs st))
    8 st [] [])

/-- Program equality at the actual reached prefix. The sole hypothesis is the
finite F1B agreement; for real SHA-256 this is MEASURED, not proved. -/
theorem actual_query_program_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (LiteralByteSampler.samp 31 (pinnedTranscript D E H 31) (pinnedInput.proof 31)).toProgram =
      pinnedQueryChallengeProgram := by
  rw [← Operations.row_eq]
  simp only [Operations.row, row31Erased, show (31:Nat) ≠ 26 by omega,
    ite_false, ite_true]
  rw [transcript_state31_of_recorded D E H h, frame31Address]
  rfl

theorem query_challenge_program_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H pinnedQueryChallengeProgram).2 = (.queries (.ok queryNumbers),reply0101) := by
  rw [pinnedQueryChallengeProgram, ask_result, recorded_answer0095 H h]
'''
for j in range(8):
 prev=95 if j==0 else 95+2*j
 s+=f'  rw [operation_pair_step H _ {7-j} reply{prev:04} reply{96+2*j:04} reply{97+2*j:04} _ _\n    (by change H request{96+2*j:04} = reply{96+2*j:04}; exact recorded_answer{96+2*j:04} H h)\n    (by change H request{97+2*j:04} = reply{97+2*j:04}; exact recorded_answer{97+2*j:04} H h)]\n'
s+='  change UnifiedSampler.liftQuery (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 queryBlocks queryAdvances reply0095) = _\n  rw [query_selected]\n  rfl\n'
s+='''theorem query_challenge_trace_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H pinnedQueryChallengeProgram).1 =
      [pair0095,pair0096,pair0097,pair0098,pair0099,pair0100,pair0101,pair0102,
       pair0103,pair0104,pair0105,pair0106,pair0107,pair0108,pair0109,pair0110,pair0111] := by
  change (request0095,H request0095)::(eval H (Operations.pairs _ 8 (H request0095) [] [])).1 = _
  rw [recorded_answer0095 H h]
'''
for j in range(8):
 prev=95 if j==0 else 95+2*j
 s+=f'  rw [operation_pair_trace H _ {7-j} reply{prev:04} reply{96+2*j:04} reply{97+2*j:04} _ _\n    (by change H request{96+2*j:04} = reply{96+2*j:04}; exact recorded_answer{96+2*j:04} H h)\n    (by change H request{97+2*j:04} = reply{97+2*j:04}; exact recorded_answer{97+2*j:04} H h)]\n'
s+='  rfl\n'
s+='''theorem actual_query_challenge_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 31 (pinnedTranscript D E H 31) (pinnedInput.proof 31)).toProgram).2 =
      (.queries (.ok queryNumbers),reply0101) := by
  rw [actual_query_program_of_recorded D E H h]
  exact query_challenge_program_of_recorded H h

/-- The actual forty-row transcript's strict query reader returns the same
ordered coordinate function used by all three merged-slot certificates. -/
theorem actual_queries_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralQueryRead.queriesAt (pinnedTranscript D E H 40).rounds 31 = some pinnedQueries := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 31 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 31 _ (by omega)] at entry
  rw [LiteralQueryRead.queriesAt, entry]
  change (match (eval H (LiteralByteSampler.samp 31 (pinnedTranscript D E H 31) (pinnedInput.proof 31)).toProgram).2.1 with
    | .queries (.ok xs) => LiteralQueryRead.decode xs
    | _ => none) = some pinnedQueries
  rw [actual_query_challenge_of_recorded D E H h]
  exact query_numbers_decode

#print axioms actual_query_program_of_recorded
#print axioms query_challenge_program_of_recorded
#print axioms query_challenge_trace_of_recorded
#print axioms actual_query_challenge_of_recorded
#print axioms actual_queries_of_recorded
'''
write('AspisPinnedQueryAttachment',s+end)

probe=(out/'AspisPinnedTree0LeafGroup00.lean').read_text()
probe=probe[:probe.index('theorem leaf0_10SaltPart0')]+'#print axioms leaf0_10Payload\nend AspisRefine.Pinned\n'
probe=probe.replace('namespace AspisRefine.Pinned\n','namespace AspisRefine.PinnedProbe\nopen AspisRefine.Pinned\n').replace('end AspisRefine.Pinned\n','end AspisRefine.PinnedProbe\n')
emit(out/'AspisPinnedByteEqualityProbe.lean',probe)
