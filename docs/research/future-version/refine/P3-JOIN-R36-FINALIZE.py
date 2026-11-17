"""Retain exact compile/source identities, metrics and complete axioms.
Run after the focused DAG and imported audit are green; never launches Lean.
"""
from pathlib import Path
import json,subprocess,hashlib,re,collections
rec=Path('docs/research/future-version/refine');src=Path('docs/research/future-version/lean/refine')
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def emit(n,x): (rec/n).write_text(json.dumps(x,indent=2)+'\n')
rows=json.loads((rec/'P3-JOIN-R36-COMPILES.json').read_text());mods=json.loads((rec/'P3-JOIN-R36-ALL-MODULES.json').read_text())
cache={};resolutions=[]
for r in rows:
 n=Path(r['target']).name;key=(n,r['sha256'])
 if key not in cache:
  path=str(src/n);found=None
  for revision in reversed(git('log','--format=%H','47d014e2df6..HEAD','--',path).splitlines()):
   b=subprocess.check_output(['git','show',revision+':'+path])
   if hashlib.sha256(b).hexdigest()==key[1]:found=revision;break
  assert found,key
  cache[key]=found
 original=r.get('source_revision_argument',r['source_revision']);r['source_revision_argument']=original
 r['source_revision_resolved']=cache[key];r['source_revision']=cache[key]
 resolutions.append(dict(attempt=r['attempt'],sha256=r['sha256'],supplied_revision=original,matching_committed_source=cache[key]))
emit('P3-JOIN-R36-COMPILES.json',rows)
emit('P3-JOIN-R36-SOURCE-REVISIONS.json',dict(note='Some early caller revision arguments were stale or malformed. They are preserved as source_revision_argument; source_revision and source_revision_resolved identify the earliest committed exact source bytes. Source hashes, commands and receipt contents are unchanged. This is a source identity, not a claim of a Git checkout on the host.',entries=resolutions))
def metrics(r):
 t=r['receipt_files']['time.log']
 def val(s):return re.search(r'^\s*'+re.escape(s)+r':\s*(.*)$',t,re.M)[1]
 wall=val('Elapsed (wall clock) time (h:mm:ss or m:ss)');seconds=0
 for v in wall.split(':'):seconds=seconds*60+float(v)
 return dict(attempt=r['attempt'],target=r['target'],sha256=r['sha256'],source_revision=r['source_revision'],exit=r['exit'],wall=wall,wall_seconds=seconds,peak_RSS_KiB=int(val('Maximum resident set size (kbytes)')),swaps=int(val('Swaps')),LEAN_PATH=r['LEAN_PATH'])
final=[]
for n in mods:
 h=hashlib.sha256((src/(n+'.lean')).read_bytes()).hexdigest()
 ok=[r for r in rows if Path(r['target']).stem==n and r['sha256']==h and r['exit']==0 and 'sorryAx' not in json.dumps(r['receipt_files'])]
 assert ok,n
 r=ok[-1];final.append(dict(module=n,file=str(src/(n+'.lean')),sha256=h,successful_attempt=r['attempt'],exit=0,LEAN_PATH=r['LEAN_PATH'],**{k:v for k,v in metrics(r).items() if k not in ['sha256','exit','LEAN_PATH']}))
assert len({r['LEAN_PATH'] for r in rows})==1
assert all(metrics(r)['swaps']==0 for r in rows)
emit('P3-JOIN-R36-FINAL.json',dict(source_identity='Exact final committed source hashes; focused serial X20 compilation. No full release manifest replay.',final=final))
allmetrics=[metrics(r) for r in rows];emit('P3-JOIN-R36-METRICS.json',dict(attempts=allmetrics,exit_counts=dict(collections.Counter(str(r['exit']) for r in rows)),max_wall=max(allmetrics,key=lambda r:r['wall_seconds']),max_RSS=max(allmetrics,key=lambda r:r['peak_RSS_KiB'])))
audit=next(r for r in reversed(rows) if Path(r['target']).stem=='AspisPinnedRound36Audit' and r['exit']==0)
output=audit['receipt_files']['stdout.log'];axioms=[]
for name,axiom in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output):axioms.append(dict(name=name,axioms=[x.strip() for x in axiom.split(',') if x.strip()]))
for name in re.findall(r"'([^']+)' does not depend on any axioms",output):axioms.append(dict(name=name,axioms=[]))
expected={t['name'] for r in json.loads((rec/'P3-JOIN-R36-STATEMENTS.json').read_text()) for t in r['theorems']}
assert {a['name'] for a in axioms}==expected,(len(axioms),len(expected))
assert all(set(a['axioms'])<={'propext','Classical.choice','Quot.sound'} for a in axioms)
emit('P3-JOIN-R36-AXIOMS.json',dict(attempt=audit['attempt'],source_sha256=audit['sha256'],scope='Every new Round 36 theorem, including generic and generated helper cells; full elaborated #check and #print axioms text is retained in the audit compile receipt.',entries=axioms))
checks=[]
for suffix in ['GENERATE','PUBLIC','ARITHMETIC','BOUNDARIES','CHALLENGES','COEFFICIENTS','DIGITS','SUMMARY','INDEX']:
 p=rec/('P3-JOIN-R36-'+suffix+'.py');cmd=['python3',str(p),'--check'];r=subprocess.run(cmd,capture_output=True,text=True)
 checks.append(dict(command=cmd,script_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),exit=r.returncode,stdout=r.stdout,stderr=r.stderr));assert not r.returncode,(suffix,r.stderr)
source_text='\n'.join((src/(n+'.lean')).read_text() for n in mods)
forbidden=re.findall(r'\bsorry\b|\badmit\b|^\s*(?:private |noncomputable )?axiom\s|native_decide|ofReduceBool|implemented_by|\bunsafe\b|@\[extern',source_text,re.M)
limits=re.findall(r'set_option\s+(?:maxHeartbeats|maxRecDepth|synthInstance\.maxHeartbeats)',source_text)
assert not forbidden and not limits
literal_sizes=[len(x.split(',')) if x else 0 for x in re.findall(r'octets \[([0-9,]*)\]',source_text)]
emit('P3-JOIN-R36-PREFLIGHT.json',dict(generator_checks=checks,forbidden_constructs=forbidden,raised_limits=limits,max_octet_literal_bytes=max(literal_sizes),proof_shapes=['Canonical scan via typed encodeM31 canonicality; bounded reads at most 128 bytes.','Horner and additive recurrences use named tail/cell theorems; no recurrence is kernel evaluated.','Each norm_num arithmetic cell is one at-most-eight-limb tower operation or one limb congruence.','Coefficient lookup spines precede the named compact_low_coordinates and encode_qm31_coordinates lemmas; concrete byte comparison is at most 16 bytes.','Challenge rank identities are sums of 32 fixed bytes and four positional digits, followed by the generic qm31_of_digits lemma.','Public encode identity uses named at-most-128-byte atoms, 64-byte cells, and append congruence.'],scope='Focused model certificates only. Full semantic terminal/fold/final acceptance gates remain open.'))
print(len(rows),'attempts;',len(final),'hash-matching final modules;',len(axioms),'complete clean axiom audits')
print('Max wall',max(allmetrics,key=lambda r:r['wall_seconds']))
print('Max RSS',max(allmetrics,key=lambda r:r['peak_RSS_KiB']))
