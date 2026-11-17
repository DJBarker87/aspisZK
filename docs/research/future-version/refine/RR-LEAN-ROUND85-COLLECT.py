#!/usr/bin/env python3
"""Collect capped exact-source receipts and pinned input citations; never compile."""
import subprocess,json,hashlib,re,shlex
from pathlib import Path
OUT=Path(__file__).resolve().parent
W='/home/dombarker/project-offloads/future-version-20261111'
HOST='dombarker@100.108.41.90'
MODULE='AspisRR85PublicationBoundary'
rows=[('rr-r85-boundary-1','5bdf1169ee5'),('rr-r85-boundary-2','a1ffa72c2cd'),('rr-r85-boundary-3','6d94b7ea320'),('rr-r85-boundary-4','fb25c0e1a73'),('rr-r85-boundary-5','e48e9ba1107'),('rr-r85-boundary-6','b1bcea8f600')]
remote="import pathlib,json; root=pathlib.Path("+repr(W+'/receipts')+"); print(json.dumps({n:{p.name:p.read_text() for p in (root/n).iterdir() if p.is_file()} for n in "+repr([r[0] for r in rows])+"}))"
receipts=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes',HOST,'python3 -c '+shlex.quote(remote)],text=True))
entries=[]
for attempt,rev in rows:
    revision=subprocess.check_output(['git','rev-parse',rev],text=True).strip()
    data=subprocess.check_output(['git','show',revision+':docs/research/future-version/lean/refine/'+MODULE+'.lean'])
    receipt=receipts[attempt]; log=receipt['stdout.log']; tm=receipt['time.log']
    digest=hashlib.sha256(data).hexdigest(); assert digest in log
    entries.append(dict(attempt=attempt,target=MODULE+'.lean',source_revision=revision,source_sha256=digest,
      command=f'FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 180 bash {W}/p0/rr/rr50-compile.sh {MODULE} {rev}',
      exit=int(receipt['exit'].strip()),wall=re.search(r'Elapsed \(wall clock\) time.*?: (.*)',tm).group(1),
      peak_rss_KiB=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',tm).group(1)),swap=int(re.search(r'Swaps: (\d+)',tm).group(1)),
      LEAN_PATH=re.search(r'LEAN_PATH=(.*)',log).group(1),HOLD='Checked absent before launch and by compile wrapper',receipts=receipt))
data=Path('docs/research/future-version/lean/refine/'+MODULE+'.lean').read_bytes()
digest=hashlib.sha256(data).hexdigest()
valid=[e for e in entries if e['source_sha256']==digest and e['exit']==0 and 'sorryAx' not in json.dumps(e)]
assert valid
final={MODULE:dict(sha256=digest,successful_attempt=valid[-1]['attempt'])}
(OUT/'RR-LEAN-ROUND85-COMPILES.json').write_text(json.dumps(dict(attempts=entries,final=final,scope='Binding length exclusion and local model observer diagnostic; unmatched route NOT established'),indent=2)+'\n')
pin=subprocess.check_output(['git','rev-parse','aee17fea8c4'],text=True).strip()
prior=json.loads((OUT/'RR-LEAN-ROUND84-INPUTS.json').read_text())
refs={
'crates/aspis-r1-cost-probe/src/prover.rs':[(249,259)],
'crates/aspis-core/src/state_only_hiding.rs':[(68,101),(168,185)],
'crates/aspis-r1-cost-probe/src/r1_wire.rs':[(38,48),(311,338)],
'crates/aspis-r1-cost-probe/src/transcript.rs':[(7,27)],
'crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs':[(2181,2253)],
'crates/aspis-core/src/state_only_private_merkle.rs':[(1,95)],
'crates/aspis-r1-cost-probe/src/multiproof.rs':[(15,55)]}
sources=[]
for p,spans in refs.items():
    data=subprocess.check_output(['git','show',pin+':'+p]); sha=hashlib.sha256(data).hexdigest()
    old=next(s for s in (prior['sources'] if any(s['path']==p for s in prior['sources']) else json.loads((OUT/'RR-LEAN-ROUND83-INPUTS.json').read_text())['sources']) if s['path']==p)
    assert sha==old['sha256']
    lines=data.decode().splitlines()
    sources.append(dict(path=p,sha256=sha,reused_identical_source_record='ROUND84-INPUTS or ROUND83-INPUTS',
      excerpts=[dict(start=a,end=b,numbered='\n'.join(f'{i}: {lines[i-1]}' for i in range(a,b+1))) for a,b in spans]))
old83=json.loads((OUT/'RR-LEAN-ROUND83-INPUTS.json').read_text())
paper=Path('/Users/dominic/aspis-lead-infra/from-zk72/MASK-RESULT-s1s3.md').read_bytes()
assert paper.decode().startswith(old83['paper_trace']['text'])
models=[]
for m in old83['model']:
    src=m['source']; lines=src.splitlines()
    assert hashlib.sha256(src.encode()).hexdigest()==m['sha256']
    models.append(dict(path=m['path'],revision=m['revision'],sha256=m['sha256'],
      excerpts='\n'.join(f'{i}: {v}' for i,v in enumerate(lines,1) if (20<=i<=41 or 57<=i<=60 or 85<=i<=110 or 140<=i<=150 or 410<=i<=425))))
(OUT/'RR-LEAN-ROUND85-INPUTS.json').write_text(json.dumps(dict(client_pin=pin,merged_origin_first='6de6e0272f0',
 sources=sources,model_reuse=models,paper_trace=dict(path=str(Path('/Users/dominic/aspis-lead-infra/from-zk72/MASK-RESULT-s1s3.md')),sha256=hashlib.sha256(paper).hexdigest(),prior_trace_sha256=old83['paper_trace']['sha256'],change='Prior text preserved verbatim; appended Round83 corrections to parent prefix, short binding tag and reservation hasher',text=paper.decode()),
 qualification='Only binding/framing/model-observer claims cited this round; no reuse of paper arithmetic as a new proof'),indent=2)+'\n')
lines=Path('docs/research/future-version/lean/refine/'+MODULE+'.lean').read_text().splitlines()
(OUT/'RR-LEAN-ROUND85-STATEMENTS.md').write_text('# Round 85 full statements and proofs\n\nSHA256 '+digest+'\n\n```lean\n'+'\n'.join(f'{i}: {s}' for i,s in enumerate(lines,1))+'\n```\n')
print(json.dumps(final,indent=2))
