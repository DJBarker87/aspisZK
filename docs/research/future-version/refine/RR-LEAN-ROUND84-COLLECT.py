#!/usr/bin/env python3
"""Collect exact-source X20 receipts; no compilation or source mutation."""
import subprocess,json,hashlib,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4]
OUT=Path(__file__).resolve().parent
W='/home/dombarker/project-offloads/future-version-20261111'
HOST='dombarker@100.108.41.90'
rows=[('rr-r84-widths-1','AspisRR84SourceWidths','cb073a8f0ba'),('rr-r84-widths-2','AspisRR84SourceWidths','26be98bb8b6'),('rr-r84-classified-1','AspisRR84HonestRunsClassified','8c6185ad4bb'),('rr-r84-classified-2','AspisRR84HonestRunsClassified','63cabf9627a'),('rr-r84-widths-3','AspisRR84SourceWidths','ce33c860b32'),('rr-r84-widths-4','AspisRR84SourceWidths','07325981a31'),('rr-r84-classified-3','AspisRR84HonestRunsClassified','07325981a31'),('rr-r84-classified-4','AspisRR84HonestRunsClassified','e1ad5e8b065')]
remote="import pathlib,json; root=pathlib.Path("+repr(W+'/receipts')+"); print(json.dumps({n:{p.name:p.read_text() for p in (root/n).iterdir() if p.is_file()} for n in "+repr([r[0] for r in rows])+"}))"
raw=subprocess.check_output(['ssh','-o','BatchMode=yes',HOST,'python3 -c '+__import__('shlex').quote(remote)],text=True)
receipts=json.loads(raw)
entries=[]
for attempt,module,rev in rows:
    revision=subprocess.check_output(['git','rev-parse',rev],text=True).strip()
    data=subprocess.check_output(['git','show',revision+':docs/research/future-version/lean/refine/'+module+'.lean'])
    receipt=receipts[attempt]; log=receipt['stdout.log']; tm=receipt['time.log']
    digest=hashlib.sha256(data).hexdigest(); assert digest in log
    entries.append(dict(attempt=attempt,target=module+'.lean',source_revision=revision,source_sha256=digest,
      wrapper_revision_label=re.search(r'source_revision=(.*)',log).group(1),
      command=f'FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 180 bash {W}/p0/rr/rr50-compile.sh {module} '+re.search(r'source_revision=(.*)',log).group(1),
      exit=int(receipt['exit'].strip()),wall=re.search(r'Elapsed \(wall clock\) time.*?: (.*)',tm).group(1),
      peak_rss_KiB=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',tm).group(1)),swap=int(re.search(r'Swaps: (\d+)',tm).group(1)),
      LEAN_PATH=re.search(r'LEAN_PATH=(.*)',log).group(1),HOLD='Checked absent immediately before launch, checked again by compile wrapper',receipts=receipt))
final={}
for module in {r[1] for r in rows}:
    data=Path('docs/research/future-version/lean/refine/'+module+'.lean').read_bytes()
    digest=hashlib.sha256(data).hexdigest()
    valid=[e for e in entries if e['source_sha256']==digest and e['exit']==0 and 'sorryAx' not in json.dumps(e)]
    assert valid
    final[module]=dict(sha256=digest,successful_attempt=valid[-1]['attempt'])
(OUT/'RR-LEAN-ROUND84-COMPILES.json').write_text(json.dumps(dict(attempts=entries,final=final,scope='Authored model, X20, no emitted-code or client-conformance claim'),indent=2)+'\n')
# Source citations at the pinned client, never the worktree's current Rust.
pin=subprocess.check_output(['git','rev-parse','aee17fea8c4'],text=True).strip()
paths=['crates/aspis-core/src/state_only_private_merkle.rs','crates/aspis-core/src/r0/merkle.rs','crates/aspis-core/src/r0/opening.rs','crates/aspis-r1-cost-probe/src/multiproof.rs','crates/aspis-r1-cost-probe/src/host_commitment.rs','crates/aspis-r1-cost-probe/src/prover.rs','crates/aspis-r1-cost-probe/src/r1_wire.rs','crates/aspis-r1-cost-probe/src/transcript.rs','crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs','crates/aspis-prover/src/state_only_hiding.rs','crates/aspis-prover/src/state_only_entropy.rs']
sources=[]
for p in paths:
    data=subprocess.check_output(['git','show',pin+':'+p])
    sources.append(dict(path=p,sha256=hashlib.sha256(data).hexdigest(),source=data.decode()))
(OUT/'RR-LEAN-ROUND84-INPUTS.json').write_text(json.dumps(dict(client_pin=pin,merged_origin_first='35afc7048347b8e01e9b6532c16415ccf07d1672',sources=sources),indent=2)+'\n')
# Full numbered declarations and proofs, so every premise is reviewable.
parts=['# Round 84 full statements and numbered source\n\nAuthored-model results only; no Rust conformance or security bound.\n']
for module in sorted(final):
    lines=Path('docs/research/future-version/lean/refine/'+module+'.lean').read_text().splitlines()
    parts.append('\n## '+module+'.lean\n\nSHA256 '+final[module]['sha256']+'\n\n```lean\n'+'\n'.join(f'{i}: {s}' for i,s in enumerate(lines,1))+'\n```\n')
(OUT/'RR-LEAN-ROUND84-STATEMENTS.md').write_text(''.join(parts))
print(json.dumps(final,indent=2))
