#!/usr/bin/env python3
"""Collect capped exact-source receipts and pinned input citations; never compile."""
import subprocess,json,hashlib,re,shlex
from pathlib import Path
OUT=Path(__file__).resolve().parent
W='/home/dombarker/project-offloads/future-version-20261111'
HOST='dombarker@100.108.41.90'
rows=[
 ('AspisRR86RootsAudit','rr-r86-audit-1','bf418adc2f9'),
 ('AspisRR86RootsAudit','rr-r86-audit-2','23053bec672'),
 ('AspisRR86RootsAudit','rr-r86-audit-3','61ff85a5b61'),
 ('AspisRR86RootsAudit','rr-r86-audit-4','82db76ec928'),
 ('AspisRR86RootsAudit','rr-r86-audit-5','07cedfca4ce'),
 ('AspisRR86RootsAudit','rr-r86-audit-6','48f6fb42576'),
 ('AspisRR86CompletedRoots','rr-r86-completed-1','a668c511e88'),
 ('AspisRR86ProfileGuard','rr-r86-profile-1','c7358765d78'),
 ('AspisRR86ProfileGuard','rr-r86-profile-2','29888d1341f'),
 ('AspisRR86ProfileGuard','rr-r86-profile-3','5c5fa2972c9'),
 ('AspisRR86ConsumerCensus','rr-r86-census-1','58fdae8ba33'),
 ('AspisRR86ConsumerCensus','rr-r86-census-2','411fdbc207e'),
 ('AspisRR86ConsumerRecheck','rr-r86-recheck-1','9d86fb59403'),
 ('AspisRR86ConsumerRecheck','rr-r86-recheck-2','6732b9cc75e')]
remote="import pathlib,json; root=pathlib.Path("+repr(W+'/receipts')+"); print(json.dumps({n:{p.name:p.read_text() for p in (root/n).iterdir() if p.is_file()} for n in "+repr([r[1] for r in rows])+"}))"
receipts=json.loads(subprocess.check_output(['ssh','-o','BatchMode=yes',HOST,'python3 -c '+shlex.quote(remote)],text=True))
entries=[]
for module,attempt,rev in rows:
    revision=subprocess.check_output(['git','rev-parse',rev],text=True).strip()
    data=subprocess.check_output(['git','show',revision+':docs/research/future-version/lean/refine/'+module+'.lean'])
    receipt=receipts[attempt]; log=receipt['stdout.log']; tm=receipt['time.log']
    digest=hashlib.sha256(data).hexdigest(); assert digest in log
    entries.append(dict(attempt=attempt,target=module+'.lean',source_revision=revision,source_sha256=digest,
      command=f'FV_CAP_G=8 bash {W}/fv_slot.sh {attempt} 180 bash {W}/p0/rr/rr50-compile.sh {module} {rev}',
      exit=int(receipt['exit'].strip()),wall=re.search(r'Elapsed \(wall clock\) time.*?: (.*)',tm).group(1),
      peak_rss_KiB=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',tm).group(1)),swap=int(re.search(r'Swaps: (\d+)',tm).group(1)),
      LEAN_PATH=re.search(r'LEAN_PATH=(.*)',log).group(1),HOLD='Checked absent before launch and by compile wrapper',receipts=receipt))
final={}
statements=['# Round 86 full statements and proofs','',
 'All authored-model results; no emitted-code refinement or joint satisfiability claim.','']
for module in dict.fromkeys(row[0] for row in rows):
    data=Path('docs/research/future-version/lean/refine/'+module+'.lean').read_bytes()
    digest=hashlib.sha256(data).hexdigest()
    valid=[e for e in entries if e['source_sha256']==digest and e['exit']==0 and 'sorryAx' not in json.dumps(e)]
    assert valid, module
    final[module]=dict(sha256=digest,successful_attempt=valid[-1]['attempt'])
    statements += ['## '+module,'','SHA256 '+digest,'','```lean']
    statements += [f'{i}: {line}' for i,line in enumerate(data.decode().splitlines(),1)]
    statements += ['```','']
(OUT/'RR-LEAN-ROUND86-COMPILES.json').write_text(json.dumps(dict(attempts=entries,final=final,
 scope='CORRECTION of honest completed-root premise; consumer rechecks; whole-conjunction source-call guard deferred to round87'),indent=2)+'\n')
(OUT/'RR-LEAN-ROUND86-STATEMENTS.md').write_text('\n'.join(statements))
pin=subprocess.check_output(['git','rev-parse','aee17fea8c4'],text=True).strip()
prior=json.loads((OUT/'RR-LEAN-ROUND85-INPUTS.json').read_text())
for item in prior['sources']:
    actual=subprocess.check_output(['git','show',pin+':'+item['path']])
    assert hashlib.sha256(actual).hexdigest()==item['sha256']
(OUT/'RR-LEAN-ROUND86-INPUTS.json').write_text(json.dumps(dict(client_pin=pin,
    source_reuse='RR-LEAN-ROUND85-INPUTS.json: byte-identical pinned sources freshly checked',
    sources=prior['sources'], model_reuse=prior['model_reuse'],
    merged_origin_first='Initial merge invoked before inspection; origin refreshed in fc37369918dc (target dc859bbfb60d)',
    scope='Authored-model audit; no emission or actual-client refinement claimed'),indent=2)+'\n')
print(json.dumps(final,indent=2))
