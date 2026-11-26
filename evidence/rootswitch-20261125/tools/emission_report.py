#!/usr/bin/env python3
"""Record item-29 outcomes separately and attach them to the main result."""
import argparse,collections,csv,hashlib,importlib.util,json,pathlib,re,shlex,subprocess,sys
p=argparse.ArgumentParser();p.add_argument('endpoint');p.add_argument('--mirror',type=pathlib.Path);a=p.parse_args()
E=pathlib.Path('evidence/rootswitch-20261125')
def table(p):return list(csv.DictReader(p.open(),delimiter='\t')) if p.exists() else []
def write(n,rows,fields=None):
    with (E/n).open('w') as f:
        w=csv.DictWriter(f,fields or list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
remote='''import json,os,pathlib,shutil,sys
w=pathlib.Path(os.environ['W']);audits={};pending=[];contexts={}
if (w/'EMISSION-MANIFEST.tsv').exists():
 sys.path.insert(0,str(w/'tools'));from emission_core import ROWS,context,table
 contexts={m:context(m) for m,r in ROWS.items() if r['cone']=='1'}
 contexts.update({r['audit_module']:context(r['audit_module']) for r in table('EMISSION-HEADLINES.tsv')})
for f in (w/'receipts').glob('*/result.json'):
 r=json.loads(f.read_text())
 if not r.get('context_sha256') or r['context_sha256']!=contexts.get(r['target']):continue
 if not (f.parent/'ACK').exists():pending.append({k:r[k] for k in ['run','target','exit','context_sha256']})
 if r['exit']==0 and r['target'].startswith('RootsAudit_'):audits[r['target']]=(f.parent/'output').read_text()
print(json.dumps(dict(contexts=contexts,state=json.loads((w/'EMISSION-STATE.json').read_text()) if (w/'EMISSION-STATE.json').exists() else dict(state={},first_blocker={}),audits=audits,pending=pending,done=(w/'DONE-emission').exists(),free_bytes=shutil.disk_usage(w).free,pause=(w/'EMISSION-PAUSE-REASON').read_text() if (w/'EMISSION-PAUSE-REASON').exists() else '',status=(w/'EMISSION-RUN-STATUS').read_text().strip() if (w/'EMISSION-RUN-STATUS').exists() else 'not started')))
'''
cmd='export W="$HOME/project-offloads/rootswitch"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 python3 -c '+shlex.quote(remote)
r=subprocess.run(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,cmd],capture_output=True,text=True,check=True)
snap=json.loads(r.stdout);manifest={r['module']:r for r in table(E/'EMISSION-MANIFEST.tsv')};ledger=table(E/'EMISSION-LEDGER.tsv')
receipts={}
for r in ledger:
    if r['context_sha256']!=snap['contexts'].get(r['target']):continue
    if r['exit']=='0' or r['target'] not in receipts:receipts[r['target']]=r
state=snap['state']['state'];first=snap['state']['first_blocker']
for m in state:
    if state[m]=='compiled' and m not in receipts:state[m]='pending'
for m,r in receipts.items():
    if m in manifest:state[m]='compiled' if r['exit']=='0' else 'failed'
results=[dict(module=m,rule=r['rule'],status=state.get(m,'pending'),first_blocker=first.get(m,'')) for m,r in manifest.items() if r['cone']=='1']
write('EMISSION-RESULTS.tsv',results)
counts=collections.Counter(r['status'] for r in results)
saved=sys.argv;sys.argv=['prepare.py','library'];spec=importlib.util.spec_from_file_location('unify_header_parser',pathlib.Path('evidence/unify-20261125/tools/prepare.py'))
helper=importlib.util.module_from_spec(spec);spec.loader.exec_module(helper);sys.argv=saved
planned={r['headline']:r for r in table(E/'EMISSION-HEADLINES.tsv')};after=[];diffs=[]
rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
for b in table(E/'HEADLINES-BEFORE.tsv'):
    n=b['headline']
    if n not in planned:continue
    row=planned[n];audit=row['audit_module'];src=pathlib.Path(manifest[b['module']]['tip_path']);header=helper.header(src.read_text(),n.split('.')[-1]);output=snap['audits'].get(audit,'')
    match=re.search(r"(?m)^'"+re.escape(n)+r"' depends on axioms:\s*(\[[^\]]*\])",output)
    noaxiom=re.search(r"(?m)^'"+re.escape(n)+r"' does not depend on any axioms",output)
    measured=bool(match or noaxiom) and audit in receipts and receipts[audit]['exit']=='0'
    axioms=match[1] if measured and match else '[]' if measured else '';check=''
    if measured:
        end=(match or noaxiom).start();starts=list(re.finditer(r'(?m)^'+re.escape(n)+r'(?=\s|:|\.\{)',output[:end]));assert starts,n
        check=output[starts[-1].start():end].strip()
    names=lambda x:[v.strip() for v in x.strip('[]').split(',') if v.strip()]
    diffs.append(dict(headline=n,header_changed=str(header!=b['header']).lower(),
                      check_changed=str(' '.join(check.split())!=' '.join(b['check_output'].split())).lower() if measured else 'unmeasured',
                      axiom_list_changed=str(names(axioms)!=names(b['axioms'])).lower() if measured else 'unmeasured',
                      old_header=b['header'],new_header=header,old_axioms=b['axioms'],new_axioms=axioms,old_check=b['check_output'],new_check=check))
    after.append(dict(headline=n,module=b['module'],file=str(src),commit=receipts[audit]['source_revision'] if measured else rev,
                      sha256=hashlib.sha256(src.read_bytes()).hexdigest(),header=header,axioms=axioms,check_output=check,
                      status='measured' if measured else 'unmeasured',audit_module=audit,audit_run=receipts[audit]['run'] if measured else '',
                      root_list=row['root'],path_order='BUILD.md item-29 emission LEAN_PATH'))
write('EMISSION-HEADLINES-AFTER.tsv',after);write('EMISSION-HEADLINE-DIFF.tsv',diffs)
audited=sum(r['status']=='measured' for r in after);changed=sum(any(r[k]=='true' for k in ['header_changed','check_changed','axiom_list_changed']) for r in diffs)
headline=f"client emission: cone {len(results)}, compiled {counts['compiled']} / failed {counts['failed']} / blocked {counts['blocked']} / pending {counts['pending']}; code-attached headlines re-audited {audited}/6, changed {changed}, unmeasured {6-audited}"
lines=[headline+'.','',f'Recording snapshot `{rev}`. Immutable item-29 sources are from `49088c61414`; EMISSION-PREFLIGHT.json pins all four old/new file hashes. EMISSION-DIFF.tsv records 3,708 same declarations, 50 comment-only declarations, four changed declarations and three added declarations. The payment type and publication helper are additional declarations beyond the listed separator constant. No emission source was edited.','',
       'The 1,292-module reverse cone overlaps 180 modules in the 66-byte layout cone. Every reverse-cone module requires an accepted item-29 receipt with its transitive source-context hash; prior-layout objects cannot satisfy it. Six code-attached headlines are scheduled. The other 26 headline roots do not reach ProverAspis in the manifest import graph.','',
       f"Host free space {snap['free_bytes']/1024**3:.3f} GiB; controller {snap['status']}; walk DONE {snap['done']}.",'']
if ledger:lines += [f"Emission receipts {len(ledger)}; summed target wall {sum(float(r['wall_seconds']) for r in ledger):.2f} s; peak RSS {max(int(r['peak_rss_kib']) for r in ledger)} KiB; maximum recorded swap {max(int(r['swap']) for r in ledger)}. Exact per-target resources, revision, source hash and transitive context hash are in EMISSION-LEDGER.tsv.",'']
groups=collections.defaultdict(list)
for r in results:
    if r['status']=='blocked':groups[r['first_blocker']].append(r['module'])
for b,ms in sorted(groups.items()):lines += [f'First emission blocker `{b}` ({len(ms)} modules): '+', '.join('`'+m+'`' for m in ms)+'.','']
lines += ['Current emission failures: '+(', '.join('`'+r['module']+'`' for r in results if r['status']=='failed') or 'none')+'.','']
for d in diffs:
    if any(d[k]=='true' for k in ['header_changed','check_changed','axiom_list_changed']):
        lines += [f"Headline change `{d['headline']}`: statement header {d['header_changed']}, printed statement {d['check_changed']}, axioms {d['old_axioms']} -> {d['new_axioms']}. Full old/new statements are in EMISSION-HEADLINE-DIFF.tsv.",'']
if snap['pause']:lines += ['Emission pause: '+snap['pause'].strip(),'']
if snap['pending']:lines += ['Unacknowledged emission receipts: '+', '.join(r['run'] for r in snap['pending'])+'.','']
lines += [(E/'EMISSION-PARENT.md').read_text().strip(),'','This is a scratch-overlay result on proposed root bytes. It becomes a source change only when the soundness lead lands the roots. Target not established.']
out='\n'.join(lines)+'\n'
for part in [a.endpoint,*a.endpoint.split('@'),'/'+ 'home/', '/'+ 'Users/']:assert part not in out,'private identifier in result'
(E/'EMISSION-RESULT.md').write_text(out)
main=E/'ROOTSWITCH-PRIVACY-RESULT.md'
text=main.read_text().split('\nClient emission continuation\n',1)[0].rstrip()+'\n'
firstline,rest=text.split('\n',1);firstline=firstline.split('; client emission:',1)[0].rstrip('.')+'; '+headline+'.'
text=firstline+'\n'+rest+'\nClient emission continuation\n\n'+out
main.write_text(text)
if a.mirror:a.mirror.write_text(text)
print(headline)
