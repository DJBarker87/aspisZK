#!/usr/bin/env python3
"""Collect a portable checkpoint or final result; never invoke Lean."""
import argparse, collections, csv, hashlib, importlib.util, json, pathlib, re, subprocess, sys
p=argparse.ArgumentParser();p.add_argument('endpoint');p.add_argument('--mirror',type=pathlib.Path);a=p.parse_args()
E=pathlib.Path('evidence/rootswitch-20261125')
def table(p):return list(csv.DictReader(p.open(),delimiter='\t')) if p.exists() else []
def write(p, rows, fields):
    with p.open('w') as f:
        w=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
def ssh(cmd):
    return subprocess.check_output(['timeout','300','ssh','-o','ConnectTimeout=15','-o','ServerAliveInterval=15','-o','ServerAliveCountMax=4',a.endpoint,cmd],text=True,stderr=subprocess.DEVNULL)
remote='''import json,os,pathlib,shutil
w=pathlib.Path(os.environ['W'])
state=json.loads((w/'STATE.json').read_text()) if (w/'STATE.json').exists() else dict(state={},first_blocker={})
audits={};pending=[]
for f in (w/'receipts').glob('*/result.json'):
 r=json.loads(f.read_text())
 if not (f.parent/'ACK').exists():pending.append({k:r[k] for k in ['run','target','exit','source_sha256']})
 if r['exit']==0 and not r.get('context_sha256') and r['target'].startswith('RootsAudit_'):
  audits[r['target']]=(f.parent/'output').read_text()
print(json.dumps(dict(state=state,done=(w/'DONE').exists(),summary=json.loads((w/'SUMMARY.json').read_text()) if (w/'SUMMARY.json').exists() else None,preflight=json.loads((w/'PREFLIGHT-host.json').read_text()),free_bytes=shutil.disk_usage(w).free,audits=audits,pending=pending,run_status=(w/'RUN-STATUS').read_text().strip() if (w/'RUN-STATUS').exists() else 'active',pause=(w/'PAUSE-REASON').read_text() if (w/'PAUSE-REASON').exists() else '')))
'''
import shlex
cmd='export W="$HOME/project-offloads/rootswitch"; export STREAMB_CAP_G=2; "$HOME/streamb-slots/turn.sh" >/dev/null 2>&1; systemd-run --user --scope --quiet --expand-environment=no -p MemoryHigh=1G -p MemoryMax=2G -p MemorySwapMax=0 python3 -c '+shlex.quote(remote)
snapshot=json.loads(ssh(cmd))
ledger=table(E/'LEDGER.tsv');manifest={r['module']:r for r in table(E/'MANIFEST.tsv')}
receipts={}
for r in ledger:
    if r['exit']=='0' or r['target'] not in receipts:receipts[r['target']]=r
state=snapshot['state']['state'];blockers=snapshot['state']['first_blocker']
for m,r in receipts.items():
    if m in manifest:state[m]='compiled' if r['exit']=='0' else 'failed'
counts=collections.Counter(state.values());pending=1139-sum(counts.values())
results=[dict(module=m,rule=r['rule'],status=state.get(m,'pending'),first_blocker=blockers.get(m,'')) for m,r in manifest.items() if r['cone']=='1']
write(E/'RESULTS.tsv',results,['module','rule','status','first_blocker'])
# Reuse the established complete-header parser without executing its CLI.
saved=sys.argv;sys.argv=['prepare.py','library']
spec=importlib.util.spec_from_file_location('unify_header_parser',pathlib.Path('evidence/unify-20261125/tools/prepare.py'))
helper=importlib.util.module_from_spec(spec);spec.loader.exec_module(helper);sys.argv=saved
before=table(E/'HEADLINES-BEFORE.tsv');after=[];diffs=[]
rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
for r in before:
    m=r['module'];root=r.get('audit_root','') or m;audit='RootsAudit_'+root
    src=pathlib.Path(manifest[m]['tip_path']);text=src.read_text();digest=hashlib.sha256(src.read_bytes()).hexdigest()
    h=helper.header(text,r['headline'].split('.')[-1]);output=snapshot['audits'].get(audit,'')
    n=r['headline'];matches=list(re.finditer(r"(?m)^'"+re.escape(n)+r"'\s+depends on axioms:\s*(\[[^\]]*\])",output))
    noaxiom=re.search(r"(?m)^'"+re.escape(n)+r"' does not depend on any axioms",output)
    measured=(len(matches)==1 or bool(noaxiom)) and audit in receipts and receipts[audit]['exit']=='0'
    printed=(matches[0][1] if matches else '[]') if measured else ''
    check=''
    if measured:
        end=matches[0].start() if matches else noaxiom.start()
        starts=list(re.finditer(r'(?m)^'+re.escape(n)+r'(?=\s|:|\.\{)',output[:end]));assert starts,n
        check=output[starts[-1].start():end].strip()
    names=lambda x:[v.strip() for v in x.strip('[]').split(',') if v.strip()]
    header_changed=r['header']!=h
    ax_changed=names(r['axioms'])!=names(printed) if measured else None
    check_changed=' '.join(r['check_output'].split())!=' '.join(check.split()) if measured else None
    after.append(dict(environment=r['environment'],module=m,headline=n,file=str(src),commit=rev,sha256=digest,header=h,
        axioms=printed,check_output=check,audit_module=audit,audit_run=receipts[audit]['run'] if measured else '',
        status='measured' if measured else 'unmeasured',root_list=root,path_order='BUILD.md ordered LEAN_PATH'))
    diffs.append(dict(headline=n,header_changed=str(header_changed).lower(),check_changed=str(check_changed).lower(),
        axiom_list_changed=str(ax_changed).lower(),old_header=r['header'],new_header=h,old_axioms=r['axioms'],new_axioms=printed,
        old_check=r['check_output'],new_check=check,layout_width_change='none in source statement' if not header_changed else 'inspect old/new text'))
write(E/'HEADLINES-AFTER.tsv',after,list(after[0]));write(E/'HEADLINE-DIFF.tsv',diffs,list(diffs[0]))
audited=sum(r['status']=='measured' for r in after);headerchanges=sum(r['header_changed']=='true' for r in diffs)
axchanges=sum(r['axiom_list_changed']=='true' for r in diffs);checkchanges=sum(r['check_changed']=='true' for r in diffs)
restated=len(table(E/'RESTATED.tsv'));legacy=len(table(E/'LEGACY-DEPENDENT.tsv'));patches=len({r['module'] for r in table(E/'PATCHES.tsv')})
first=f"Cone 1,139 (909 first-walk + 230 certificate); compiled {counts['compiled']} / failed {counts['failed']} / blocked {counts['blocked']}, pending {pending}; extra shared patches {patches}; restated privacy statements {restated} (parent width 65 -> 66, right offset 33 -> 34, tag++left++right -> tag++left++[0xFF]++right); legacy-dependent privacy declarations {legacy}; headlines audited {audited}/32, statements changed {headerchanges}, bounds/counts {'UNMEASURED for remaining headlines' if audited<32 else 'unchanged' if not checkchanges else 'inspect HEADLINE-DIFF.tsv'}, axiom lists changed {axchanges} ({32-audited} UNMEASURED); added auxiliary premise none -> publicWidth_added : P % 4 = 0, headline premises unchanged."
lines=[first,'',f"Recording snapshot: `{rev}`. This is a scratch-overlay result on proposed root bytes: it becomes a source change only when the soundness lead lands the roots. Target not established.",'',
    'The inclusive cone adds BinMerkle32Path itself to the supplied 908-row first-walk table; all other rows match. The three manifests contribute 909 first-walk, zero extra prerequisite and 230 certificate modules. Non-cone objects are used by reference from accepted unified receipts; the overlay guard forbids cone fallback.',
    '',f"Host preflight: {snapshot['preflight']['sources']} staged source hashes checked; {snapshot['preflight']['noncone_receipts']} non-cone source receipts checked. Current free space: {snapshot['free_bytes']/1024**3:.3f} GiB. Per-target caps are 5G/6G, swap 0; the inherited Bin-only one-off remains restricted as documented in BUILD.md.", '',
    f"Receipts: {len(ledger)} calls; summed target wall {sum(float(r['wall_seconds']) for r in ledger):.2f} s; maximum RSS {max([int(r['peak_rss_kib']) for r in ledger]+[0])} KiB; maximum recorded swap {max([int(r['swap']) for r in ledger]+[0])}. Exact source revision, SHA-256, exit and normalized command are in LEDGER.tsv. Raw host output is retained only on the host.",'',
    'The four selected privacy files retain the first-pass layout edits. RESTATED.tsv gives five old/new layout declarations, and ADDED.tsv names publicWidth_added on the new auxiliary lemma. No headline premise is added. UNSELECTED.tsv records the three non-P variants absent from the selection/manifests, LEAD TO CONFIRM. Three of the soundness lane’s nine patch modules occur here; SCRATCH-INPUTS.tsv records exact matching hashes and the six unused modules.', '',
    f"Repair attempts recorded: {len(table(E/'ATTEMPTS.tsv'))}/200. Failures are observations; after three distinct attempts on one goal, escalate it FOR THE STRONGER MODEL and continue independent work. No privacy declaration is deleted. Every observed failed or blocked module is listed in RESULTS.tsv; compiler diagnostics are in FAILURES.tsv.",'']
noncone_certs=[m for m,r in manifest.items() if r['layer']=='2' and r['cone']=='0']
lines += [f"Certificate cone difference: {len(noncone_certs)} of the 236 certificate modules are outside the computed import cone and are retained by reference under method 1: "+', '.join('`'+m+'`' for m in noncone_certs)+'.','']
lines += ['Four switched roots: '+', '.join('`'+m+'` '+state.get(m,'pending') for m in ['BinMerkle32Path','BinMerkleNodeCodec','AspisRRObligationConcreteGrammar','AspisRR84SourceWidths'])+'.','']
groups=collections.defaultdict(list)
for r in results:
    if r['status']=='blocked':groups[r['first_blocker']].append(r['module'])
for blocker,mods in sorted(groups.items()):lines += [f"First blocker `{blocker}` ({len(mods)} modules): "+', '.join('`'+m+'`' for m in mods)+'.','']
failed=[r['module'] for r in results if r['status']=='failed']
lines += ['Current failed modules: '+(', '.join('`'+m+'`' for m in failed) if failed else 'none')+'.','']
for r in ledger:
    replacement=receipts.get(r['target'])
    if r['exit']!='0' and replacement and replacement['exit']=='0':
        lines += [f"Historical failure and accepted replacement: `{r['target']}` / `{r['run']}` exit {r['exit']}, wall {r['wall_seconds']} s, RSS {r['peak_rss_kib']} KiB, swap {r['swap']}; `{replacement['run']}` exit 0, wall {replacement['wall_seconds']} s, RSS {replacement['peak_rss_kib']} KiB, swap {replacement['swap']}. Old/new source SHA-256: {r['source_sha256']} / {replacement['source_sha256']}. Scope and Lean limits are recorded on both ledger rows.",'']
for d in diffs:
    if d['header_changed']=='true' or d['axiom_list_changed']=='true' or d['check_changed']=='true':
        lines += [f"Headline difference `{d['headline']}`: header {d['header_changed']}, printed statement {d['check_changed']}, axioms {d['old_axioms']} -> {d['new_axioms']}. Full old/new text is in HEADLINE-DIFF.tsv.",'']
if snapshot['pause']:lines += ['Host pause: '+snapshot['pause'].strip(),'']
lines += ['Controller status: '+snapshot['run_status']+'.','']
if snapshot['pending']:
    lines += ['Completed receipts awaiting the local commit/ACK barrier (not counted accepted yet): '+
              '; '.join(f"`{r['run']}` / `{r['target']}` exit {r['exit']}" for r in snapshot['pending'])+'.','']
lines += [f"Walk controller DONE: {snapshot['done']}. "+('Remaining work: resolve permitted failures and dependent targets, finish available audits, run the final-source closure check once, and commit the final report.' if counts['failed'] or counts['blocked'] else 'Remaining work: finish pending targets/audits and the final-source closure check.' if pending or audited<32 else 'All scheduled cone targets and headline audits are collected; the closure result is recorded separately.'),'',
    'Each headline row in HEADLINES-AFTER.tsv gives its file, recording commit, root list and ordered LEAN_PATH reference. No runtime suite, emission regeneration or package-wide regression was run. The client emission switch is recorded separately by emission_report.py.']
out='\n'.join(lines)+'\n'
for part in [a.endpoint,*a.endpoint.split('@'),'/'+ 'home/', '/'+ 'Users/']:assert part not in out,'private identifier in result'
(E/'ROOTSWITCH-PRIVACY-RESULT.md').write_text(out)
if a.mirror:a.mirror.write_text(out)
print(first)
