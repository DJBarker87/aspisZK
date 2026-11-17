from pathlib import Path
import json,re,hashlib,subprocess
D=Path(__file__).parent;R=json.load(open(D/'RESULTS.json'));P=json.load(open(D/'PLAN.json'));F=json.load(open(D/'FINAL.json'));G=json.load(open(D/'GUARD.json'));lp=F['LEAN_PATH']
assert len(R)==26 and F['counts']=={'PASSED':25,'FAILED':0,'BLOCKED':1}
for r in R:
 assert r['LEAN_PATH']==lp
 src=Path(P['modules'][r['module']]['source'])
 assert hashlib.sha256(src.read_bytes()).hexdigest()==r['source_sha256']
 if r['result']=='PASSED':
  assert r['exit']==0 and 'memory.max 8589934592' in r['receipt']['limits.txt'] and 'memory.swap.max 0' in r['receipt']['limits.txt']
  assert re.search(r'Swaps: 0\b',r['receipt']['time.log']) and 'sorryAx' not in r['axioms_log']
  assert 'oom_kill 0' in r['receipt']['memory_events']
# Reuse the exact external-declaration/trust-row attribution already committed by Stream A.
ref='origin/aspis/rekey-x21-20261117';source='docs/research/future-version/refine/REKEY-X21-20261117-receipts/AXIOMS.json'
a=json.loads(subprocess.check_output(['git','show',ref+':'+source]));known={r['axiom']:r for r in a['external_axioms']};logical=set(a['logical_axioms']);seen=set()
for r in R:
 for names in re.findall(r'depends on axioms: \[([^]]*)\]',r.get('axioms_log','')):seen.update(x.strip() for x in names.split(',') if x.strip())
known.update({r['axiom']:r for r in json.load(open(D/'TRUST-ADDITIONS.json'))['external_axioms']})
plant='STATE_REKEY_UNMAPPED_PLANT'
assert ((seen|{plant})-logical-set(known))=={plant}
unknown=seen-logical-set(known);assert not unknown,unknown
(D/'AXIOMS.json').write_text(json.dumps({'status':'Status: target not yet established','LEAN_PATH':lp,'logical_axioms':sorted(seen&logical),'external_axioms':[known[n] for n in sorted(seen-logical)],'new_unmapped_axioms':[],'planted_unmapped_axiom_rejected':True,'attribution_source':source,'stream_a_revision':P['stream_a_revision']},indent=2)+'\n')
rss=max(int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',r['receipt']['time.log']).group(1)) for r in R if r['result']=='PASSED')
rows=['| Order | Module | Result | Attempt / blocker | Wall | RSS KiB |','| ---: | --- | --- | --- | --- | ---: |']
for r in R:
 rec=r.get('receipt',{});t=rec.get('time.log','');wall=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)',t);rssr=re.search(r'Maximum resident set size \(kbytes\): (\d+)',t)
 rows.append(f"| {r['order']} | `{r['module']}` | {r['result']} | "+('`'+r['attempt']+'`' if 'attempt' in r else ', '.join('`'+b+'`' for b in r['blockers']))+f" | {wall.group(1) if wall else '—'} | {rssr.group(1) if rssr else '—'} |")
text=f'''# STATE re-key on X21 — 17 November 2026

Status: target not yet established.

Nothing in this record is a proof. This records compilation of unchanged landed statements on the new environment, with existing caller, runtime and library assumptions retained.

Merged origin/future-version first, fast-forward to `{P['revision']}`. Stream A records read at `{P['stream_a_revision']}` on origin/aspis/rekey-x21-20261117. Pin: `25693841f3e5e57814811a6a05ccb14d4147b957`; adopted X21 cutover: ASPIS-PIN-RECORD.md. All 26 landed `AspisState*.lean` modules and their transitive imports are inventoried in [PLAN.json](PLAN.json), including dependency order, source hashes and source revision.

**25 PASSED, 0 FAILED, 1 BLOCKED.** No proof-only repairs were needed, proposed or applied. All 26 source file hashes still equal the merged committed sources; statements, signatures, hypotheses and limits are unchanged. No statement-survival finding arose in attempted files. Blocked statements have no new X21 receipt.

The blocked module is `AspisStateTerminalBounds9`. Its dependency chain includes `AspisMarkerFullFold33 → AspisMarkerPrepareFold33 → AspisPoolCopiedDeltaPhysical → AspisPoolPhysicalSettlement → AspisPoolStepWorld → AspisPoolPlanWorld → AspisPoolFixedIds` (the complete graph is in PLAN.json). These modules are absent from Stream A's accepted overlay. CommonAgreement and PublicAgreement are also unlanded in Stream A, but neither is in this STATE closure. Their candidate patches were not used. Resolving FixedIds and recompiling its dependent chain is the next prerequisite for TerminalBounds9.

## Literal environment

Every module record, including BLOCKED, carries this exact LEAN_PATH:

```text
{lp}
```

The soundness lead's STATE overlay is `/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21`. Place it before `/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21`, then the sealed pool-bind path. It contains only the 25 accepted STATE outputs; no blocked output was admitted. Stream A was read only.

## Checks and receipts

[PREFLIGHT.json](PREFLIGHT.json) checks every available repository dependency against Stream A source/object hashes and records all missing dependencies. An empty STATE overlay was required initially. The path guard first rejected a planted REBUILD-X20 root, then accepted the real path. No REBUILD-X20 root, old program root or unpatched Aeneas library build is on LEAN_PATH. Only individually admitted objects in Stream A are reused.

[RESULTS.json](RESULTS.json) retains each exact command, source hash/revision, exit, wall time, RSS, cgroup peak, zero-swap limits and logs. Each module used one serial `STATEREKEY-…` scope through `fv_slot.sh`, FV_CAP_G=8, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0; recipe `lean -j1 -M7000 -DElab.async=false`. The 25 source compiles and their separate `#print axioms` inspectors exited 0. Peak RSS was {rss:,} KiB; no swap or OOM kill was recorded. No failed compile was retried and no package-wide replay ran.

[AXIOMS.json](AXIOMS.json) maps every observed external to existing declaration/trust-row attribution. Four STATE-reached externals absent from Stream A's successful audit union are attributed in [TRUST-ADDITIONS.json](TRUST-ADDITIONS.json) to the existing Pool trust map: runtime stack height, the transaction-level height constant, array equality and Clock.get. The unmapped-axiom check rejects a planted unknown name before accepting the real inventory. Only the three standard logical axioms and recorded emitted externals occurred. These external assumptions remain; no assumption was discharged. The audits cover definitions, theorems and opaque declarations owned by each successful module.

[GUARD.json](GUARD.json) records capped attempt `{G['attempt']}`: importing unavailable `AspisPoolFixedIds` fails with the expected unknown-module-prefix diagnostic, so no stale object supplies it. It also verifies {G['sealed_program_artifacts_verified']} sealed X21 program artifacts against Stream A's committed hashes and the exact pool-bind path hash `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`. [FINAL.json](FINAL.json) checks unchanged program objects and Stream A dependency objects, and absence of blocked STATE outputs.

## Dependency order and outcomes

'''+ '\n'.join(rows)+'''

## Handoff and limits

The soundness lead can use the overlay above for its thirteen waiting non-STATE modules. Those importers were not recompiled here: there was no source repair requiring their receipts, and Stream A owns that pass. TerminalBounds9 remains blocked on FixedIds and the intervening modules. No new semantic finding, Rust change, runtime test, source emission, deployment or wallet operation was performed. Previous STATE findings and existing contract hypotheses remain as written; successful compilation does not establish them or the security target.

Status: target not yet established.
'''
(D/'README.md').write_text(text)
print(F['counts']);print('peak RSS KiB',rss,'axioms',len(seen))
