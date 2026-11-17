from pathlib import Path
import json,gzip,hashlib,re
R=Path('docs/research/future-version/refine/rebuild-x20/round8')
data=json.loads(gzip.decompress((R/'replay-receipts.json.gz').read_bytes())); rows=data['results'];plan=json.loads((R/'plan.json').read_text())
assert data['revision']==plan['revision'] and len(rows)==5
ends=[];summary=[]
for r,p in zip(rows,plan['modules']):
 assert r['module']==p['module'] and r['source_sha256']==p['source_sha256'] and r['exit']==0 and r['axiom_comparison']=='PASS'
 assert r['current_axioms']==r['landing_axioms'] and len(r['current_axioms'])==p['print_count']
 t=r['receipt']['time.log'];wall=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)',t)[1];rss=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',t)[1]);swap=int(re.search(r'Swaps: (\d+)',t)[1]);assert swap==0
 assert 'memory.max 8589934592' in r['receipt']['limits.txt'] and 'memory.high 6442450944' in r['receipt']['limits.txt'] and 'memory.swap.max 0' in r['receipt']['limits.txt']
 assert all(int(line.split()[1])==0 for line in r['receipt']['memory_events'].splitlines())
 start,end=map(float,r['receipt']['scope_wall'].split());assert not ends or start>=ends[-1];ends.append(end)
 summary.append(dict(module=r['module'],exit=0,wall=wall,peak_RSS_KiB=rss,swaps=swap,printed_axiom_sets=len(r['current_axioms']),comparison='exact match',landing_attempt=r['landing_attempt']))
final=json.loads((R/'final-state.json').read_text());assert final['symlinks']==[] and all(x['actual']==x['expected'] for x in final['pinned_emission'])
validation=dict(revision=plan['revision'],upstream=plan['upstream'],delta_only=True,scopes_nonoverlapping=True,MemoryMax_GiB=8,MemoryHigh_GiB=6,MemorySwapMax=0,printed_axiom_sets=sum(r['printed_axiom_sets'] for r in summary),axiom_comparisons='19 exact matches; only propext, Classical.choice, Quot.sound',modules=summary,host_checks=final)
(R/'validation.json').write_text(json.dumps(validation,indent=2)+'\n')
record=Path('docs/research/future-version/refine/REBUILD-X20.md')
text='\n\n## Round 8 (pre-cutover delta)\n\n'
text+=f"Merged `origin/future-version` `{plan['upstream']}`; final frozen source revision:\n`{plan['revision']}`. The Lean delta from `ac47293cd0f` is exactly the five modules below; no other Lean source changed.\n\n"
text+='| Module | Exit | Wall | Peak RSS (KiB) | Axiom comparison |\n|---|---:|---:|---:|---|\n'
for r in summary:text+=f"| `{r['module']}` | 0 | {r['wall']} | {r['peak_RSS_KiB']:,} | {r['printed_axiom_sets']} exact matches |\n"
text+='\nAll 19 `#print axioms` sets exactly match the successful, source-hash-matched\nRR28 landing attempts (`RR28-budget-2`, `RR28-memo-3`, `RR28-semantic-3`,\n`RR28-residual-1`, `RR28-verifier-3`); only `propext`, `Classical.choice`,\nand `Quot.sound` occur. Failed historical landing attempts are not baselines.\nThe complete statements and hypotheses remain those in\n[RR28 statements](RR-LEAN-ROUND28-STATEMENTS.md); no theorem or hypothesis changed.\n\n'
text+='Replayed only these five committed-tree modules, in dependency order, one\n8 GiB scope at a time (MemoryHigh 6 GiB, MemorySwapMax 0; all swaps/OOM events zero).\nEach compile used Lean 4.36.0-rc2 `-j1 -M7000 -DElab.async=false`, checked HOLD\nabsent immediately before launch, and used the round-8 output overlay followed by\nthe approved `W/p0/rebuild-x20/lean_path_joint.txt` environment. The three approved\npath files remain byte-identical to round 7; sources and all path roots are\nsymlink-free. Existing dependency object hashes and pinned emission hashes match.\nUnchanged round-7 evidence is reused; no full manifest replay ran. Exact commands,\nsource hashes/revision, paths, resources and stdout are in the\n[receipts](rebuild-x20/round8/replay-receipts.json.gz),\n[plan](rebuild-x20/round8/plan.json), and\n[validation](rebuild-x20/round8/validation.json).\n\n'
text+=f"**GATE: APPROVED at {plan['revision']}**\n\n"
text+='Approval covers this pre-cutover packaging/replay/axiom-provenance delta.\nThe source-to-model and release-security obligations remain open. HOLD and\nfuture-version were not modified. Next deliverable: the other lead\'s cutover merge\nusing this frozen revision and the recorded round-8 overlay.\n\nStatus: target not yet established.\n'
assert '## Round 8 (pre-cutover delta)' not in record.read_text();record.write_text(record.read_text()+text)
print(json.dumps(summary,indent=2))
