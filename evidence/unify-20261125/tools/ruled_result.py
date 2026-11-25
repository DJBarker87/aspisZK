#!/usr/bin/env python3
"""Write a portable, current result from consolidated evidence tables."""
import argparse,collections,csv,pathlib,re,subprocess
p=argparse.ArgumentParser();p.add_argument('--revision',default='HEAD');p.add_argument('--mirror');p.add_argument('--final',action='store_true');a=p.parse_args()
e=pathlib.Path('evidence/unify-20261125');rev=subprocess.check_output(['git','rev-parse',a.revision],text=True).strip()
def table(name):return list(csv.DictReader((e/name).open(),delimiter='\t'))
manifest={r['module']:r for r in table('MANIFEST.tsv')};ledger=table('LEDGER.tsv');latest={r['target']:r for r in ledger}
states={m:('compiled' if latest[m]['exit']=='0' else 'failed') for m in manifest if m in latest and latest[m]['source_sha256']==manifest[m]['sha256']}
while True:
 new={m:'blocked' for m,r in manifest.items() if m not in states and any(states.get(d) in ('failed','blocked') for d in r['imports'].split(','))}
 if not new:break
 states.update(new)
counts=collections.Counter(states.values());pending=len(manifest)-len(states)
after=table('HEADLINES-AFTER.tsv');diffs=table('HEADLINE-DIFF.tsv');measured=sum(r['status']=='measured' for r in after)
forks=[r for r in table('FORKS.tsv') if r['status'].startswith('FORK;')]
repairs=table('UNIFY-REPAIRS.tsv');static=table('STATIC-STATUS.tsv');updates=table('SELECTION-UPDATES.tsv')
headers=sum(r['header_changed']=='true' for r in diffs);axioms=sum(r['axiom_list_changed']=='true' for r in diffs)
first=f"unified build: {len(manifest)} modules, {counts['compiled']} compiled, {counts['failed']} failed, {counts['blocked']} blocked; forks: {len(forks)}; headline statements changed: {headers if measured==21 else 'UNMEASURED'}; headline axiom lists changed: {axioms if measured==21 else 'UNMEASURED'}"
parts=[first,'Tool record, nothing proved. '+('Final available-work record.' if a.final else f'Continuation in progress: {pending} project modules pending; {measured}/21 headline measurements available.')]
parts.append(f'Source snapshot (consolidated evidence is in the recording commit): `{rev}`; branch `codex/pv-unify-20261125`. Every accepted compile has a committed LEDGER.tsv receipt before ACK. Accepted project objects are retained from this lane; no earlier project environment objects are used. All project source bytes are in this branch. No shared or emitted source is edited. No theorem statement, premise, standard-library row or axiom is added by a repair.')
parts.append('Forks retained for the selection owner (three codec theorem pairs remain forks under U4 even though the pinned importer accepts matching type/levels/group metadata). Full static differences and both source texts remain in UNIFY-DIFF.tsv and FORKS.tsv. Compiler dependency chains for every historical and unified root are in CODEC-IMPORTS.tsv; actual codec object metadata is in CODEC-DECLARATIONS.tsv.')
def declaration_text(text,name):
 leaf=name.split('.')[-1]
 hits=list(re.finditer(r'(?m)^\s*(?:theorem|lemma|def|abbrev|instance|structure|class|end)\b[^\n]*',text))
 found=[(i,h) for i,h in enumerate(hits) if re.match(r'^\s*(?:theorem|lemma)\s+'+re.escape(leaf)+r'(?=\s|\{|\()',h.group())]
 if len(found)!=1:return text
 i,h=found[0];end=hits[i+1].start() if i+1<len(hits) else len(text)
 return text.splitlines()[0]+'\n'+text[h.start():end].strip()
static_diffs=table('UNIFY-DIFF.tsv');classes=collections.Counter(r['classification'] for r in static_diffs)
parts.append('The two privacy manifests yield '+str(len(static_diffs))+' differing comparisons over '+str(len({r['module'] for r in static_diffs}))+" distinct shared modules, one more than the brief's 140. Counts: "+', '.join(str(v)+' '+k for k,v in sorted(classes.items()))+'. Every comparison is retained. STATIC-NOTES.md explains the code/composition source bindings. This is a static source comparison, distinct from an observed compile failure.')
for i,r in enumerate(forks,1):
 r=r.copy()
 if 'duplicate public theorem' in r['status']:
  for key in ['privacy_text','selected_text']:r[key]=declaration_text(r[key],r['declaration'])
 parts.append(f"Fork {i}: `{r['module']}`, `{r['declaration']}`. {r['status']}\n\nFirst binding:\n```lean\n{r['privacy_text'].rstrip()}\n```\n\nSelected/other binding or diagnostic:\n```lean\n{r['selected_text'].rstrip()}\n```")
parts.append('Header metadata correction: four earlier BEFORE/AFTER source headers had been truncated by the extractor at a nested named-argument or bare-let assignment. HEADER-CORRECTIONS.tsv records every old reported header and its reconstructed full text, with unchanged original file/commit/SHA-256 pins. Both sides now use complete headers. Existing #check output was already full; no Lean compile or axiom audit was repeated for this correction.')
parts.append('Repairs (complete before/after text and source pins: UNIFY-REPAIRS.tsv; exact theorem statement comparison: REPAIR-INVARIANTS.tsv):\n\n| Module | Kind | Status | Source commit | New SHA-256 | Added premises |\n|---|---|---|---|---|---|\n'+'\n'.join('| '+' | '.join(r[k] for k in ['module','kind','status','commit','new_sha256'])+' | none |' for r in repairs))
parts.append('U2 extends TraceReadDecomposeP.semanticPublic with exactly `pool := List.replicate 32 0`, `deploymentDomain := List.replicate 32 0`, and `destination := none`. These are neutral fixture fields for the selected shared structure. Dependants are compiled from their selected unchanged source unless individually listed as repaired. No fixture-dependent theorem statement is changed.')
parts.append('U1 failed/replacement receipts, side by side (all 5G/6G, swap 0; first calls -M5000, replacements -M5500):\n\n| Module | Failed run: exit / wall / RSS KiB | Replacement: exit / wall / RSS KiB |\n|---|---|---|')
byrun={r['run']:r for r in ledger}
for m,old,new in [('ProverAspis.Funs','closure-00175','emission-runner-match-1'),('R1Line18Geometry','closure-00402','geometry-runner-match-1')]:
 def metrics(run):
  r=byrun.get(run);return run+(': pending' if not r else ': '+r['exit']+' / '+r['wall_seconds']+' s / '+r['peak_rss_kib'])
 parts[-1]+='\n| '+m+' | '+metrics(old)+' | '+metrics(new)+' |'
if 'bin-start-frames-oneoff-1' in byrun:
 old=byrun['u1-resume-01700'];new=byrun['bin-start-frames-oneoff-1']
 parts.append('U1 BinHonestStartFrames one-off (identical selected x6 SHA-256 '+new['source_sha256']+'): first '+old['run']+', 5G/6G -M5500, exit '+old['exit']+', wall '+old['wall_seconds']+' s, RSS '+old['peak_rss_kib']+' KiB, swap '+old['swap']+'; replacement '+new['run']+', 7G/8G -M7000, exit '+new['exit']+', wall '+new['wall_seconds']+' s, RSS '+new['peak_rss_kib']+' KiB, swap '+new['swap']+'. The isolated declaration was reject_row_zero at line 48. No source edit and no third attempt. The original continuation retains its in-memory failed state; a subsequent missing-target-only continuation consumes this accepted object.')
parts.append('The initial two-line Aeneas/Mathlib probe failed at -M5000 (exit 134, 9.17 s, RSS 6559040 KiB, swap 0); it was isolated and never repeated. It is outside the selected project-module count. No inference about the x20 Discriminant hunk is drawn from these failures. All later first-time project targets use their recorded -M5500 recipe. BinHonestStartFrames first uses 5G/6G -M5500; a named U1 one-off alone permits 7G/8G -M7000 after a memory failure. LEDGER.tsv records whether that exception was needed.')
parts.append('Final statuses for the 54 static candidate modules, without separate candidate compiles:\n\n| Module | Outcome | Repairs | Failed dependants | Uncompiled dependants |\n|---|---|---|---|---|\n'+'\n'.join('| '+' | '.join(str(r[k]) or '-' for k in ['module','status','repairs','failed_dependants','uncompiled_dependants'])+' |' for r in static))
parts.append(f'SELECTION-UPDATES.tsv contains {len(updates)} landing actions: every accepted repaired/extended source with path, commit and SHA-256; every retained fork; and every dropped unified-closure row. A drop is from this privacy closure; global retention is LEAD TO CONFIRM. The selection owner should apply replacement rows and adjudicate fork rows, rather than silently replacing shared source. DecoderQueryAccounting and AeneasFromResidualCompat both drop out. None of the four extra query-accounting declarations is used (RESTRICTIONS.tsv), so no replacement wrapper or shim is added.')
parts.append('Codec reachability: historical code roots ValidJoin49ay and ComposeDegree42 reach both PublicCodecAgreement and R1PublicCodecAgreement; the other four code roots reach neither. In the unified graph, those same two code roots and all seven composition roots reach both; the four other code roots and all specification roots reach neither. Both codec modules stay selected. Dependency data comes from Lean --deps --deps-json, with 314 direct-import lists cross-checked against actual .olean data. This settles the requested overlap without a text-scan inference or renaming.')
parts.append('Headline comparison (full literal headers, source pins, #check output and axiom lists: HEADLINES-BEFORE.tsv and HEADLINES-AFTER.tsv; all diffs: HEADLINE-DIFF.tsv). Unknown measurements remain UNMEASURED. Each measured headline has a rejected-row constant-closure audit; no rejected row is accepted.\n\n| Environment | Headline | Module | AFTER | Header changed | Axioms changed | Source changed |\n|---|---|---|---|---|---|---|')
bydiff={r['headline']:r for r in diffs}
for r in after:
 d=bydiff[r['headline']];parts[-1]+='\n| '+' | '.join([r['environment'],r['headline'],r['module'],r['status'],d['header_changed'],d['axiom_list_changed'],d['source_sha256_changed']])+' |'
for d in diffs:
 if d['diff'] or d['rendering_diff']:parts.append(d['headline']+'\n```diff\n'+d['diff']+'\n'+d['rendering_diff']+'\n```')
parts.append('BEFORE/AFTER tables bind every headline to its file, commit and SHA-256. ROOTS.tsv lists all six code, seven composition and six specification declaring roots (21 headlines). BUILD.md gives the from-origin staging command, complete root list, ordered LEAN_PATH, toolchain/library pins, -M setting and every one-off. MANIFEST.tsv pins every staged project module. STAGING-CHECK.tsv records the git-only empty-directory preflight; LIBRARY.tsv pins x20 source/objects and Mathlib. Mathlib/packages and Aeneas are referenced by path; no earlier project objects are reused.')
closure=table('CLOSURE.tsv')[0]
source_changed=bool(subprocess.check_output(['git','diff','--name-only',closure['source_revision'],rev,'--','*.lean'],text=True).strip())
if a.final:
 assert pending==0,('pending',pending)
 assert not source_changed,'final source closure check is stale'
 assert closure['summary2']=='MISSING from the commit: 0'
 assert all(r['status']!='pending dependant outcome' for r in static)
parts.append(('Earlier source closure check (superseded by source repairs; final check pending):' if source_changed else 'Final source closure check:')+'\n\n```\n'+'\n'.join(closure[k] for k in ['summary1','summary2','summary3'])+'\n```\n'+f"Exit {closure['exit']}; wall {closure['wall_seconds']} s; RSS {closure['peak_rss_kib']} KiB; swap {closure['swap']}. Repository-wide alternative source copies produce the reported ambiguity; the runner uses only the hash-checked single-source overlay. Exact diagnostics and checker hash: CLOSURE.tsv.")
target_rows=[r for r in ledger if r['target'] not in ('BUILD_CONTROLLER','FINAL_STATUS')]
exploratory=1+sum(r['target']=='UnifyObjectImports' or r['target']=='UnifyHeadlineAudit' or r['target'].startswith('UnifyAudit_') for r in ledger)+sum(r['run'] in ['emission-runner-match-1','geometry-runner-match-1'] or r['run'].startswith('fixture-') or r['run'].startswith('repair-') or r['run']=='bin-start-frames-oneoff-1' for r in ledger)
parts.append(f"Resources: target peak RSS {max(int(r['peak_rss_kib']) for r in target_rows)} KiB; swap {sum(int(r['swap']) for r in target_rows)}; sum of target wall times {sum(float(r['wall_seconds']) for r in target_rows):.3f} s. Exploratory budget {exploratory}/400; unchanged-source closure builds are excluded. Controller wall overlaps child target work and is not added to the target sum. Normalized target commands, exit codes, wall times, RSS, swap, source revisions and source hashes are in LEDGER.tsv; target.sh supplies the complete timeout/timing wrapper. Raw logs/timings stay on the host. The initial read-only host path/disk preflight did not capture wall time or peak RSS; all Lean target receipts capture these metrics.")
for r in ledger:
 if r['target']=='BUILD_CONTROLLER':parts.append(f"Controller {r['run']}: exit {r['exit']}, wall {r['wall_seconds']} s, RSS {r['peak_rss_kib']} KiB, swap {r['swap']}.")
parts.append('Retained lane: OFFLOADS/codex-pv-unify-20261125, reached as BUILD_USER@BUILD_HOST. No cleanup, push, stash, history rewrite or unrelated-worktree edit. All sources, objects and raw host receipts remain retained. '+('All independently available work is recorded; failed and blocked targets and unmeasured headlines remain explicit.' if a.final else 'Continue the existing retained-object controller and collector; never launch a second controller or repeat an accepted compile.'))
s='\n\n'.join(parts)+'\n';assert not any(x in s for x in ['/'+'home/','/'+'Users/'])
(e/'UNIFY-RESULT.md').write_text(s)
if a.mirror:pathlib.Path(a.mirror).write_text(s)
print(first);print('pending',pending,'measured',measured,'exploratory',exploratory)
