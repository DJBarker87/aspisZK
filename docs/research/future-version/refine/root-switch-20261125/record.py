#!/usr/bin/env python3
"""Generate the record from PATCHES/F-PATCHES and SUMMARY-E's declaration inventory.
No declaration statement is reconstructed or hand-transcribed.
"""
from pathlib import Path
import collections,csv,hashlib,json,re,subprocess,sys
E=Path(sys.argv[1]);O=Path(__file__).parent;R=O.parent/'ROOT-SWITCH-20261125-RECORD.md'
def read(n):return (E/n).read_text()
def sha(b):return hashlib.sha256(b).hexdigest()
patches=[r for n in ['PATCHES.tsv','F-PATCHES.tsv'] for r in csv.DictReader((E/n).open(),delimiter='\t')]
s=read('SUMMARY-E.md').split('Complete declaration inventory',1)[1]
first,tail=s.split('# Definitions with unchanged signatures and changed denotations',1)
defs,later=tail.split('# Later-lane declaration differences from their fetched tips',1)
later=later.split('## All non-arithmetic failures, verbatim',1)[0]
restored=s.split('# Restored emission bridges with identical printed heads',1)[1]
entries=[]
def add(cls,name,body,sets):
    m=re.search(r'Before:\s*```lean\n(.*?)\n```\s*After:\s*```lean\n(.*?)\n```',body,re.S)
    if not m:return
    before,after=m.groups();n=name.strip();module=n.split('.')[0]
    if n.startswith('AspisX1.'):module='AspisX1.Funs'
    provenance=[{k:r[k] for k in ['set','module','declaration','class','patch file']} for r in patches if r['module']==module]
    entry={'class':cls,'name':n,'sets':sets,'before':before,'after':after,'patch_rows':provenance}
    # A common final source may be inventoried separately in all three lanes.
    old=next((e for e in entries if e['name']==n and e['before']==before and e['after']==after),None)
    if old:old['sets']=','.join(sorted(set(old['sets'].split(','))|set(sets.split(','))))
    else:entries.append(entry)
cls=''
for m in re.finditer(r'^(## [^\n]+|### [^\n]+)\n(.*?)(?=^## |^### |\Z)',first,re.M|re.S):
    head,body=m.groups()
    if head.startswith('## '):cls=head[3:]
    else:add(cls,head[4:],body,'S1')
for m in re.finditer(r'^## ([^\n]+)\n(.*?)(?=^## |\Z)',defs,re.M|re.S):
    name,cls=m[1].split(' — ');add(cls,name,m[2],'S1')
for m in re.finditer(r'^## ([^\n]+)\n(.*?)(?=^## |\Z)',later,re.M|re.S):
    cls,sets,name=m[1].split(' — ');add(cls,name,m[2],sets)
for m in re.finditer(r'^## ([^\n]+)\n(.*?)(?=^## |\Z)',restored,re.M|re.S):add('EMISSION-RESTATED-SAME-PRINTED-HEAD',m[1],m[2],'S1')
entries.append({'class':'LEGACY-DEPENDENT-REMOVAL','name':'AspisRRSalt44Received.projected_visit_received','sets':'branch','before':(O/'REMOVED-RECEIVED.txt').read_text().rstrip(),'after':'[removed]','patch_rows':[]})
for h in json.loads((O/'REMOVED-LEGACY-FINDINGS.json').read_text()):
    entries.append({'class':'LEGACY-REMOVED','name':h['module']+'.'+h['declaration'],'sets':'branch','before':h['statement'],'after':'[removed]','patch_rows':[],'last_containing_commit':'6a082ac01f1','last_source_commit':'6a082ac01f1','legacy_finding':True})
changes=list(csv.DictReader((O/'CHANGES.tsv').open(),delimiter='\t'));by={r['module']:r for r in changes}
# F contains one later removal absent from the earlier E inventory. Preserve its
# full table statement verbatim, rather than reconstructing it from source.
for row in patches:
    name=row['module']+'.'+row['declaration']
    if row['module'] in by and row['statement changed']=='yes' and ';' not in row['declaration'] and not any(e['name']==name for e in entries):
        if row['new statement head']=='[removed]':
            entries.append({'class':row['class'],'name':name,'sets':row['set'],'before':row['old statement head'],'after':'[removed]','patch_rows':[row]})

base='0cd1979c508325a085920011a4bc39b3455a7072'
for e in entries:
    if e['after']=='[removed]' and not e.get('legacy_finding'):
        e['last_containing_commit']=base
        n=e['name'].split('.')[0];path=by[n]['path']
        e['last_source_commit']=subprocess.check_output(['git','log','-1','--format=%H',base,'--',path],text=True).strip()
(O/'DECLARATIONS.json').write_text(json.dumps(entries,ensure_ascii=False,indent=2)+'\n')
ev=json.loads((O/'EVIDENCE-SUMMARY.json').read_text());results=json.loads((O/'COMPILE-RESULTS.json').read_text()) if (O/'COMPILE-RESULTS.json').exists() else None
final=json.loads((O/'FINAL-COMPARISON.json').read_text()) if (O/'FINAL-COMPARISON.json').exists() else None
counts=collections.Counter(r['class'] for r in changes)
lines=['Lands as a group with the privacy lead\'s branch; the deployed-verifier refinement certificates (about 1,262 modules) are deferred and not verified at the new format; the 439 unselected fund modules were not walked.','',
'Target not yet established. This lane switches four canonical layout modules to the 55cb79f7f51 bytes, the canonical AspisX1 Funs/Types to the item-29 emission, and applies the accepted S1/S2/S3 source repairs and oracle weakening. It removes the authorized legacy bridges and projected_visit_received. Duplicate previous-format copies are retained. No new proof idea is claimed.','',
f'Base: `{base}` on `aspis/root-switch-20261125`; the fetched origin/future-version was this same commit. The source application is committed at `352963587ca2ac9a08067cf647c5c4c795448e3e`; `b731a3c63bd` removes the orphaned doc comment left by the received-theorem deletion. Every scratch source matched the frozen original at its canonical branch path: zero RE-DERIVED files. S1 base: 5cc3a4f02447acb872d8a0f680103d6d6dedc652; S2 base: d6c7451ac875774fbdc056b4cba374a03a92d610; S3 base: 139ee4df0a71f7540a5ae37c1c7eae13618716f2. The three AspisHonestOracle* files were checked against the S1 base as well.','',
'The landing lead’s X21 walk compiled 1,963 of 1,963 modules with no source change, recorded on aspis/fund-switch-20261125 at f38161e8589; 439 unselected fund modules were not walked. FUND-CONE.txt is copied byte for byte from G-FUND-CONE.txt. The 1,262 deployed-verifier refinement certificates and neighbours in DEFERRED-AT-NEW-FORMAT.tsv were proved against the previous layout and emission, are NOT re-verified at the item-29 format, are in no resolution manifest for the switched format, and must be walked before the refinement lane resumes or before any of them is cited. In this lane’s earlier focused work, no fund, deferred or privacy-only sources were edited or compiled. PRIVACY-CONE.tsv is empty under the supplied partition. The privacy lead owns its five prepared layout restatements; its reported 1,139 successful modules are supplied context, not evidence established here.','',
'Canonical source mapping and byte provenance:','',
'| Module | Origin of new bytes | Canonical destination | SHA256 after |','|---|---|---|---|']
for r in changes:
    if r['class'] in ['LAYOUT-ROOT','EMISSION']:lines.append('| '+r['module']+' | `'+r['source of new bytes']+'` | `'+r['path']+'` | `'+r['sha256 after']+'` |')
lines+=['','Phase A and A-ROOT-DIFF.patch identify the two original layout paths under docs/research/100bit-spend-path-20261013/lean/. Those exact blobs at 55cb79f7f513537bb1f8f8b272808aa87f0d9bd2 went to the X20 canonical x6-ported-src/BinMerkle32Path.lean and BinMerkleNodeCodec.lean paths shown above; the old 100bit copies were not changed. The other two layout blobs went to their identically named canonical refine paths. BinGrammar and BinSharedGrammarBridge were resolved from the manifest to x6-ported-src, and their before bytes matched their frozen originals. Sparse-checkout omissions were read from git blobs, never treated as absent sources.','']
for n in ['FunsExternal','TypesExternal']:
    path='evidence/aspis-extraction-20261112/x20-disc/host-record/joint-sources/AspisX1/'+n+'.lean'
    b=subprocess.check_output(['git','show','HEAD:'+path]);item=(E/'d-item29'/'AspisX1'/(n+'.lean'))
    # Item package files may be flat; assert equality with whichever preserved package path exists.
    candidates=list((E/'d-item29').rglob(n+'.lean'));assert candidates and all(f.read_bytes()==b for f in candidates)
    lines.append(f'AspisX1.{n} is unchanged; the item-29 package and canonical closure copies are byte-identical: `{sha(b)}`.')
lines+=['','F1 dependency comparison (accepted F-CLOSURE-DIFF.tsv; these are constant-closure sizes):','','| Final theorem | Landed | Switched | Differing constants |','|---|---:|---:|---:|',
'| single_pass_final | 6014 | 6014 | 9 |','| campaign_D4_final | 5074 | 5074 | 0 |','| campaign_bound_final | 5074 | 5074 | 0 |','| campaign_count_final | 5122 | 5122 | 0 |','| campaign_split_final | 5580 | 5580 | 0 |','',
"The four campaign theorems' statements depend on no changed definition; single_pass_final's printed statement is unchanged but its MEANING changes through these nine node-layout constants:",'']
for r in csv.DictReader((E/'F-CLOSURE-DIFF.tsv').open(),delimiter='\t'):lines.append('- `'+r['constant']+'` ('+r['what differs']+').')
lines+=['','WITNESS WEAKENING: absorb_answer gains label ≠ 255. A new-format node input whose left child ends in a zero byte is byte-identical to an absorb input with label 255. The universal old answer therefore cannot be retained with the new node oracle. The exact before/after contract and full oracle definition are generated below. The six production applications are ordinary_row (160+i with i<40), row31_blocks (191), query_literal (191), initial_bounded (160), reseed_bounded (186), and ordinary_trace (160+i with i<40); none used label 255, and their statements remain unchanged.','',
'node_charge_le_label and node_decodes_class retain their statements but are VACUOUS at the new layout: their decoding premise is impossible because separator byte 255 exceeds the label bound 199. node_eq_absorb has a different decomposition, with label 255 and a 32-byte payload; its exact statement change follows below. parent_frame, parent_refines, parent_deployed_refines and parent_refines_bytes have unchanged printed heads but now use four-part parentParts (tag, left, separator, right); these restored bridges are not final removals.','',
'The older salt rounds independently retain nodeAddrT (τ) = [τ] ++ bytes l ++ bytes r, length 65 (AspisRRSalt9Trees), beside nodeC = [0x12] ++ bytes l ++ [0xFF] ++ bytes r (AspisRRSalt46Grammar). The old default-tag projection bridges do not establish agreement with the new Fixed constructor.','',
'The removed separated_zero_answer, honest_oracle_node_mismatch and replay_node_prefix_mismatch are FINDINGS about the old-versus-new mismatch, retained at the previous source revision; they are not disowned. The fourth-pass label-255 collision diagnostic and node_nonzero are preserved experiment-only findings, not repository deletions: WitnessCollision was never a canonical branch module and has no last-containing repository commit. Its node_is_absorb byte collision remains meaningful; node_forced_answer uses the former universal contract and is not a theorem of the weakened contract. Their exact inventoried statements are retained below.','',
'Except for the two legacy findings removed after the base, the last-containing ancestor for each repository removal is the base commit above; the last source-edit commit is listed per declaration. The previous-format campaign closure stays pinned by x20-rr-ksc-final-resolution.json at 85bf2ebd5fd011754732b1accf3b647826853d80. The S2/S3 removals also retain their frozen bases and full statements in the generated inventory.','',
"Evidence by source fingerprint against the scratch measurement plus focused compiles; a coherent rebuild from a fresh clone is owed for the LANDED commit; done for the campaign closure at this branch's commit 88ad6b0386d.",'','Fresh-clone campaign closure evidence: [fresh-clone-x22-20261126](fresh-clone-x22-20261126/README.md). The definitive landed integration commit rebuild remains owed.','',
f'EVIDENCE.tsv covers {ev["rows"]} set-specific occurrences: {ev["equal"]} equal source hashes, {ev["not_equal"]} unequal, zero unequal import lists. The unequal source is solely the authorized removal in AspisRRSalt44Received. The fresh branch reverse cone has {ev["reverse_cone"]} modules and no modules beyond G-PARTITION.tsv. Accepted measurement: S1 1,824 compiled / 0 failed; S2 1,956 cone modules compiled / 0 failed (plus two support modules); S3 1,686 compiled / 3 failed. A failed or removed declaration receives no successful reuse claim. EVIDENCE.tsv records accepted status and attempt identifiers separately from hash equality.','']
if (O/'IMPORT-CLOSURE-AUDIT.json').exists():
    closure=json.loads((O/'IMPORT-CLOSURE-AUDIT.json').read_text());lines+=['Full project dependency source audit: `'+json.dumps(closure['sets'])+'`. The only mismatch is the authorized received-theorem removal; no additional changed dependency requires recompilation. Package/toolchain objects are reused from the accepted environment and not freshly rebuilt.','']
if results:
    c=collections.Counter(r['class'] for r in results['attempts']);lines+=[f'Focused host results: {len(results["attempts"])} compiler invocations, classification counts `{dict(c)}`. COMPILE-RESULTS.json retains every exact target, source revision, hash, attempt, exit, wall time, peak RSS, swaps, cgroup peak, no-swap limits, admission reservation and axiom output. One scope at a time; MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. The initial host free-space preflight was 66.3 GiB, checked again before every compile. UNRESOLVED-OWNER.tsv lists every ENV-OTHER module and its error; these environment failures were not investigated. No such module is claimed verified.','']
if (O/'COMPILE-SUMMARY.json').exists():
    lines+=['Final per-module outcomes (superseded attempts remain in the raw receipts): `'+json.dumps(json.loads((O/'COMPILE-SUMMARY.json').read_text()),sort_keys=True)+'`. The received syntax failure was corrected by removing its orphaned doc comment; the two salt-155 import failures were resolved after compiling the previously failed salt-153 sources. Those retries changed the source or available dependency evidence. No unchanged full regression was rerun.','']
if final:lines+=[f'One recompile of AspisRRKSC5Final from branch bytes, with the five #check and #print axioms commands appended in the temporary overlay: five-statement character-for-character comparison `{final["character_for_character"]}`; axioms `{final["axioms"]}`. No whitespace normalization was applied. FINAL-COMPARISON.json contains the exact comparison.','']
lines+=['Dependents of removed legacy findings: no declaration uses either removed name. An existing module comment mentions nodeInput_not_separated.','', 'findings about the previous layout that motivated the item-29 node format; false at the new layout by design; retained here and at that commit','', 'Apart from the later runs recorded above, this lane did not run or claim a new extraction, SBF rebuild, Rust rebuild, whole-manifest replay, fund verification or deployed-verifier refinement verification. Runtime, adversarial and reproducible-build gates are not rerun for these Lean source edits. The definitive coherent fresh-clone run is owed after the lanes land. x22-root-switch-resolution.json is an import-closed source-resolution inventory, not a claim of that rebuild.','',
'Files changed by class: `'+json.dumps(dict(counts),sort_keys=True)+'`. CHANGES.tsv and apply.py verify before/base/after hashes; STALE-COPIES.tsv lists every retained noncanonical copy.','',
'Generated declaration inventory. Input hashes: `'+json.dumps({n:sha((E/n).read_bytes()) for n in ['PATCHES.tsv','F-PATCHES.tsv','SUMMARY-E.md']},sort_keys=True)+'`. PATCHES.tsv/F-PATCHES.tsv identify operation history; the Complete declaration inventory determines the final before/after pairs, avoiding classification of temporarily removed then restored declarations as final removals. DECLARATIONS.json carries the patch-row provenance.','']
if (O/'CHECKS.json').exists():
    checks=json.loads((O/'CHECKS.json').read_text());lines+=['Landing checks: review_landing.py returned exit 0 at `'+checks['reviewed_revision']+'`; no unsound constructs, raised limits, identifier hits, binary identifier hits or coauthor trailers. All 60 changed Lean hashes have exit-0 evidence entries, of which 59 are inherited scratch fingerprint evidence. The generic review did not credit environment-specific X20/X21 or bind-first entries; its heuristic does not replace this lane\'s stated evidence method and limits. The separate pre-push identifier check ran un-piped and returned exit 0 with zero file or commit-message hits. Manifest recomputation and git diff --check passed. CHECKS.json records these results.','']
for e in sorted(entries,key=lambda e:(e['class'],e['name'],e['sets'])):
    lines+=['## '+e['class']+' — '+e['sets']+' — '+e['name'],'']
    if e.get('last_containing_commit'):lines+=['Last containing commit: `'+e['last_containing_commit']+'`; last source-edit commit: `'+e['last_source_commit']+'`.','']
    lines+=['Before:','```lean',e['before'],'```','','After:','```lean',e['after'],'```','']
if (O/'HAND-BACKS.json').exists():
    handbacks=json.loads((O/'HAND-BACKS.json').read_text());initial=[]
    for h in handbacks:
        initial+=['HAND BACK: '+h['module']+'.'+h['declaration'],'','Full statement:','```lean',h['statement'],'```','',h['tried'],'','Exact failure / goal:','```text',h['exact_failure'].rstrip(),'```','']
    lines[2:2]=initial
text='\n'.join(lines)+'\n' 
assert not re.search(r'/Users/|/home/|100\.108\.',text)
R.write_text(text)
print('Generated',len(entries),'declaration entries;',len(text),'bytes')
