#!/usr/bin/env python3
"""Write an explicitly incomplete, resumable build snapshot from portable tables."""
import argparse,collections,csv,pathlib,subprocess
P=argparse.ArgumentParser();P.add_argument('--revision',required=True);P.add_argument('--mirror');a=P.parse_args();a.revision=subprocess.check_output(['git','rev-parse',a.revision],text=True).strip()
E=pathlib.Path('evidence/unify-20261125')
def table(name):
 p=E/name;return list(csv.DictReader(p.open(),delimiter='\t')) if p.exists() else []
manifest={r['module']:r for r in table('MANIFEST.tsv')};ledger=table('LEDGER.tsv');latest={r['target']:r for r in ledger}
compiled={m for m,r in latest.items() if m in manifest and r['exit']=='0' and r['source_sha256']==manifest[m]['sha256']}
failed={m for m,r in latest.items() if m in manifest and r['exit']!='0' and r['source_sha256']==manifest[m]['sha256']}
blocked=set()
while True:
 new={m for m,r in manifest.items() if m not in compiled|failed and set(r['imports'].split(','))&(failed|blocked)}
 if new<=blocked:break
 blocked|=new
pending=set(manifest)-compiled-failed-blocked
forks=table('FORKS.tsv');groups=collections.defaultdict(set)
for r in forks:groups[r['module']].add(r['declaration'])
peak=max(int(r['peak_rss_kib']) for r in ledger);swap=sum(int(r['swap']) for r in ledger);wall=sum(float(r['wall_seconds']) for r in ledger)
exploratory=1+sum(r['target']=='UnifyObjectImports' or r['target']=='UnifyHeadlineAudit' or r['target'].startswith('UnifyAudit_') for r in ledger)
measured=sum(r.get('status')=='measured' for r in table('HEADLINES-AFTER.tsv'))
project_peak=max([int(r['peak_rss_kib']) for r in ledger if r['target'] in manifest]+[0])
s=f'''unified build: {len(manifest)} modules, {len(compiled)} compiled, {len(failed)} failed, {len(blocked)} blocked; forks: {len(groups)}; headline statements changed: UNMEASURED; headline axiom lists changed: UNMEASURED

Tool record, nothing proved. INCOMPLETE SNAPSHOT; {len(pending)} project modules remain pending. The headline AFTER audit has not run. This snapshot does not state that headline statements or axiom lists are unchanged.

Source/evidence snapshot: `{a.revision}`. Branch: `codex/pv-unify-20261125`. Every accepted host receipt is committed separately in LEDGER.tsv before its ACK. The active controller and collector may advance the ledger beyond this snapshot; the committed ledger is authoritative. No unchanged compile is repeated. No source repair has yet been accepted. Exploratory budget: {exploratory}/400, counting the two-line probe and object-reader runs conservatively; unchanged closure-source compiles are excluded.

The 54 static fork-candidate modules have 310 differing declaration/command rows. Observed compile-failure findings are included in the same consolidated table and the list below. Both source texts and environment bindings are in the single consolidated FORKS.tsv; UNIFY-DIFF.tsv contains each complete source diff and classification. These candidates are distinct from observed compile failures. The two privacy manifests yield 141 differing shared modules, one more than the brief's 140 (163 source comparisons: 74 declaration differences, 47 import-only, 40 proof-only, 2 comment/option-only).

| Fork or candidate module | Declaration or command |
|---|---|
'''
for m,names in sorted(groups.items()):s+='| '+m+' | '+', '.join(sorted(names))+' |\n'
s+='''
The required first compile, UnifyProbe (`import Aeneas`, `import Mathlib`), exited 134 with a Lean interpreter memory_exception: 9.17 s, peak RSS 6,559,040 KiB, zero swaps, MemoryHigh 5G / MemoryMax 6G / MemorySwapMax 0 and Lean -M5000. FAILURES.tsv records the diagnostic. It is retained and isolated; no unchanged retry and no cap increase. The independent selected closure continues. The probe is not a selected project module, so it is not included in the first-line project failure count.

The selected emission ProverAspis.Funs failed at closure-00175: exit 134, 129.95 s, RSS 5,122,680 KiB, swap 0; interpreter memory_exception at Lean -M5000. Its historical code receipt repair000004 accepted identical source bytes with -M5500 under the same 5G/6G scope. This runner difference prevents attributing the failure to source selection or x20. No unchanged retry has run; an explicit matched-runner ruling is pending. The authorized independent closure continues. The table records the old receipt and new diagnostic. All six code headlines depend on the failed emission. The seven composition and eight specification headlines are independent of it.

Repairs: UNIFY-REPAIRS.tsv is the consolidated repairs table; it currently has no data rows. No premise or row has been adopted by this pass. SELECTION-UPDATES.tsv currently has no landing-change rows. Any later accepted privacy-only source repair must update both tables with its committed source hash; shared sources are never edited.

Dropped: DecoderQueryAccounting and AeneasFromResidualCompat are both absent from the selected import closure. None of the four DecoderQueryAccounting-only extra declarations is required by this closure. DROPPED.tsv records all 80 unreached selection modules (74 privacy-only, 6 shared). No shim or replacement query-accounting module was added.

Codec overlap follow-up: CODEC-IMPORTS.tsv is a partial actual-object import graph from Lean.readModuleData; an incomplete row is not evidence that a codec module drops out. CODEC-DECLARATIONS.tsv will record each codec object's own declaration metadata. The first reader preflight exited 0 in 1.56 s, peak RSS 1,645,308 KiB, swap 0. Final per-root chains and joint-reachability fork findings await the corresponding root objects. Both codec module names remain selected; neither is declared dropped. The pinned Lean importer's subsumesInfo permits matching theorem duplicates; the final object metadata will test that explanation for successful joint imports. The historical code rebuild's removed fresh objects are not rebuilt.

BEFORE: HEADLINES-BEFORE.tsv records all 21 full source declaration headers, source files/commits/hashes and historical axiom lists. ROOTS.tsv gives each environment/headline binding. AFTER remains pending; tools/after.py will extract actual #check and #print axioms output and report source-hash, header and axiom-list differences, including rendering-only changes. The committed UnifyHeadlineAudit also traverses every headline's type/proof constant closure to reject I2.StdVecReserveRows72Success. The source-token scan has zero active sorry/native_decide hits; historical rejected-row definitions/hypotheses and rejection checks are recorded in RESTRICTIONS.tsv and are not accepted as a headline dependency audit.

BUILD.md records all roots, the ordered LEAN_PATH, pins and staging/launch commands. Source and object hashes for x20 Discriminant and the Mathlib manifest are in LIBRARY.tsv. STAGING-CHECK.tsv records a git-snapshot-only preflight of all 3,286 selected source hashes: no missing source or selection fallback. Only toolchain/Mathlib/Aeneas objects are referenced; all project objects are fresh from this job and retained. No upstream library was compiled.
'''
s+=f'\nResources in recorded target processes so far: peak RSS {peak:,} KiB ({project_peak:,} KiB among project targets), swap {swap}, sum of target wall times {wall:.3f} s. Controller elapsed wall time is pending until its DONE/SUMMARY markers. Per-target scope caps and exact normalized commands, source revisions and source SHA-256 values are in LEDGER.tsv. The initial read-only host-path/disk check did not capture wall/RSS; BUILD.md records that limitation. No raw host log is committed.\n'
s+='''
Continuation: the retained lane is OFFLOADS/codex-pv-unify-20261125. Check for an existing local tools/collect.py process and the host controller before starting anything. The detached controller waits after each target for a committed ACK. Continue a stopped collector with `python3 evidence/unify-20261125/tools/collect.py BUILD_USER@BUILD_HOST`; never start a duplicate. `/tmp/pv-unify-collector-stop` is a local graceful-stop sentinel: if present, remove it only when deliberately resuming collection. Do not signal-stop the collector during a git child operation. The collector waits for index locks without deleting them and checks HEAD before ACK.

Remaining steps: finish the closure walk; process permitted privacy-only repairs and actual shared/changed-declaration forks without repeating unchanged failures; audit each independently available headline even if another is blocked; write AFTER and comparison tables; run the mandated closure-check.py on the final commit for every root; finish the final result and mirror it. No real lead ruling is currently required. A failed module does not end independent work. No push, stash, history rewrite, wallet cleanup, upstream rebuild or unrelated worktree edit has occurred.
'''
s=s.replace('The headline AFTER audit has not run.',f'Headline AFTER currently measures {measured}/21 declarations; all other rows remain explicitly unmeasured.')
s=s.replace('AFTER remains pending;',f'AFTER currently measures {measured}/21 declarations; remaining audits are pending;')
assert not any(x in s for x in ['/'+ 'home/','/'+ 'Users/'])
(E/'UNIFY-RESULT.md').write_text(s)
if a.mirror:pathlib.Path(a.mirror).write_text(s)
print(f'snapshot: {len(compiled)} compiled, {len(failed)} failed, {len(blocked)} blocked, {len(pending)} pending')
