#!/usr/bin/env python3
"""Render the certificate section from consolidated portable evidence."""
import argparse,csv,hashlib,json,pathlib
p=argparse.ArgumentParser();p.add_argument('--mirror');a=p.parse_args();e=pathlib.Path('evidence/unify-20261125')
table=lambda f:list(csv.DictReader((e/f).open(),delimiter='\t'))
modules=table('MANIFEST-cert.tsv');prereqs=table('MANIFEST-cert-prereqs.tsv');ledger=table('LEDGER-cert.tsv');accepted={r['target'] for r in ledger if r['exit']=='0'};failed={r['target'] for r in ledger if r['exit']!='0' and r['target'] not in accepted and r['target']!='BUILD_CONTROLLER'}
c=sum(r['module'] in accepted for r in modules);f=sum(r['module'] in failed for r in modules);b=236-c-f;diff=table('HEADLINE-DIFF-cert.tsv');after=table('HEADLINES-AFTER-cert.tsv');measured=sum(r['status']=='measured' for r in after);headers=sum(r['header_changed']=='true' for r in diff);axioms=sum(r['axiom_list_changed']=='true' for r in diff)
comparison=f'statements changed: {headers}; axiom lists changed: {axioms}' if measured==11 else f'headline statement/axiom comparison: UNMEASURED {11-measured}/11; source headers changed: {headers}; measured axiom changes: {axioms}'
headline=f'certificate layer: {c} compiled / {f} failed / {b} blocked of 236; forks found: 0 new (3 inherited); {comparison}'
resource=json.loads((e/'RESOURCE-cert.json').read_text());validation=json.loads((e/'VALIDATION-cert.json').read_text());closure=table('CLOSURE-cert.tsv')[0]
for name,key in [('MANIFEST.tsv','first_manifest_sha256'),('ORDER.tsv','first_order_sha256'),('LEDGER.tsv','first_ledger_sha256')]:assert hashlib.sha256((e/name).read_bytes()).hexdigest()==validation[key],name
section='''## CERTIFICATE LAYER

'''+headline+'''

Tool record, nothing proved. This is a resource-paused continuation, not a
completed certificate recompile. The 3286 accepted first-walk modules, manifest,
order and ledger are unchanged. Their objects are used by reference; none was
recompiled. Every new accepted receipt was committed before ACK.

Selection 3812eb406d8 was read from git objects, without checkout or merge.
The table has 12182 distinct module names across 12184 rows (two existing
emission alternatives). All 236 added privacy-only blob hashes match their
commit:source_path bindings at 931f76314fe. The 37 relabelled rows retain their
previous source bytes. MANIFEST-cert.tsv and ORDER-cert.tsv are the extension.

LEAD TO CONFIRM: the promised import condition does not hold. Initial imports
outside the extension and first walk are exactly AspisRR149Addressing,
AspisRR151Cells and AspisRR151Path. Their selected transitive closure needs 51
additional prerequisites (37 shared, 14 sound-only), all pinned and hash-matched
in MANIFEST-cert-prereqs.tsv. IMPORTS-cert.tsv records every edge. Every import
is now resolved to an extension source, selected prerequisite, accepted
first-walk object, or pinned library. All 236 additions are root-reachable.
SELECTION-UPDATES-cert.tsv proposes the 14 transitive sound-only-to-shared
relabels, with unchanged path/commit/hash, for the selection owner. No binding
was replaced by a privacy copy and no shared source was patched.

UNIFY-DIFF-cert.tsv compares the seven additional shared differences:
AspisRR142Modes, AspisRR145Coupling, AspisRR146Core, AspisRR148OffAlias,
AspisRR149Graphs, AspisRR150Path, AspisRR151Path. All seven differ only in imports;
nonimport code and theorem headers match. Earlier comparisons remain in
UNIFY-DIFF.tsv. No new compiler fork has been observed in the accepted prefix;
the remaining modules have not been tested. The three inherited codec forks
remain under U4. No proof repair, added premise, named draft row or axiom was
introduced in this continuation.

HEADLINES-BEFORE-cert.tsv contains all eleven full source declaration headers
and the packaged AXIOMS.tsv record at 931f76314fe. Each packaged list is
propext, Classical.choice, Quot.sound. AUDIT-TARGETS.tsv was also read; eight
headline pairs are absent from that wider inventory, so AXIOMS.tsv supplies
their explicit packaged audit record. The conditional native headline is
declared in AspisPrivacyCertificate63_65r and audited through
AspisPrivacyCertificate63_67z; both bindings are recorded.

HEADLINES-AFTER-cert.tsv and HEADLINE-DIFF-cert.tsv have one row per headline.
Every source header is unchanged. All eleven unified #check/axiom measurements
are explicitly UNMEASURED because the resource pause prevents their roots from
being built. They are never counted as unchanged axiom lists. Their committed
joint and per-root audit sources are ready for the remaining walk.

| Headline | Declaring file | BEFORE commit | AFTER measurement |
|---|---|---|---|
'''
before=table('HEADLINES-BEFORE-cert.tsv')
for r in before:section+='| '+r['headline'].split('.')[-1]+' | `'+r['file']+'` | `'+r['commit']+'` | UNMEASURED |\n'
section+='''
ROOTS.tsv retains its original rows and adds the eleven certificate headline
rows (nine roots), also isolated in ROOTS-cert.tsv. Every root uses the manifest
mapping to one logical source root. Ordered LEAN_PATH is: certificate objects;
first-walk objects by reference; Cli, batteries, Qq, aesop, proofwidgets,
importGraph, LeanSearchClient, plausible, mathlib package objects; x20 Aeneas
objects. BUILD.md gives the exact ordered paths, root list and reconstruction
commands. stage_all.py exported all 3573 sources from the recording git snapshot
and checked their hashes, without running Lean or exporting project objects.
The fresh recipe includes both headline audits; it was not executed in this
pass because first-walk accepted compiles must not repeat.

The mandated checker ran once on the nine certificate roots at source snapshot
`'''+closure['source_revision']+'''`. Its three summary lines are:

```text
'''+closure['summary1']+'\n'+closure['summary2']+'\n'+closure['summary3']+'''
```

Checker exit '''+closure['exit']+', wall '+closure['wall_seconds']+' s, peak RSS '+closure['peak_rss_kib']+' KiB, swap '+closure['swap']+'''.
CLOSURE.tsv preserves the first-walk row and adds this certificate row;
CLOSURE-cert.tsv isolates it. The exit reflects repository-wide alternative
copies; MISSING is zero. SELECTED-CLOSURE-cert.tsv records the unique source
mapping per certificate root. Subsequent evidence-only commits do not change
the checked Lean sources, so the unchanged checker is not repeated.

| New target | Exit | Wall s | Peak RSS KiB | Swap |
|---|---:|---:|---:|---:|
'''
for r in ledger:
 if r['target']!='BUILD_CONTROLLER':section+=f"| {r['target']} | {r['exit']} | {r['wall_seconds']} | {r['peak_rss_kib']} | {r['swap']} |\n"
section+='\nSelected prerequisites: '+str(sum(r['module'] in accepted for r in prereqs))+' compiled / '+str(sum(r['module'] in failed for r in prereqs))+' failed / '+str(sum(r['module'] not in accepted and r['module'] not in failed for r in prereqs))+''' resource-blocked of 51.
Certificate calls use the packaged -M5000 recipe; selected prerequisites use
the unification -M5500 recipe. Each passes turn.sh in a separate MemoryHigh=5G,
MemoryMax=6G, MemorySwapMax=0 scope, one target at a time. LEDGER-cert.tsv holds
the exact normalized command, source revision/hash and resource receipt.
The controller's 1G/2G scope exited 1 after '''+str(resource['controller_wall_seconds'])+' s, peak RSS '+str(resource['controller_peak_rss_kib'])+''' KiB, swap 0, because its next runner failed the disk preflight. Short capped
status/transfer calls did not capture individual wall/RSS; that limitation is
explicit in RESOURCE-cert.json and is not inferred as a compile receipt.

LEAD RESOURCE ACTION NEEDED: U5 requires pausing below 65011712 KiB free.
Before submission free space was '''+str(resource['pre_submission_free_kib'])+' KiB; at the pause '+str(resource['first_pause_free_kib'])+' KiB; latest recorded '+str(resource['latest_free_kib'])+''' KiB. The guard returned 94 before Lean was invoked for
AspisPrivacyCertificate62ab (cert-0008); this is not a compiler failure or a
memory kill. No target may run until the floor is restored. No host file or
object was deleted, no cap or disk threshold was lowered, and no accepted
compile was repeated. Capacity must be supplied under the binding disk rule.

All sources, objects and raw receipts remain retained in
OFFLOADS/codex-pv-unify-cert-20261125. The original controller and collector are
stopped. After the lead resolves capacity, commit/deploy the current
cert_launch.sh, select a fresh CERT_ROUND and unique launcher log, and resume
the retained controller/collector. Its seven accepted objects are reused;
AspisPrivacyCertificate62ab has no Lean receipt and is the next unattempted
module. Finish the remaining 230 certificate modules and 50 prerequisites,
then measure all eleven headlines and update this section. Do not repeat the
completed source check unless Lean sources change.
'''
path=e/'UNIFY-RESULT.md';old=path.read_text();old=old.split('\n## CERTIFICATE LAYER\n')[0]
if old.startswith('certificate layer:'):old=old.split('\n\n',1)[1]
out=headline+'\n\n'+old.rstrip()+'\n\n'+section
assert not any(x in out for x in ['/'+'home/','/'+'Users/'])
path.write_text(out)
if a.mirror:pathlib.Path(a.mirror).write_text(out)
print(headline)
