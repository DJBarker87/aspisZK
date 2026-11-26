#!/usr/bin/env python3
"""Render the certificate section from consolidated portable evidence."""
import argparse,csv,hashlib,json,pathlib
p=argparse.ArgumentParser();p.add_argument('--mirror');a=p.parse_args();e=pathlib.Path('evidence/unify-20261125')
table=lambda f:list(csv.DictReader((e/f).open(),delimiter='\t'))
modules=table('MANIFEST-cert.tsv');prereqs=table('MANIFEST-cert-prereqs.tsv');ledger=table('LEDGER-cert.tsv');accepted={r['target'] for r in ledger if r['exit']=='0'}
failed={r['target'] for r in ledger if r['exit']!='0' and r['target'] not in accepted and r['target']!='BUILD_CONTROLLER'}
c=sum(r['module'] in accepted for r in modules);f=sum(r['module'] in failed for r in modules);b=236-c-f
diff=table('HEADLINE-DIFF-cert.tsv');after=table('HEADLINES-AFTER-cert.tsv');measured=sum(r['status']=='measured' for r in after);headers=sum(r['header_changed']=='true' for r in diff);axioms=sum(r['axiom_list_changed']=='true' for r in diff)
comparison=f'headline statements changed: {headers}; headline axiom lists changed: {axioms}' if measured==11 else f'headline statement/axiom comparison: UNMEASURED {11-measured}/11; source headers changed: {headers}; measured axiom changes: {axioms}'
new_forks=len(failed & {r['module'] for r in modules+prereqs})
headline=f'certificate layer: {c} compiled / {f} failed / {b} blocked of 236; forks found: {new_forks} new (3 inherited); {comparison}'
headline+='; axiom rendering changes: '+str(sum(r['axiom_rendering_changed']=='true' for r in diff))+' (whitespace only)'
resource=json.loads((e/'RESOURCE-cert.json').read_text());validation=json.loads((e/'VALIDATION-cert.json').read_text());closure=table('CLOSURE-cert.tsv')[0]
for name,key in [('MANIFEST.tsv','first_manifest_sha256'),('ORDER.tsv','first_order_sha256'),('LEDGER.tsv','first_ledger_sha256')]:assert hashlib.sha256((e/name).read_bytes()).hexdigest()==validation[key],name
complete=c==236 and all(r['module'] in accepted for r in prereqs) and measured==11
section='## CERTIFICATE LAYER\n\n'+headline+'\n\nTool record, nothing proved. '
section+=('The certificate walk and all eleven headline audits are complete.' if complete else 'The certificate walk is incomplete; unavailable measurements remain explicit.')
section+=''' The 3286 accepted first-walk modules, manifest, order and ledger remain
byte-identical. Their compiled objects were reused by reference. Every new
accepted receipt was committed before ACK; no accepted compile was repeated.

Selection 3812eb406d8 was read from git objects, without checkout or merge.
It contains 12182 distinct module names across 12184 rows (two pre-existing
emission alternatives). All 236 new privacy-only blobs match their selected
commit:path SHA-256 at 931f76314fe. The 37 relabelled rows keep the same source.
MANIFEST-cert.tsv and ORDER-cert.tsv extend the original walk.

Initial imports outside the 236 and first walk were AspisRR149Addressing,
AspisRR151Cells and AspisRR151Path. Their closure requires 51 additional
selected prerequisites (37 shared, 14 sound-only), pinned and hash-matched in
MANIFEST-cert-prereqs.tsv. The lead explicitly confirmed these soundness
bindings on 25 November; no privacy copy replaces them. Every import resolves
to an extension module, selected prerequisite, accepted first-walk module or
pinned library. All 236 additions are root-reachable. Keep the 14 proposed
sound-only-to-shared relabels in SELECTION-UPDATES-cert.tsv for the selection
owner; those administrative changes retain their path, commit and hash.

The seven further byte differences (AspisRR142Modes, AspisRR145Coupling,
AspisRR146Core, AspisRR148OffAlias, AspisRR149Graphs, AspisRR150Path,
AspisRR151Path) are import-only with identical nonimport code and theorem
headers, recorded in UNIFY-DIFF-cert.tsv. Earlier comparisons remain in
UNIFY-DIFF.tsv. No shared source was patched. The three inherited duplicate
codec-name forks remain under U4. No certificate proof repair, added premise,
named draft row or axiom was introduced.

HEADLINES-BEFORE-cert.tsv holds the eleven complete source declaration headers
and packaged AXIOMS.tsv records at 931f76314fe. AUDIT-TARGETS.tsv was also read;
eight headline pairs are absent from that wider inventory, so their explicit
packaged AXIOMS.tsv entries supply BEFORE. Each packaged axiom list is
propext, Classical.choice, Quot.sound. HEADLINES-AFTER-cert.tsv records actual
#check and #print axioms output from accepted unified audit receipts, with a
HEADLINE-DIFF-cert.tsv row per headline. Full statement text is in those tables.
The conditional native headline is declared in AspisPrivacyCertificate63_65r;
its audit root is AspisPrivacyCertificate63_67z.

| Headline | Declaring file | AFTER status | Axioms |
|---|---|---|---|
'''
for r in after:
 section+='| '+r['headline'].split('.')[-1]+' | `'+r['file']+'` | '+r['status']+' | '+r['axioms'].replace('\n',' ')+' |\n'
section+='\nSource statement differences: '+str(headers)+'. Measured axiom-list differences: '+str(axioms)+'. Axiom rendering differences: '+str(sum(r['axiom_rendering_changed']=='true' for r in diff))+'.\n'
for r in diff:
 if r['diff']:section+='\n'+r['headline']+':\n\n```text\n'+r['diff']+'\n```\n'
section+='''
ROOTS.tsv retains its original prefix and adds eleven certificate headline
rows (nine roots); ROOTS-cert.tsv isolates them. BUILD.md supplies the roots,
source staging and exact ordered LEAN_PATH: certificate objects; first-walk
objects by reference; Cli, batteries, Qq, aesop, proofwidgets, importGraph,
LeanSearchClient, plausible, mathlib package objects; x20 Aeneas objects.
Library/toolchain pins are unchanged. The source-only reconstruction export
checked all 3573 selected hashes and includes both audit roots. It contains
zero project objects. Its complete fresh-build recipe was supplied without
replaying the 3286 accepted first-walk compiles.

The mandated source checker ran once on the nine certificate roots at
`'''+closure['source_revision']+'''`. Its three summary lines were:

```text
'''+closure['summary1']+'\n'+closure['summary2']+'\n'+closure['summary3']+'''
```

Checker exit '''+closure['exit']+', wall '+closure['wall_seconds']+' s, peak RSS '+closure['peak_rss_kib']+' KiB, swap '+closure['swap']+'''.
CLOSURE.tsv retains the first-walk row and adds this extension; CLOSURE-cert.tsv
isolates it. Exit 3 reports repository-wide alternative copies. MISSING is 0;
SELECTED-CLOSURE-cert.tsv records the runner's unique selected source graph.
No root or dependency source changed after that check, so it was not repeated.
Only audit wrappers outside the checked root closure were corrected.

'''
pc=sum(r['module'] in accepted for r in prereqs);pf=sum(r['module'] in failed for r in prereqs)
section+=f'Selected prerequisites: {pc} compiled / {pf} failed / {51-pc-pf} blocked of 51.\n'
targets=[r for r in ledger if r['target'] not in ['BUILD_CONTROLLER','FINAL_STATUS']]
section+='Certificate targets use the packaged -M5000 recipe; selected prerequisites\nuse -M5500. Each passed turn.sh in its own MemoryHigh=5G, MemoryMax=6G,\nMemorySwapMax=0 scope, one target at a time. LEDGER-cert.tsv records exact\nnormalized commands, source revisions/hashes, exits, wall, RSS and swap.\n'
section+=f"Accepted source/audit targets: {len([r for r in targets if r['exit']=='0'])}; target wall sum {sum(float(r['wall_seconds']) for r in targets):.2f} s; peak target RSS {max(int(r['peak_rss_kib']) for r in targets)} KiB; swap {sum(int(r['swap']) for r in targets)}.\n\n"
section+='| Controller | Exit | Wall s | Peak RSS KiB | Swap |\n|---|---:|---:|---:|---:|\n'
for r in ledger:
 if r['target']=='BUILD_CONTROLLER':section+=f"| {r['run']} | {r['exit']} | {r['wall_seconds']} | {r['peak_rss_kib']} | {r['swap']} |\n"
section+='''
The initial controller paused at U5's disk guard before cert-0008 invoked Lean;
that was no compiler failure or memory kill. The lead restored capacity by
hard-linking identical snapshot sources, with nothing deleted. Resume preflight
reported 73467796 KiB free, above the unchanged 65011712 KiB floor. The resumed
controller reused all seven accepted receipts/objects and scheduled only
unattempted modules. No host file was deleted and no cap or threshold changed.
'''
if 'final_free_bytes' in resource:section+='Final free space: '+str(resource['final_free_bytes'])+' bytes.\n'
section+='Short capped status/transfer calls did not capture individual wall/RSS;\nthat historical metadata limitation is retained in RESOURCE-cert.json.\n'
if new_forks:
 section+='\nFailed targets and exact diagnostics are in FAILURES-cert.tsv; dependent\nmodules remain blocked and independent targets continued.\n'
section+='\nThe first joint and nine per-root audit wrappers failed only on an unsupported\npp.width option. FAILURES-cert.tsv retains their exact diagnostics; the raw\noutputs remain on the host. The option was removed from all ten wrappers and\nthe generator. A smallest per-root audit then passed before the corrected joint\naudit. No successful project compile was repeated; these changed audit sources\nare the only Lean edits in this continuation. All eleven final measurements\ncome from the accepted corrected joint audit.\n'
section+='\nAll sources, compiled objects and raw host receipts remain retained in\nOFFLOADS/codex-pv-unify-cert-20261125. '
section+=('The detached walk is DONE-cert and all receipt ACKs are complete.\n' if complete else 'The remaining work is recorded in PROGRESS.md.\n')
path=e/'UNIFY-RESULT.md';old=path.read_text().split('\n## CERTIFICATE LAYER\n')[0]
if old.startswith('certificate layer:'):old=old.split('\n\n',1)[1]
out=headline+'\n\n'+old.rstrip()+'\n\n'+section
assert not any(x in out for x in ['/'+'home/','/'+'Users/'])
path.write_text(out)
if a.mirror:pathlib.Path(a.mirror).write_text(out)
print(headline)
