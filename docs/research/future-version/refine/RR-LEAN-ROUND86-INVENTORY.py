#!/usr/bin/env python3
"""Render the exact compiled RootsBuilt dependency census and consumer decisions."""
from pathlib import Path
import json,re,hashlib
OUT=Path(__file__).resolve().parent
SRC=OUT.parent/'lean/refine'
doc=json.loads((OUT/'RR-LEAN-ROUND86-COMPILES.json').read_text())
receipt=next(e for e in doc['attempts'] if e['attempt']=='rr-r86-census-2')
log=receipt['receipts']['stdout.log']
paths=re.findall(r'^CONSUMER (\S+) \| (.*)$',log,re.M)
assert len(paths)==21 and 'CENSUS theorems=589 consumers=21' in log
rechecks={
'Round67.observer_code_wellformed':'observer_code_wellformed_corrected',
'Round68.honest_satisfier':'empty_h3_corrected',
'Round76.old_honest_allows':'old_honest_allows_corrected',
'Round77.chained_satisfier':'chained_satisfier_corrected',
'Round77.queried_or_collision':'queried_or_collision_corrected',
'Round77.unprefixed_violator':'unprefixed_violator_corrected',
'Round80.honest_predicate_does_not_supply_independence':'independence_diagnostic_corrected',
'Round81.opening_honest':'opening_honest_corrected',
'Round82.classification_alone_insufficient':'classification_alone_insufficient_corrected',
'Round82.ghost_not_h4':'ghost_not_h4_corrected',
'Round83.prefix_h4':'prefix_h4_corrected',
'Round84.first_leaf_own_tree':'first_leaf_own_tree_corrected',
'Round84.nonempty_satisfier':'nonempty_satisfier_corrected',
'Round84.opening_violator':'opening_violator_corrected',
'Round84.retained_h4':'retained_h4_corrected'}
lookup={}
for p in SRC.glob('AspisRR*.lean'):
    text=p.read_text()
    ns=re.search(r'^namespace (AspisRR\.Round\d+)\b',text,re.M)
    if not ns:continue
    for match in re.finditer(r'^theorem (\w+)',text,re.M):
        lookup[ns[1]+'.'+match[1]]=(p,text[:match.start()].count('\n')+1,text[match.start():])
rows=[]
md=['# Round 86 exhaustive consumer re-check','',
'Compiled declaration census: `rr-r86-census-2`, 589 theorem constants in namespaces Round62–Round85; 21 have a transitive definition/type/proof dependency on `Round54.RootsBuilt`. All round62–85 source modules are explicitly imported. The traversal follows authored RR declarations and private RR helpers; older PVSim/Mathlib/emission modules cannot reference the later Round54 declaration. No private theorem declarations occur in those accepted sources. Generated theorem constants were included in the scan.','',
'“Re-proved” below means the corrected H2′/H3′/H4′/classified statement, not the old premise supplied by a caller. Concrete old positive guards transport forwards by the compiled old-to-new lemmas. Negative results were proved directly from retained clauses. The first-leaf recheck is stronger: it omits the unnecessary firstness antecedent. No old-to-new implication is used backwards. Old toy guards are retained as diagnostics; none counts as the joint real-source-call satisfier required for round87.','',
'“Needs rework” means the theorem has NOT been re-established after replacing the premise. It does not mean its corrected statement has been refuted. The shared missing step is owning-build coverage for an arbitrary root from the unchanged all-query observer. The correction supplies only completed-root coverage.','',
'| Accepted theorem / source | Corrected status / evidence |','| --- | --- |']
for full,path in paths:
    short=full.removeprefix('AspisRR.')
    p,line,text=lookup[full]
    text=re.split(r'\n(?:theorem|def|#print axioms|end) ',text,maxsplit=1)[0]
    if ':= by' in text: statement=text[:text.index(':= by')].rstrip()
    else: statement=text[:text.index(':=')].rstrip()
    replacement=rechecks.get(short)
    row=dict(theorem=full,source=str(p),line=line,statement=statement,dependency_path=path,
             status='re-proved' if replacement else 'needs rework')
    if replacement:
        rp,rl,_=lookup['AspisRR.Round86.'+replacement]
        row['replacement']=dict(theorem='AspisRR.Round86.'+replacement,source=str(rp),line=rl)
        evidence=f'Re-proved: `{replacement}`, {rp.name}:{rl}.'
    else:
        evidence='Needs rework: arbitrary drawn-answer → owning completed build is no longer available; dependent accepted-root alignment/association chain must be reconstructed.'
    md.append(f'| `{short}` / {p.name}:{line} | {evidence} |')
    rows.append(row)
assert sum(r['status']=='needs rework' for r in rows)==6
md += ['', '## Complete old consumer statements and dependency paths','']
for row in rows:
    md += ['### '+row['theorem'],'',f"{row['source']}:{row['line']}",'',
           '```lean',row['statement'],'```','',
           'Dependency: `'+row['dependency_path']+'`.','']
(OUT/'RR-LEAN-ROUND86-CONSUMERS.json').write_text(json.dumps(dict(census_attempt=receipt['attempt'],
 census_source_sha256=receipt['source_sha256'],scanned_theorem_constants=589,consumers=rows),indent=2)+'\n')
(OUT/'RR-LEAN-ROUND86-CONSUMERS.md').write_text('\n'.join(md)+'\n')
# Full new statements and every binder, independently addressable by file:line.
claims=[]
for p in sorted(SRC.glob('AspisRR86*.lean')):
    source=p.read_text()
    for m in re.finditer(r'^theorem (\w+)',source,re.M):
        rest=source[m.start():]
        rest=re.split(r'\n(?:theorem|def|#print axioms|end) ',rest,maxsplit=1)[0]
        if ':= by' in rest: header=rest[:rest.index(':= by')]
        else:header=rest[:rest.index(':=')]
        claims.append(dict(theorem='AspisRR.Round86.'+m[1],file=str(p),line=source[:m.start()].count('\n')+1,
            full_statement=header.rstrip(),classification='authored-model theorem; not emitted/source refinement',
            limit='No joint source-call satisfiability, pin conformance, accepted-root closure or security endpoint established.'))
assert len(claims)==43
(OUT/'RR-LEAN-ROUND86-CLAIMS.json').write_text(json.dumps(claims,indent=2)+'\n')
print('21 consumers: 15 re-proved; 6 need rework. 43 full new statements indexed.')
