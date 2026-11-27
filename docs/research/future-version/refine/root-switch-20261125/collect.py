#!/usr/bin/env python3
"""Classify sanitized host results and compare five printed statements without normalization.
Arguments: experiment directory, downloaded sanitized RESULTS.json.
"""
from pathlib import Path
import collections,csv,json,re,subprocess,sys
E=Path(sys.argv[1]);O=Path(__file__).parent;results=json.loads(Path(sys.argv[2]).read_text());(O/'COMPILE-RESULTS.json').write_text(json.dumps(results,indent=2,ensure_ascii=False)+'\n')
rows=[];handbacks=[]
last={r['module']:r for r in results['attempts']}
for r in results['attempts']:
    if r['class']=='ENV-OTHER' and last[r['module']]['class']!='COMPILED':
        error=next((l for l in (r['stdout']+'\n'+r['stderr']).splitlines() if 'error' in l),'')
        rows.append({'module':r['module'],'path':r['source_path'],'class':'ENV-OTHER','error':error,'attempt':r['attempt']})
    if r['class']=='HAND-BACK' and r.get('superseded_by_source_fix'):
        continue
    if r['class']=='HAND-BACK':
        names=re.findall(r"'([^']+)' depends on axioms: \[[^\]]*sorryAx[^\]]*\]",r['stdout'])
        assert names,(r['module'],r['stdout'])
        text=subprocess.check_output(['git','show','HEAD:'+r['source_path']],text=True)
        for full in names:
            name=full.rsplit('.',1)[-1];m=re.search(r'^(?:theorem|lemma|def)\s+'+re.escape(name)+r'\b',text,re.M);assert m
            end=text.index(' := by',m.start());statement=text[m.start():end]
            handbacks.append({'module':r['module'],'declaration':name,'statement':statement,'tried':'One focused compile of the unchanged branch source; no proof edit or new proof idea attempted. Repair would require a statement change outside the recorded changes or a new proof idea. Source left out of the change.','exact_failure':r['stdout'],'attempt':r['attempt']})
with (O/'UNRESOLVED-OWNER.tsv').open('w') as f:
    w=csv.DictWriter(f,fieldnames=['module','path','class','error','attempt'],delimiter='\t');w.writeheader();w.writerows(rows)
(O/'HAND-BACKS.json').write_text(json.dumps(handbacks,ensure_ascii=False,indent=2)+'\n')
final=next((r for r in results['attempts'] if r['module']=='AspisRRKSC5Final'),None)
if final:
    assert final['exit']==0
    audit=json.loads((E/'E-FINAL-AUDIT.json').read_text());names=list(audit['landed_checks']);text=final['stdout'];checks={}
    for i,n in enumerate(names):
        match=re.search(r'^AspisRR\.RoundKSC5\.'+re.escape(n)+r'\b',text,re.M);assert match,n;start=match.start()
        end=re.search(r'^AspisRR\.RoundKSC5\.'+re.escape(names[i+1])+r'\b',text[start:],re.M).start()+start if i+1<len(names) else text.index("'AspisRR.RoundKSC5.",start)
        checks[n]=text[start:end]
    comparisons={n:checks[n]==audit['landed_checks'][n] for n in names};axioms=final['axioms'][-5:]
    comparison={'attempt':final['attempt'],'revision':final['revision'],'sha256':final['sha256'],'exit':final['exit'],'character_for_character':comparisons,'checks':checks,'landed_checks':audit['landed_checks'],'axioms':axioms,'axioms_equal':axioms==audit['axioms']}
    (O/'FINAL-COMPARISON.json').write_text(json.dumps(comparison,ensure_ascii=False,indent=2)+'\n');assert all(comparisons.values()) and comparison['axioms_equal']
(O/'COMPILE-SUMMARY.json').write_text(json.dumps({'invocations':len(results['attempts']),'unique_modules':len(last),'invocation_classes':dict(collections.Counter(r['class'] for r in results['attempts'])),'final_classes':dict(collections.Counter(r['class'] for r in last.values())),'source_revisions':sorted({r['revision'] for r in results['attempts']}),'final_failures':sorted(n for n,r in last.items() if r['exit']!=0)},indent=2)+'\n')
print('attempts',len(results['attempts']),dict(collections.Counter(r['class'] for r in results['attempts'])),'handbacks',[(r['module'],r['declaration']) for r in handbacks])
