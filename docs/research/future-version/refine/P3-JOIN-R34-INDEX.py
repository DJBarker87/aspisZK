"""Generate/check the imported statement and axioms audit; no Lean evaluation."""
from pathlib import Path
import re,json,sys
root=Path('docs/research/future-version')
entries=[]
for p in sorted((root/'lean/refine').glob('AspisPinned*.lean')):
    if p.stem=='AspisPinnedRound34Audit':continue
    text=p.read_text();ns=re.search(r'^namespace (\S+)',text,re.M).group(1)
    for m in re.finditer(r'^theorem (\w+)([\s\S]*?) :=',text,re.M):
        entries.append(dict(name=ns+'.'+m[1],file=str(p),line=text[:m.start()].count('\n')+1,
            source_statement=m[0][:-3],ambient_variables=re.findall(r'^variable.*',text,re.M)))
s='import AspisPinnedFirstRow\nimport AspisPinnedMergedTreeSlice\n\n/-! Imported exact statement and axiom audit of all Round 34 declarations. -/\n'
for n in ['AspisRefine.PinnedProgramAgreement.Agrees','AspisRefine.Pinned.RecordedAgreement',
          'AspisRefine.Pinned.pinnedInput','AspisRefine.Pinned.mergedTreeSlice',
          'AspisRefine.PinnedCertificates.ascend']:
    s+='#print '+n+'\n'
for e in entries:s+='#check @'+e['name']+'\n#print axioms '+e['name']+'\n'
outputs={root/'lean/refine/AspisPinnedRound34Audit.lean':s,
         root/'refine/P3-JOIN-R34-STATEMENTS.json':json.dumps(entries,indent=2)+'\n'}
for p,text in outputs.items():
    if '--check' in sys.argv:assert p.read_text()==text,str(p)+' differs'
    else:p.write_text(text)
print(len(entries),'theorem statements indexed')
