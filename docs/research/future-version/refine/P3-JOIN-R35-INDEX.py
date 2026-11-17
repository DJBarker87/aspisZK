"""Index exact source statements and generate the imported kernel audit."""
from pathlib import Path
import json,re,subprocess,sys
root=Path('docs/research/future-version')
files=[Path(p) for p in subprocess.check_output(['git','ls-files','--others','--exclude-standard',str(root/'lean/refine')]).decode().splitlines() if p.endswith('.lean') and 'Round35Audit' not in p]
# After committing, use the frozen module list rather than classifying by name.
if not files:
 files=[root/'lean/refine'/(n+'.lean') for n in json.loads((root/'refine/P3-JOIN-R35-MODULES.json').read_text()) if n!='AspisPinnedRound35Audit']
entries=[]
for p in sorted(files):
 text=p.read_text();ns=re.search(r'^namespace (\S+)',text,re.M)
 if not ns:continue
 for m in re.finditer(r'^theorem (\w+)([\s\S]*?) :=',text,re.M):
  statement=m[0][:-3]
  if '\n    let ' in statement or re.search(r'\n    let .*$',text[m.start():m.end()],re.M):
   stop=text.index(' := by',m.start())
   statement=text[m.start():stop]
  entries.append(dict(name=ns[1]+'.'+m[1],file=str(p),line=text[:m.start()].count('\n')+1,source_statement=statement,ambient_variables=re.findall(r'^variable.*',text,re.M)))
s=''.join('import '+p.stem+'\n' for p in sorted(files))+'\n/-! Exact imported Round 35 statements and axioms; no verifier is evaluated. -/\n'
for n in ['AspisRefine.Pinned.RecordedAgreement','AspisRefine.Pinned.pinnedInput','AspisRefine.Pinned.recordedQueryProgram','AspisRefine.Pinned.pinnedParsed','AspisRefine.Pinned.queryNumbers','AspisRefine.Pinned.pinnedQueries']:
 s+='#print '+n+'\n'
for e in entries:s+='#check @'+e['name']+'\n#print axioms '+e['name']+'\n'
outputs={root/'lean/refine/AspisPinnedRound35Audit.lean':s,root/'refine/P3-JOIN-R35-STATEMENTS.json':json.dumps(entries,indent=2)+'\n',root/'refine/P3-JOIN-R35-MODULES.json':json.dumps(sorted([p.stem for p in files]+['AspisPinnedRound35Audit']),indent=2)+'\n'}
for p,t in outputs.items():
 if '--check' in sys.argv:assert p.read_text()==t,str(p)
 else:p.write_text(t)
print(len(files),'modules;',len(entries),'theorem statements')
