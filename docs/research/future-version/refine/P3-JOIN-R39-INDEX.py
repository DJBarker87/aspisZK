"""Index every Round 39 theorem and generate its imported statement/axiom audit."""
from pathlib import Path
import re,json,hashlib,sys
rec=Path('docs/research/future-version/refine');src=Path('docs/research/future-version/lean/refine');check='--check' in sys.argv
mods=json.loads((rec/'P3-JOIN-R39-MODULES.json').read_text());index=[]
audit=''.join('import '+m+'\n' for m in mods)+'\n/-! Complete Round 39 statement and axiom audit. -/\n'
for m in mods:
 p=src/(m+'.lean');s=p.read_text();ns=re.search(r'^namespace (\S+)',s,re.M)[1];ts=[]
 for hit in re.finditer(r'^theorem (\w+)',s,re.M):
  name=ns+'.'+hit[1];line=s.count('\n',0,hit.start())+1
  # Retain the entire source declaration as well as the exact elaborated #check
  # output in the eventual audit receipt; let-binders in statements contain :=.
  stop=re.search(r'^(?:theorem |def |abbrev |attribute |#print |end )',s[hit.end():],re.M)
  end=hit.end()+stop.start() if stop else len(s)
  ts.append(dict(name=name,file=str(p),line=line,source_declaration=s[hit.start():end].rstrip()))
  audit+='#check @'+name+'\n#print axioms '+name+'\n'
 index.append(dict(module=m,file=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),theorems=ts))
outputs={rec/'P3-JOIN-R39-STATEMENTS.json':json.dumps(index,indent=2)+'\n',src/'AspisPinnedRound39Audit.lean':audit,rec/'P3-JOIN-R39-ALL-MODULES.json':json.dumps(mods+['AspisPinnedRound39Audit'],indent=2)+'\n'}
for p,s in outputs.items():
 if check:assert p.read_text()==s,p
 else:p.write_text(s)
print('Validated' if check else 'Indexed',len(mods),'proof modules;',sum(len(r['theorems']) for r in index),'theorems')
