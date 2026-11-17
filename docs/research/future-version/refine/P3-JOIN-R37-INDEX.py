"""Statement/source index and complete imported axiom audit for Round 37."""
from pathlib import Path
import subprocess,re,json,hashlib,sys
out=Path('docs/research/future-version/lean/refine');rec=Path('docs/research/future-version/refine');check='--check' in sys.argv
names=subprocess.check_output(['git','diff','4bcdf9304b816379ea9de127086a25aef47c7936','HEAD','--name-only'],text=True).splitlines()
files=sorted(Path(n) for n in names if n.endswith('.lean') and Path(n).stem.startswith('AspisPinned') and Path(n).stem!='AspisPinnedRound37Audit')
rows=[];mods=[]
for f in files:
 s=f.read_text();ns=re.search(r'^namespace (\S+)',s,re.M)[1];theorems=[];mods.append(f.stem)
 for m in re.finditer(r'^theorem\s+(\w+)\b',s,re.M):
  end=s.index(':=',m.end());theorems.append(dict(name=ns+'.'+m[1],file=str(f),line=s.count('\n',0,m.start())+1,statement=s[m.start():end].strip(),scope='Model/local certificate; no emitted-source refinement or ModelAccepts claim'))
 rows.append(dict(module=f.stem,file=str(f),sha256=hashlib.sha256(f.read_bytes()).hexdigest(),theorems=theorems))
audit=''.join('import '+m+'\n' for m in mods)+'\n/-! Complete statement and axiom audit of Round 37 declarations. -/\n'
for row in rows:
 for t in row['theorems']:audit+='#check @'+t['name']+'\n#print axioms '+t['name']+'\n'
def emit(p,s):
 if check:assert p.read_text()==s,str(p)
 else:p.write_text(s)
emit(out/'AspisPinnedRound37Audit.lean',audit)
emit(rec/'P3-JOIN-R37-STATEMENTS.json',json.dumps(rows,indent=2)+'\n')
emit(rec/'P3-JOIN-R37-ALL-MODULES.json',json.dumps(mods+['AspisPinnedRound37Audit'],indent=2)+'\n')
print(len(rows),'source modules;',sum(len(r['theorems']) for r in rows),'complete theorem statements')
