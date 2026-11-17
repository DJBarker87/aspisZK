from pathlib import Path
import subprocess,re,json,hashlib
R=Path('docs/research/future-version/refine/REKEY-X21-20261117-round5b');L=Path('docs/research/future-version/lean/refine');base=subprocess.check_output(['git','rev-parse','d646580ed85^'],text=True).strip()
binder='    (findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate)\n'
def decls(s):
 return {m[1]:s[m.start():s.index(':=',m.end())] for m in re.finditer(r'^(?:(?:noncomputable|private|protected) )?(?:def|theorem) (\w+)\b',s,re.M)}
out={};diff=[]
for name in subprocess.check_output(['git','diff','--name-only',base,'--',str(L)]).decode().splitlines():
 p=Path(name)
 if p.parent != L:continue
 old=subprocess.check_output(['git','show',base+':'+str(p)]).decode();new=p.read_text()
 if old==new:continue
 a,b=decls(old),decls(new);assert a.keys()==b.keys()
 changes=[]
 for n in a:
  if a[n]==b[n]:continue
  assert b[n].replace(binder,'',1)==a[n],(p,n)
  assert b[n].count(binder)==1
  changes.append(dict(name=n,source_path=str(p),before_line=old[:old.index(a[n])].count('\n')+1,after_line=new[:new.index(b[n])].count('\n')+1,before=a[n],after=b[n],change='STATEMENT CHANGE: added premise: contract of the adopted SdkAddressDerivation row (find/create), forced by R3A\u2019s canonical bump derivation'))
 out[p.name]=dict(old_sha256=hashlib.sha256(old.encode()).hexdigest(),new_sha256=hashlib.sha256(new.encode()).hexdigest(),classification='proof-only re-key repair for the 25693841f3e Pool emission; authorized single-binder STATEMENT CHANGE',declarations=changes,unchanged_declarations=[n for n in a if a[n]==b[n]])
 import difflib
 for c in changes:diff.extend(difflib.unified_diff(c['before'].splitlines(True),c['after'].splitlines(True),fromfile=p.name+':'+c['name']+':before',tofile=p.name+':'+c['name']+':after'))
(R/'SIGNATURES.json').write_text(json.dumps(dict(baseline=base,files=out),indent=2)+'\n');(R/'SIGNATURE-DIFF.patch').write_text(''.join(diff));print('files',len(out),'declarations',sum(len(r['declarations']) for r in out.values()))
