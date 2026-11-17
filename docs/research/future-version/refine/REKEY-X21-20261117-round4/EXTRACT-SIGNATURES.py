from pathlib import Path
import subprocess,json,hashlib,re
R=Path('docs/research/future-version/refine/REKEY-X21-20261117-round4');L=Path('docs/research/future-version/lean/refine')
def sha(b):return hashlib.sha256(b).hexdigest()
def extract(b):
 s=b.decode();return [{'name':m[2],'signature':s[m.start():s.index(':=',m.end())],'line':s[:m.start()].count('\n')+1} for m in re.finditer(r'^(def|theorem) (\w+)',s,re.M)]
result={}
for n in ['AspisPaymentCommonAgreement','AspisPaymentPublicAgreement']:
 p=L/(n+'.lean');old=subprocess.check_output(['git','show','9d89456a34e61ab35750a46e7ab6a578ae69f6dd:'+str(p)]);new=p.read_bytes();a,b=extract(old),extract(new)
 assert [(x['name'],x['signature']) for x in a]==[(x['name'],x['signature']) for x in b]
 result[n]=dict(method='UTF-8 top-level declaration keyword through byte before :=, including every binder and result',before=a,after=b,byte_identical=True,old_sha256=sha(old),new_sha256=sha(new))
(R/'SIGNATURES.json').write_text(json.dumps(result,indent=2)+'\n')
print({k:{f:v[f] for f in ['byte_identical','old_sha256','new_sha256']} for k,v in result.items()})
