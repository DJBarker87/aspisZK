#!/usr/bin/env python3
"""Record measured output or explicitly unavailable certificate headlines."""
import argparse,csv,difflib,hashlib,pathlib,re,subprocess,sys
p=argparse.ArgumentParser();p.add_argument('--outputs');a=p.parse_args();e=pathlib.Path('evidence/unify-20261125')
sys.path.insert(0,str(e/'tools'));sys.argv=['prepare.py','library'];from prepare import header
table=lambda f:list(csv.DictReader((e/f).open(),delimiter='\t'))
before=table('HEADLINES-BEFORE-cert.tsv');manifest={r['module']:r for r in table('MANIFEST-cert.tsv')};ledger=table('LEDGER-cert.tsv');accepted={r['target']:r for r in ledger if r['exit']=='0'}
snapshot=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip();rows=[];diffs=[]
def names(s):return [x.strip() for x in s.strip('[]').split(',') if x.strip()]
for r in before:
 n=r['headline'];m=r['module'];q=manifest[m];b=subprocess.check_output(['git','show',snapshot+':'+q['source_path']]);assert hashlib.sha256(b).hexdigest()==q['sha256'];h=header(b.decode(),n.split('.')[-1]);audit='UnifyCertificateAudit' if 'UnifyCertificateAudit' in accepted else 'UnifyCertAudit_'+r['audit_root'];receipt=accepted.get(audit)
 measured=receipt is not None
 printed='';check='';run='';status='unmeasured: disk guard or dependency unavailable'
 if measured:
  assert a.outputs,'successful audit requires its actual output';s=(pathlib.Path(a.outputs)/(audit+'.output')).read_text();matches=list(re.finditer(r"(?m)^'"+re.escape(n)+r"'\s+depends on axioms:\s*(\[[^\]]*\])",s));assert len(matches)==1,(n,len(matches));match=matches[0];printed=match[1]
  starts=list(re.finditer(r'(?m)^'+re.escape(n)+r'(?=\s|:|\.\{)',s[:match.start()]));assert starts;check=s[starts[-1].start():match.start()].strip();run=receipt['run'];status='measured'
 row=dict(environment='certificate',module=m,headline=n,file=q['source_path'],commit=snapshot,sha256=q['sha256'],header=h,axioms=printed,check_output=check,audit_root=r['audit_root'],audit_run=run,status=status);rows.append(row)
 changes=[]
 if h!=r['header']:changes.append('header\n'+''.join(difflib.unified_diff(r['header'].splitlines(True),h.splitlines(True),fromfile='BEFORE',tofile='AFTER')))
 if measured and names(r['axioms'])!=names(printed):changes.append('axioms\n'+r['axioms']+' -> '+printed)
 if measured and names(r['axioms'])==names(printed) and r['axioms']!=printed:changes.append('axiom rendering only (names and order unchanged)\n'+r['axioms']+' -> '+printed)
 diffs.append(dict(headline=n,source_sha256_changed=str(r['sha256']!=q['sha256']).lower(),header_changed=str(r['header']!=h).lower(),axiom_list_changed=str(names(r['axioms'])!=names(printed)).lower() if measured else 'UNMEASURED',axiom_rendering_changed=str(r['axioms']!=printed).lower() if measured else 'UNMEASURED',diff='\n'.join(changes),status=status))
for name,data in [('HEADLINES-AFTER-cert.tsv',rows),('HEADLINE-DIFF-cert.tsv',diffs)]:
 with (e/name).open('w') as f:
  w=csv.DictWriter(f,list(data[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(data)
print('headlines',len(rows),'measured',sum(r['status']=='measured' for r in rows),'source-header changes',sum(r['header_changed']=='true' for r in diffs),'axiom-list changes',sum(r['axiom_list_changed']=='true' for r in diffs),'unmeasured',sum(r['axiom_list_changed']=='UNMEASURED' for r in diffs))
