#!/usr/bin/env python3
"""Collect real headline audit output; compare source headers, hashes and axiom lists."""
import argparse,csv,difflib,io,json,pathlib,re,subprocess,sys
P=argparse.ArgumentParser();P.add_argument('audit_output');P.add_argument('--partial',action='store_true');a=P.parse_args();sys.argv=['prepare.py','library']
sys.path.insert(0,str(pathlib.Path(__file__).parent))
from prepare import E,table,show,sha,header,write
before=table((E/'HEADLINES-BEFORE.tsv').read_text());manifest={r['module']:r for r in table((E/'MANIFEST.tsv').read_text())};ledger=table((E/'LEDGER.tsv').read_text())
receipts={r['target']:r for r in ledger if r['exit']=='0'}
outputs=pathlib.Path(a.audit_output);rows=[];diffs=[];checks=[]
snapshot=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
for r in before:
 n=r['headline'];module=r['module'];receipt=receipts.get(module);source=manifest[module]['source_path'];revision=receipt['source_revision'] if receipt else snapshot;text=show(revision,source)
 if receipt:assert sha(text)==receipt['source_sha256']==manifest[module]['sha256'],module
 audit='UnifyHeadlineAudit' if 'UnifyHeadlineAudit' in receipts else 'UnifyAudit_'+module.replace('.','_')
 output=outputs/(audit+'.output') if outputs.is_dir() else outputs
 if audit not in receipts or not output.exists():
  assert a.partial,('missing successful audit',module)
  h=header(text,n.split('.')[-1])
  rows.append(dict(environment=r['environment'],module=module,headline=n,file=source,commit=revision,sha256=sha(text),header=h,axioms='',check_output='',audit_run='',constant_closure_size='',rejected_row='unmeasured',status='unmeasured'))
  diffs.append(dict(headline=n,source_sha256_changed=str(r['sha256']!=sha(text)).lower(),header_changed=str(r['header']!=h).lower(),axiom_list_changed='unmeasured',axiom_rendering_changed='unmeasured',diff='',rendering_diff=''))
  continue
 s=output.read_text()
 matches=list(re.finditer(r"(?m)^'"+re.escape(n)+r"'\s+depends on axioms:\s*(\[[^\]]*\])",s));assert len(matches)==1,(n,len(matches))
 match=matches[0];printed=match[1]
 prefix=s[:match.start()];starts=list(re.finditer(r'(?m)^'+re.escape(n)+r'(?=\s|:|\.\{)',prefix));assert starts,n
 check=prefix[starts[-1].start():].strip()
 rejected=re.search(r'NO_REJECTED_ROW\s+'+re.escape(n)+r'\s+(\d+)',s);assert rejected,'rejected-row closure audit missing '+n
 h=header(text,n.split('.')[-1]);row=dict(environment=r['environment'],module=module,headline=n,file=source,commit=revision,sha256=sha(text),header=h,axioms=printed,check_output=check,audit_run=receipts[audit]['run'],constant_closure_size=rejected[1],rejected_row='absent',status='measured')
 rows.append(row)
 def names(x):return [part.strip() for part in x.strip('[]').split(',') if part.strip()]
 changes=[]
 for field,old,new in [('sha256',r['sha256'],row['sha256']),('header',r['header'],h),('axioms',r['axioms'],printed)]:
  different=names(old)!=names(new) if field=='axioms' else old!=new
  if different:changes.append(field+'\n'+''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='BEFORE',tofile='AFTER')))
 diffs.append(dict(headline=n,source_sha256_changed=str(r['sha256']!=row['sha256']).lower(),header_changed=str(r['header']!=h).lower(),axiom_list_changed=str(names(r['axioms'])!=names(printed)).lower(),axiom_rendering_changed=str(r['axioms']!=printed).lower(),diff='\n'.join(changes),rendering_diff='' if r['axioms']==printed else r['axioms']+' -> '+printed))
assert len(rows)==21
write('HEADLINES-AFTER.tsv',rows,list(rows[0]));write('HEADLINE-DIFF.tsv',diffs,list(diffs[0]))
print(json.dumps(dict(headlines=len(rows),measured=sum(r['status']=='measured' for r in rows),statement_headers_changed=sum(r['header_changed']=='true' for r in diffs),source_hashes_changed=sum(r['source_sha256_changed']=='true' for r in diffs),axiom_lists_changed=sum(r['axiom_list_changed']=='true' for r in diffs),raw_axiom_renderings_changed=sum(r['axiom_rendering_changed']=='true' for r in diffs))))
