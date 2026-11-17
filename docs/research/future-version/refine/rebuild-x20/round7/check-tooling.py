from pathlib import Path
import json,re,importlib.util
r=Path('docs/research/future-version/refine/rebuild-x20/round7');s=importlib.util.spec_from_file_location('a',r.parent/'tools/check_import_resolution.py');a=importlib.util.module_from_spec(s);s.loader.exec_module(a)
t=a.Tree('origin/future-version');mods={};tooling=['AspisRefineEnv','BindImpactAudit','P0EnvAudit','AspisR33ConstantWalk']
def strip_comments(s):
 s=re.sub(r'"(?:[^"\\]|\\.)*"',lambda m:' '+ '\n'*m[0].count('\n'),s);out=[];depth=0;i=0
 while i<len(s):
  if s[i:i+2]=='/-':depth+=1;i+=2
  elif depth and s[i:i+2]=='-/':depth-=1;i+=2
  elif not depth and s[i:i+2]=='--':
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:
   out.append(s[i] if not depth else '\n' if s[i]=='\n' else ' ');i+=1
 return ''.join(out)
for p in t.paths:
 if p.endswith('.lean'):
  b=t.read(p);code=strip_comments(b.decode());imps=[]
  for m in re.finditer(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)',code,re.M):imps+=m[1].split()
  mods[p]=(b,imps,code)
out=[]
for m in tooling:
 plan=json.loads((r/'source-plan.json').read_text());node=plan['nodes'].get('bound:'+m,plan['nodes'].get('unbound:'+m));p=node['path'];b,imports,code=mods[p];assert a.sha(b)==node['source_sha256'];txt=b.decode();decls=re.findall(r'\b(?:theorem|lemma)\b',code);importers=[p for p,(_,imps,_) in mods.items() if m in imps];assert not decls and not importers,(m,decls,importers)
 out.append(dict(module=m,path=p,source_sha256=a.sha(b),importers=importers,theorem_or_lemma_tokens_outside_comments_strings=decls,raw_line_start_theorem_prefix_matches=[dict(line=i,text=l) for i,l in enumerate(txt.splitlines(),1) if re.search(r'^\s*theorem',l)],elaboration_io_lines=[dict(line=i,text=l) for i,l in enumerate(txt.splitlines(),1) if '#eval' in l or 'run_cmd' in l or 'IO.FS.' in l or '/home/' in l],disposition='TOOLING; excluded from release replay and axiom gate'))
(r/'tooling-dispositions.json').write_text(json.dumps(dict(upstream=t.revision,scope='Every committed .lean file on future-version',scanned_files=len(mods),modules=out),indent=2)+'\n');print([(x['module'],x['source_sha256']) for x in out]);t.close()
