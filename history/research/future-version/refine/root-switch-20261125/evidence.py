#!/usr/bin/env python3
"""Audit branch bytes and imports against preserved accepted measurements; no compilation.
Run from the repository root with the experiment directory as the only argument.
"""
import collections,csv,hashlib,json,pathlib,re,subprocess,sys
E=pathlib.Path(sys.argv[1]);O=pathlib.Path(__file__).parent

def sha(b):return hashlib.sha256(b).hexdigest()
def imports(b):
    text=b.decode();out=[];depth=0;i=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2;continue
        if depth and text.startswith('-/',i):depth-=1;i+=2;continue
        if depth:
            if text[i]=='\n':out.append('\n')
            i+=1;continue
        if text.startswith('--',i):
            end=text.find('\n',i);i=len(text) if end<0 else end;continue
        out.append(text[i]);i+=1
    return [n for line in ''.join(out).splitlines() for m in [re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+?)\s*$',line)] if m for n in m[1].split()]
proc=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def blob(path):
    proc.stdin.write(('HEAD:'+path+'\n').encode());proc.stdin.flush();h=proc.stdout.readline().split()
    if len(h)!=3:return None
    b=proc.stdout.read(int(h[2]));proc.stdout.read(1);return b
manifest=json.loads(pathlib.Path('docs/research/future-version/refine/manifest-soundness/x20-rr-ksc-final-resolution.json').read_text())
mapping=json.loads((E/'D-sources.json').read_text())
for r in csv.DictReader((E/'G-PARTITION.tsv').open(),delimiter='\t'):mapping[r['module']]=r['path']
for r in manifest['modules']:
    if r.get('canonical_source_path'):mapping[r['module']]=r['canonical_source_path']
rows=[];changed=set();graphs={};plans={}
for label,planfile,evidencefile in [('S1','E-plan.json','E-final-evidence.json'),('S2','E-S2-plan.json','F-S2-final-evidence.json'),('S3','E-S3-plan.json','F-S3-final-evidence.json')]:
    plans[label]={r['module']:r for r in json.loads((E/planfile).read_text())};evidence=json.loads((E/evidencefile).read_text())['done'];graphs[label]={}
    for n,r in sorted(plans[label].items()):
        accepted=evidence.get(n,{});expected=accepted.get('sha256') or r.get('sha256');path=mapping.get(n,r['source']);branch=blob(path)
        candidates=[E/('E-'+label+'-scratch')/(n+'.lean'),E/'scratch-src'/(n+'.lean'),E/('E-'+label+'-input')/(n.replace('.','/')+'.lean'),E/'s1-input'/(n.replace('.','/')+'.lean'),E/'d-input'/(n.replace('.','/')+'.lean')]
        scratch=next((f.read_bytes() for f in candidates if f.exists() and sha(f.read_bytes())==expected),None)
        assert scratch is not None,(label,n,expected)
        same=branch is not None and sha(branch)==expected;imps=branch is not None and imports(branch)==imports(scratch)
        graphs[label][n]=imports(scratch)
        if not same or not imps:changed.add(n)
        rows.append({'module':n,'branch sha256':sha(branch) if branch else 'MISSING','scratch sha256':expected,'equal':'yes' if same else 'no','accepted attempt id':accepted.get('original_receipt') or accepted.get('attempt',''),'set':label,'imports equal':'yes' if imps else 'no','accepted status':accepted.get('status','unattempted'),'path':path})
# Compare effective transitive source/import fingerprints, propagating every changed source.
closure_changed=set(changed)
while True:
    extra={n for g in graphs.values() for n,ds in g.items() if any(d in closure_changed for d in ds)}-closure_changed
    if not extra:break
    closure_changed.update(extra)
for r in rows:r['closure equal']='no' if r['module'] in closure_changed else 'yes'
with (O/'EVIDENCE.tsv').open('w') as f:
    w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t');w.writeheader();w.writerows(rows)
# Save complete branch mapping and graph for the focused walk, including the fresh reverse cone.
branchgraph={};branchsha={}
for n,path in mapping.items():
    b=blob(path)
    if b is not None:branchgraph[n]=imports(b);branchsha[n]=sha(b)
rev=collections.defaultdict(set)
for n,ds in branchgraph.items():
    for d in ds:rev[d].add(n)
starts={r['module'] for r in csv.DictReader((O/'CHANGES.tsv').open(),delimiter='\t')};cone=set();todo=list(starts)
while todo:
    n=todo.pop()
    if n in cone:continue
    cone.add(n);todo+=list(rev[n])
part={r['module']:r for r in csv.DictReader((E/'G-PARTITION.tsv').open(),delimiter='\t')};measured=set().union(*plans.values())
new=cone-measured; unverified={r['module'] for r in rows if r['accepted status']!='compiled'}; targets=(closure_changed|new|unverified)&branchgraph.keys()
targets={n for n in targets if part.get(n,{}).get('owner') not in ['fund','privacy','soundness (inferred)']}
summary={'rows':len(rows),'equal':sum(r['equal']=='yes' for r in rows),'not_equal':sum(r['equal']=='no' for r in rows),'imports_not_equal':sum(r['imports equal']=='no' for r in rows),'closure_changed':sorted(closure_changed),'reverse_cone':len(cone),'focused_targets':sorted(targets),'new_since_partition':sorted(cone-part.keys()),'revision':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()}
(O/'EVIDENCE-SUMMARY.json').write_text(json.dumps(summary,indent=2)+'\n')
(O/'FOCUSED-PLAN.json').write_text(json.dumps({'mapping':mapping,'graph':branchgraph,'sha256':branchsha,'targets':sorted(targets)},indent=2)+'\n')
proc.stdin.close();proc.wait();print({k:v for k,v in summary.items() if k not in ['focused_targets','closure_changed']});print('targets',len(targets),'closure changed',len(closure_changed));print('changed',sorted(changed))
