#!/usr/bin/env python3
"""Inventory the final replay; run --host-inventory on the build host first.

python3 generate-final.py --host-inventory WORKSPACE SYSROOT COLON_SEPARATED_LEAN_PATH > inventory.json
python3 generate-final.py inventory.json REVISION
No compiler is invoked. Package source heads are limited to 120 lines.
"""
import collections, hashlib, json, pathlib, re, subprocess, sys

P = pathlib.Path
receipt = 'docs/research/future-version/refine/RR-FINAL-REPLAY1-RECEIPTS.json'
if sys.argv[1] == '--host-inventory':
    w, sysroot = map(P, sys.argv[2:4])
    dirs = sys.argv[4].split(':')
    objects = {}
    for d in dirs + ['$LEAN_SYSROOT/lib/lean']:
        root = sysroot / 'lib/lean' if d.startswith('$') else w / d
        if not root.is_dir(): raise SystemExit('Missing object directory: ' + d)
        objects[d] = [str(p.relative_to(root))[:-6].replace('/', '.') for p in root.rglob('*.olean')]
    sources = collections.defaultdict(list)
    lean = w / 'x3/aeneas-src/backends/lean'
    roots = [('Aeneas', lean, lean/'Aeneas'), ('Aeneas', lean, lean/'AeneasMeta')]
    for d in dirs:
        if '/.lake/packages/' in d:
            name = d.split('/.lake/packages/')[1].split('/')[0]
            root = w / d.split('/.lake/build/')[0]
            roots.append((name, root, root))
    roots += [('toolchain', sysroot/'src/lean', sysroot/'src/lean'), ('toolchain', sysroot/'src/lean/lake', sysroot/'src/lean/lake/Lake')]
    for name, root, scan in roots:
        for p in scan.rglob('*.lean'):
            rel = p.relative_to(root)
            if any(x.startswith('.') for x in rel.parts): continue
            try: head = ''.join(p.read_text(encoding='utf8').splitlines(keepends=True)[:120])
            except (UnicodeError, OSError): continue
            sources[str(rel)[:-5].replace('/', '.')].append([name, head])
    a = lean/'Aeneas.lean'
    if a.exists(): sources['Aeneas'].append(['Aeneas', a.read_text()])
    plans = {}
    for n in ('p0/rebuild-x20/round6/final-plan.json','p0/rebuild-x20/round7/plan.json','p0/rebuild-x20/round8/plan.json'):
        plans[n] = json.loads((w/n).read_text())
    base = w/'x20/joint/src'
    hashes = {str(p.relative_to(base)): hashlib.sha256(p.read_bytes()).hexdigest() for p in base.rglob('*.lean')}
    print(json.dumps(dict(objects=objects, sources=sources, plans=plans, base=hashes)))
    sys.exit()
import argparse
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('inventory')
parser.add_argument('revision')
parser.add_argument('--output', default='docs/research/future-version/refine/manifest-soundness/x20-rr-ksc-final-resolution.json')
parser.add_argument('--environment', default='x20-rr-ksc-final')
parser.add_argument('--canonical-manifest')
parser.add_argument('--inventory-path-order', action='store_true')
parser.add_argument('--check', action='store_true', help='Recompute and compare without writing the selected output')
args = parser.parse_args()
inv = json.load(open(args.inventory)); rev = subprocess.check_output(['git', 'rev-parse', args.revision], text=True).strip()
canonical = {r['module']: r for r in json.load(open(args.canonical_manifest))['modules']} if args.canonical_manifest else {}
paths = subprocess.check_output(['git','ls-tree','-r','--name-only',rev], text=True).splitlines()
idx = collections.defaultdict(list)
for p in paths:
    if p.endswith('.lean'): idx[p.rsplit('/',1)[-1][:-5]].append(p)
proc = subprocess.Popen(['git','cat-file','--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
cache = {}
def content(path):
    if path in cache: return cache[path]
    proc.stdin.write((rev+':'+path+'\n').encode()); proc.stdin.flush()
    h=proc.stdout.readline().split()
    if len(h)<3 or h[1]!=b'blob': cache[path]=None; return None
    data=proc.stdout.read(int(h[2])); proc.stdout.read(1); cache[path]=data; return data

def imports(data):
    result=[]; level=0
    for line in data.decode('utf8',errors='replace').splitlines():
        clean=''; i=0
        while i<len(line):
            pair=line[i:i+2]
            if pair=='/-': level+=1; i+=2; continue
            if pair=='-/' and level: level-=1; i+=2; continue
            if level: i+=1; continue
            if pair=='--': break
            clean+=line[i]; i+=1
        st=clean.strip()
        if not st: continue
        if st in ('module','prelude') or st.startswith('set_option '): continue
        match=re.match(r'(?:(?:public|private|meta)\s+)*import\s+(.+)',st)
        if match:
            result.extend(x for x in re.findall(r'[\w\u0080-\uffff]+(?:\.[\w\u0080-\uffff]+)*',match.group(1)) if x!='all'); continue
        break
    return result

def candidates(m):
    suffix=m.replace('.','/')+'.lean'
    return sorted(p for p in idx[m.split('.')[-1]] if p==suffix or p.endswith('/'+suffix))

dirs=list(inv['objects']) if args.inventory_path_order else json.load(open(receipt))['LEAN_PATH']+['$LEAN_SYSROOT/lib/lean']
objs={d:set(inv['objects'][d]) for d in dirs}
mappings={}
for d,p in [('p0/rebuild-x20/round6/bound/out','p0/rebuild-x20/round6/final-plan.json'),('p0/rebuild-x20/round7/bound/out','p0/rebuild-x20/round7/plan.json'),('p0/rebuild-x20/round8/out','p0/rebuild-x20/round8/plan.json')]:
    plan=inv['plans'][p]; mappings[d]={v['module']:v for k,v in plan.get('nodes',{}).items() if k.startswith('bound:')}; mappings[d].update({v['module']:v for v in plan.get('modules',[])})
ref='docs/research/future-version/lean/refine/'
queue=collections.deque(['AspisRRKSC5Final']); seen=set(); entries=[]
while queue:
    m=queue.popleft()
    if m in seen: continue
    seen.add(m); d=next((d for d in dirs if m in objs[d]),None); cand=candidates(m); flags=[]; source=None; expected=None; data=None; sha=None; commit=None
    pkg=d=='$LEAN_SYSROOT/lib/lean' or (d and ('/.lake/packages/' in d or d=='x20/aeneas-objs'))
    if pkg:
        flags.append('package'); name='toolchain' if d.startswith('$') else ('Aeneas' if d=='x20/aeneas-objs' else d.split('/.lake/packages/')[1].split('/')[0])
        data=next((h.encode() for n,h in inv['sources'].get(m,[]) if n==name),None)
        if data is None: flags.append('package-source-unavailable')
    elif d in mappings:
        plan=mappings[d].get(m)
        if plan: source=plan.get('path'); expected=plan.get('source_sha256')
    elif d in ('p0/rr-final/objs-x20','p0/rr/objs-x20'):
        source=ref+m.replace('.','/')+'.lean'
    elif d=='x20/joint/out':
        expected=inv['base'].get(m.replace('.','/')+'.lean')
        source=next((p for p in cand if content(p) is not None and hashlib.sha256(content(p)).hexdigest()==expected),None)
    elif d is None:
        flags.append('no-object (compiled without -o)'); preferred=ref+m.replace('.','/')+'.lean'; source=preferred if preferred in cand else (cand[0] if len(cand)==1 else None)
    if not pkg:
        known = canonical.get(m, {})
        if known.get('canonical_source_path'):
            source = known['canonical_source_path']
            if d not in mappings and d not in ('p0/rr-final/objs-x20', 'p0/rr/objs-x20', 'x20/joint/out'):
                expected = None
                flags = [f for f in flags if f != 'no-plan-entry']
                flags.append('source-fingerprint-only; coherent-rebuild-owed')
        if source:
            commit=rev; data=content(source)
            if data is None: flags.append('not-on-origin')
            else:
                sha=hashlib.sha256(data).hexdigest()
                if expected and expected!=sha: flags.append('sha-mismatch')
        elif d: flags.append('no-plan-entry')
    fallback=ref+m.replace('.','/')+'.lean'
    closure=data or (content(fallback) if fallback in cand else content(cand[0]) if len(cand)==1 else None)
    if closure: queue.extend(imports(closure))
    entries.append(dict(module=m,resolved_object_dir=('W/'+d if d and not d.startswith('$') else d),canonical_source_path=source,commit=commit,sha256=sha,flags=flags,plan_source_sha256=expected,duplicate_copies_rejected=[p for p in cand if p!=source] if len(cand)>1 else []))
entries.sort(key=lambda e:e['module'])
out=dict(environment=args.environment,roots=['AspisRRKSC5Final'],lean_path=['W/'+d if not d.startswith('$') else d for d in dirs],commit=rev,modules=entries)
encoded = json.dumps(out,indent=2,ensure_ascii=False)+'\n'
if args.check:
    if P(args.output).read_text() != encoded: raise SystemExit('Manifest differs from recomputed inventory')
else:
    P(args.output).write_text(encoded)
print(len(entries),dict(collections.Counter(f for e in entries for f in e['flags'])))
proc.stdin.close(); proc.wait()
