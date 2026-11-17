#!/usr/bin/env python3
"""Status: target not yet established. Tool record, nothing proved.
Fail-closed packaging of the pinned raw templates; no edits to principal modules.
Usage: package.py W OUT ; OUT must not exist. Run dump.sh freshly first.
"""
import copy,csv,hashlib,json,pathlib,re,shutil,sys
PROGS={'verifier':'AspisX1','pool':'AspisX2'}
PIN='3df10bfced17a0b4a4ef65c638c03291e0d46cc5'
HASHES={('verifier','Funs'):'7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3',('verifier','Types'):'83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40',('pool','Funs'):'610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc',('pool','Types'):'1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8'}
TRUST={'verifier':'0c712150618d55ab2944672f4b28da3771655585dd1cf754015cd7a5bdd1a6d3','pool':'449a328fb9a21fd6b33339b6ac70550a67e617deded48b35c9b91901a0993e3a'}
def sha(b): return hashlib.sha256(b).hexdigest()
def table(p): return list(csv.DictReader(p.open(),delimiter='\t'))
def split(s):
    parts=re.split(r'(?=/-- )',s); head=parts[0]; blocks={}
    for b in parts[1:]:
        names=re.findall(r'^axiom\s+(\S+)',b,re.M)
        assert len(names)==1, 'unsupported template block'
        assert names[0] not in blocks
        blocks[names[0]]=b
    assert len(re.findall(r'^axiom\s+',s,re.M))==len(blocks)
    return head,blocks

def load(w,dumpdir):
    data={}; inputs={}
    for p,ns in PROGS.items():
        root=w/f'x7/runs/d634ff96a62/{p}'
        raw=root/f'aeneas/raw/{ns}'
        trust=w/f'lead/trust-recheck-d634ff96a62/trust/ASPIS-{"VERIFIER" if p=="verifier" else "POOL-EXTERNALS"}-TRUST-MAP-d634ff96a62.tsv'
        assert sha(trust.read_bytes())==TRUST[p], 'trust root mismatch'
        ts={r['rust_path']:r for r in table(trust)}
        dump=dumpdir/f'{p}.log'
        types={r['name']:r for line in dump.read_bytes().decode().splitlines() if line.startswith('X19JSON ') for r in [json.loads(line[8:]) ]}
        d={'raw':raw,'templates':{},'blocks':{},'types':types,'globals':{r['name']:r for line in dump.read_bytes().decode().splitlines() if line.startswith('X19GLOBAL ') for r in [json.loads(line[10:])]},'resolve':[],'externals':table(root/'externals.tsv')}
        for m in ['TypesExternal','FunsExternal']:
            f=raw/f'{m}_Template.lean'; b=f.read_bytes(); inputs[str(f)]=sha(b)
            h,blocks=split(b.decode()); d['templates'][m]=(h,blocks)
            for n,block in blocks.items():
                rust=re.search(r'/-- \[(.*?)\](?::|\n)',block,re.S).group(1)
                source=re.search(r"Source: '([^']+)'",block).group(1)
                source_line=re.search(r'Source: ([^\n]+)',block).group(1)
                versions=re.findall(r'/([^/]+)-(\d+\.\d+\.\d+[^/]*)/src/',source_line)
                rootcrate=rust.split('::')[0].replace('_','-')
                itemversions=[(c,v) for c,v in versions if c==rootcrate]
                cv=itemversions[0] if len(set(itemversions))==1 else None
                d['blocks'][n]={'block':block,'module':m,'kind':'type' if m=='TypesExternal' else 'function','rust':rust,'source':source,'crate':cv[0] if cv else ('rustc' if source.startswith('/rustc/') else 'workspace'),'version':cv[1] if cv else '', 'source_versions':versions,'trust':ts[rust]['trust_row']}
        assert set(types)==set(d['blocks']), 'dump inventory mismatch'
        for f in sorted((w/'x7/runs/d634ff96a62/tree').glob(f'{p}-*-pkgfeatures.txt')):
            inputs[str(f)]=sha(f.read_bytes()); d['resolve'].append(f.read_bytes().decode())
        assert len(d['resolve'])==2
        for m in ['Funs','Types']:
            f=raw/f'{m}.lean'; inputs[str(f)]=sha(f.read_bytes()); assert inputs[str(f)]==HASHES[p,m]
        for f in [trust,dump,dumpdir/f'{p}.lean',dumpdir/'input-cache.sha256',root/'externals.tsv']:
            inputs[str(f)]=sha(f.read_bytes())
        data[p]=d
    return data,inputs

def decide(data):
    a,b=(data[p] for p in PROGS); shared=set(); reasons={}
    common=set(a['blocks']) & set(b['blocks'])
    for n in sorted(set(a['blocks'])|set(b['blocks'])):
        if n not in common: reasons[n]='present in only one program'; continue
        x,y=(d['blocks'][n] for d in (a,b)); tx,ty=(d['types'][n] for d in (a,b))
        if tx['type']!=ty['type'] or tx['expr']!=ty['expr']:
            reasons[n]='3(a): elaborated full-name types differ'; continue
        if any(dep['name'].startswith(('AspisX1.','AspisX2.')) for dep in tx['deps']+ty['deps']):
            reasons[n]='3(a): type mentions program constant'; continue
        if not x['version'] or (x['crate'],x['version'])!=(y['crate'],y['version']):
            reasons[n]='3(b): Source has no crate version, or versions differ'; continue
        if x['source_versions']!=y['source_versions']:
            reasons[n]='3(b): macro definition/invocation provenance differs'; continue
        needles=[c+' v'+v for c,v in x['source_versions']]
        needle=x['crate']+' v'+x['version']
        if not all(any(line==needle or line.startswith(needle+'|') or line.startswith(needle+' ') for line in r.splitlines()) for d in (a,b) for r in d['resolve'] for needle in needles):
            reasons[n]='3(b): crate/version absent from a host or SBF resolve'; continue
        if x['trust']!=y['trust']: reasons[n]='3(c): trust rows differ'; continue
        if x['block']!=y['block']: reasons[n]='extra conservative gate: raw declaration blocks differ'; continue
        shared.add(n)
    changed=True
    while changed:
        changed=False
        for n in list(shared):
            for d in (a,b):
                for dep in d['types'][n]['deps']:
                    if dep['name'] in shared: continue
                    if dep['module'].startswith(('Aeneas.','Init.','Lean.','Std.')) or dep['module'] in ['Init','Lean','Std','Aeneas']: continue
                    shared.remove(n); reasons[n]='3(d): type dependency not shared or a library constant: '+dep['name']; changed=True; break
                if n not in shared: break
    for n in shared: reasons[n]='3(a-d): equal elaborated types, versioned Source and both resolves, same trust row, closed shared/library dependencies; identical raw block'
    return shared,reasons

def generate(data,shared,out):
    out.mkdir(exist_ok=False,parents=True); src=out/'src'; src.mkdir(); sh=src/'AspisShared'; sh.mkdir()
    sharedtext={}
    for m in ['TypesExternal','FunsExternal']:
        h=data['verifier']['templates'][m][0]
        h=re.sub(r'public import AspisX1.Types\n','public import AspisShared.TypesExternal\n',h)
        h=h.replace('open AspisX1\n','')
        blocks={n:x['block'] for n,x in data['verifier']['blocks'].items() if n in shared and x['module']==m}
        sharedtext[m]=blocks
        (sh/f'{m}.lean').write_text(h+''.join(blocks.values()))
    wrappers={}
    for p,ns in PROGS.items():
        dest=src/ns; dest.mkdir()
        for m in ['Funs','Types']: shutil.copyfile(data[p]['raw']/f'{m}.lean',dest/f'{m}.lean')
        for m,(h,blocks) in data[p]['templates'].items():
            imp=f'public import AspisShared.{m}\n'
            wrapped=h.replace('public import Aeneas\n','public import Aeneas\n'+imp)+f'namespace {ns}\n'+''.join(b for n,b in blocks.items() if n not in shared)+f'\nend {ns}\n'
            (dest/f'{m}.lean').write_text(wrapped)
            wrappers[f'{ns}/{m}.lean']={'import':imp,'prefix':f'namespace {ns}\n','suffix':f'\nend {ns}\n'}
    (out/'allowed-lines.json').write_text(json.dumps(wrappers,indent=2)+'\n')

def gates(data,shared,out):
    src=out/'src'; allowed=json.loads((out/'allowed-lines.json').read_bytes().decode())
    sharedblocks={m:split((src/'AspisShared'/f'{m}.lean').read_bytes().decode())[1] for m in ['TypesExternal','FunsExternal']}
    for p,ns in PROGS.items():
        seen=[]
        for m,(h,rawblocks) in data[p]['templates'].items():
            s=(src/ns/f'{m}.lean').read_bytes().decode(); lines=allowed[f'{ns}/{m}.lean']
            assert s.count(lines['import'])==1 and s.count(lines['prefix'])==1 and s.endswith(lines['suffix']), 'G-raw wrappers'
            s=s.replace(lines['import'],'',1).replace(lines['prefix'],'',1)[:-len(lines['suffix'])]
            ph,pb=split(s); sb=sharedblocks[m]
            assert ph==h, 'G-raw header'
            assert set(pb).isdisjoint(sb), 'G-union duplicate'
            assert set(pb)|set(sb)==set(rawblocks), 'G-union inventory'
            rebuilt=ph+''.join((pb if n in pb else sb)[n] for n in rawblocks)
            assert rebuilt.encode()==(data[p]['raw']/f'{m}_Template.lean').read_bytes(), 'G-raw byte equality'
            seen+=list(pb)+list(sb)
        expected={r['lean_name'].removeprefix(ns+'.') for r in data[p]['externals']}
        assert set(seen)==expected, 'G-union externals.tsv coverage'
        for m in ['Funs','Types']:
            assert sha((src/ns/f'{m}.lean').read_bytes())==HASHES[p,m], 'G-funs'
    actual=set().union(*(set(b) for b in sharedblocks.values()))
    assert actual==decide(data)[0]==shared, 'G-type selection'
    return 'G-raw PASS; G-union PASS; G-type PASS; G-funs PASS'

def plants(data,shared,out):
    rows=[]
    # Each test actually changes its input, invokes the relevant gate, and restores it.
    n='solana_pubkey.Pubkey'; d=copy.deepcopy(data)
    d['pool']['blocks'][n]['block']=d['pool']['blocks'][n]['block'].replace('Visibility: public','Visibility: Public',1)
    assert n not in decide(d)[0]; rows.append('plant-i one-character shared candidate change: refused PASS')
    d=copy.deepcopy(data); d['pool']['types'][n]['type']+='X'
    try: gates(d,shared,out)
    except AssertionError as e: rows.append('G-type plant full-name elaborated type differs: '+str(e)+' FIRED')
    else: raise RuntimeError('type plant escaped')
    n='solana_account_info.AccountInfo.try_borrow_data'
    assert n not in shared and data['verifier']['types'][n]['type']!=data['pool']['types'][n]['type']
    rows.append('plant-ii try_borrow_data: refused (different program AccountInfo types) PASS')
    f=out/'src/AspisX1/TypesExternal.lean'; original=f.read_bytes()
    h,b=split(original.decode()); first=next(iter(b)); f.write_text(original.decode().replace(b[first],'',1))
    try:
        try: gates(data,shared,out)
        except AssertionError as e: rows.append('plant-iii dropped '+first+': '+str(e)+' FIRED')
        else: raise RuntimeError('drop plant escaped')
    finally: f.write_bytes(original)
    f=out/'src/AspisX1/Funs.lean'; original=f.read_bytes(); f.write_bytes(b'X'+original[1:])
    try:
        try: gates(data,shared,out)
        except AssertionError as e: rows.append('plant-iv changed Funs byte: '+str(e)+' FIRED')
        else: raise RuntimeError('Funs plant escaped')
    finally: f.write_bytes(original)
    # Preserve inventory while changing a declaration byte to exercise G-raw alone.
    f=out/'src/AspisShared/TypesExternal.lean'; original=f.read_bytes(); f.write_bytes(original.replace(b'Visibility: public',b'Visibility: Public',1))
    try:
        try: gates(data,shared,out)
        except AssertionError as e: rows.append('G-raw plant changed shared declaration byte: '+str(e)+' FIRED')
        else: raise RuntimeError('raw plant escaped')
    finally: f.write_bytes(original)
    return rows

def main():
    w=pathlib.Path(sys.argv[1]); out=pathlib.Path(sys.argv[2]); data,inputs=load(w,pathlib.Path(sys.argv[3]) if len(sys.argv)>3 else w/'x19/dump')
    shared,reasons=decide(data); assert len(set(data['verifier']['blocks']) & set(data['pool']['blocks']))==26
    generate(data,shared,out)
    rows=plants(data,shared,out); rows.append('real: '+gates(data,shared,out))
    (out/'gates-plants.txt').write_text('Status: target not yet established\n'+'\n'.join(rows)+'\n')
    with (out/'shared-names.tsv').open('w') as f:
        writer=csv.writer(f,delimiter='\t',lineterminator='\n'); writer.writerow(['name','kind','crate','version','verifier_trust_row','pool_trust_row','decision','reason'])
        for n in sorted(reasons):
            x=data['verifier']['blocks'].get(n) or data['pool']['blocks'][n]
            writer.writerow([n,x['kind'],x['crate'],x['version'],data['verifier']['blocks'].get(n,{}).get('trust','ABSENT'),data['pool']['blocks'].get(n,{}).get('trust','ABSENT'),'shared' if n in shared else 'program namespace',reasons[n]])
        auxiliaries=sorted({dep['name'] for d in data.values() for n in reasons for dep in d['types'].get(n,{}).get('deps',[]) if dep['name'].endswith('._proof_1')})
        for n in auxiliaries:
            writer.writerow([n,'elaboration auxiliary','','','ABSENT','ABSENT','program namespace','3(b,c): no external Source/version or trust row; not a sharing candidate'])
        for n in sorted(data['verifier']['globals'].keys() & data['pool']['globals'].keys()):
            writer.writerow([n,'generated Types instance','workspace','','NOT AN EXTERNAL','NOT AN EXTERNAL','joint-import blocker','3(a): distinct program types; emitted by discriminant attribute in unchanged Types.lean; outside external packaging scope'])
    (out/'inputs.json').write_text(json.dumps({'status':'target not yet established','pin':PIN,'sha256':inputs},indent=2)+'\n')
    with (out/'outputs.sha256').open('w') as f:
        for p in sorted(out.rglob('*')):
            if p.is_file() and p.name!='outputs.sha256': f.write(sha(p.read_bytes())+'  '+str(p.relative_to(out))+'\n')
    print('\n'.join(rows)); print('shared',len(shared),*sorted(shared),sep='\n')
if __name__=='__main__': main()
