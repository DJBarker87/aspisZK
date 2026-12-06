#!/usr/bin/env python3
"""Compare all four immutable emission files at generated declaration boundaries."""
import collections, csv, hashlib, json, pathlib, re
E=pathlib.Path('evidence/rootswitch-20261125')
OLD=pathlib.Path('evidence/pv-pin3-20261117/host/union-final/raw/ProverAspis')
NEW=pathlib.Path('evidence/node-tag-20261123/union-src/ProverAspis')
DECL=re.compile(r'(?m)^(?:@\[[^\n]*\]\s*)*(?:def|impl_def|inductive|structure|axiom|opaque|abbrev)\s+([^\s:{(]+)')
def uncomment(s):
    # Generated doc comments contain no nested block delimiters or quoted delimiters.
    return re.sub(r'\s+',' ',re.sub(r'/\-.*?\-/|--[^\n]*',' ',s,flags=re.S)).strip()
def parse(p):
    s=p.read_text();end=re.search(r'(?m)^end ProverAspis\s*$',s)
    cut=end.start() if end else len(s);epilogue=s[cut:];blocks=re.split(r'(?m)(?=^/--)',s[:cut])
    out={}; assert not DECL.findall(blocks[0]),p
    out['<module-preamble>']=blocks[0]
    for b in blocks[1:]:
        ds=DECL.findall(b);assert len(ds)==1,(p,ds,b[:100])
        assert ds[0] not in out,(p,ds[0]);out[ds[0]]=b
    out['<module-epilogue>']=epilogue
    assert sum(len(b) for b in out.values())==len(s)
    return out
sha=lambda b:hashlib.sha256(b.encode()).hexdigest()
rows=[];files=[];parents={};constants={}
for filename in ['TypesExternal.lean','Types.lean','FunsExternal.lean','Funs.lean']:
    old,new=parse(OLD/filename),parse(NEW/filename)
    for d in dict.fromkeys([*old,*new]):
        x,y=old.get(d,''),new.get(d,'')
        if d.startswith('<'):
            assert x==y,('module command changed',filename,d)
            continue
        kind=('same' if x==y else 'added' if d not in old else 'removed' if d not in new else
              'comment-only' if uncomment(x)==uncomment(y) else 'changed')
        rows.append(dict(module='ProverAspis.'+filename[:-5],declaration=('ProverAspis.' if filename in ['Types.lean','Funs.lean'] else '')+d,
                         classification=kind,old_sha256=sha(x) if x else '',new_sha256=sha(y) if y else ''))
        if d=='multiproof.binary_parent':parents=dict(old=x,new=y)
        if d in ['multiproof.BINARY_NODE_TAG','multiproof.BINARY_NODE_SEP']:constants[d]=y
    files.append(dict(file=filename,old_sha256=hashlib.sha256((OLD/filename).read_bytes()).hexdigest(),
                      new_sha256=hashlib.sha256((NEW/filename).read_bytes()).hexdigest()))
with (E/'EMISSION-DIFF.tsv').open('w') as f:
    w=csv.DictWriter(f,list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
summary=dict(counts=dict(collections.Counter(r['classification'] for r in rows)),files=files,
             source_pin='49088c61414',old_path=str(OLD),new_path=str(NEW),
             parser='one generated documentation block per declaration; exact byte coverage; module preambles included')
(E/'EMISSION-PREFLIGHT.json').write_text(json.dumps(summary,indent=2)+'\n')
(E/'EMISSION-PARENT.md').write_text('Item-29 client parent source, immutable emission bytes at 49088c61414.\n\n'
    'The four input slices are tag, left child, separator, right child. The separator constant is 255; '
    'the tag constant is 18. The intended model match is BinMerkle32Path.nodeInput / '
    'AspisRR.Fixed.nodeAddress: [18] ++ left ++ [255] ++ right, length 66, right offset 34. '
    'This source comparison does not establish the dependent refinement theorem.\n\n```lean\n'+\
    '\n\n'.join(constants[d].strip() for d in ['multiproof.BINARY_NODE_TAG','multiproof.BINARY_NODE_SEP'])+'\n\n'+parents['new'].strip()+'\n```\n')
print(json.dumps(summary['counts']))
for r in rows:
    if r['classification'] in ['changed','added','removed']:print(r['module'],r['declaration'],r['classification'])
