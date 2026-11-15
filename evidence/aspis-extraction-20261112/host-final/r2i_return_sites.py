#!/usr/bin/env python3
"""Status: target not yet established.
Bounded site check: deployed source (cfg-aware) and raw emission. Opaque boundary
bodies are absent in Lean: the source contains the SDK site, and Lean must contain
one call of its named boundary and no direct SDK site. No effect realisation here.
"""
import json,re,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import fv_emit_cfg as C
STATUS='Status: target not yet established'

def active(path, feats, target):
    text=path.read_text(); inactive=C.inactive(text,feats,target)
    # inactive returns ranges and unknown predicates (same API as gate iv-c).
    if isinstance(inactive,tuple): inactive=inactive[0]
    lines=C.blank(text).splitlines(keepends=True)
    for a,b in inactive:
        for i in range(a-1,min(b,len(lines))): lines[i]='\n' if lines[i].endswith('\n') else ''
    return ''.join(lines)

def call_count(text,name):return len(re.findall(r'(?<![\w.])'+re.escape(name)+r'\s*\(',text))
def lean_count(text,name):
    # Remove comments, declaration headers are not executable call sites.
    text=re.sub(r'/\-.*?\-/','',text,flags=re.S)
    return len(re.findall(r'(?<![\w.])'+re.escape(name)+r'\b', '\n'.join(l for l in text.splitlines() if not l.lstrip().startswith(('def ','axiom ','opaque ','--')))))

def inspect(tree,run):
    diagnostics=[]
    cases=[('verifier','aspis-r1-cost-probe-program','programs/r1-cost-probe/src',
       ['lib.rs','r1_pool_adapter.rs','r1_pool_adapter_owned.rs'],'set_return_data','set_return_data_v1'),
       ('pool','aspis-pool','programs/aspis-pool/src',
       ['account_write.rs','pair_forest_dispatch.rs','pair_forest.rs','processor.rs'],'get_return_data','account_write.invoke_for_return_data_v1')]
    for label,pkg,folder,files,effect,boundary in cases:
        cfg=json.loads((Path(__file__).parent/f'fv_emit_cfg_{label}.json').read_text())
        assert boundary in cfg.get('return_data_boundaries', [])
        assert 'crate::'+boundary.replace('.', '::') in cfg['opaque']
        raw=run/label/'aeneas/raw'/cfg['ns'];funs=(raw/'Funs.lean').read_text()
        forbidden=['solana_program.program.'+effect]
        if label=='verifier':forbidden += ['solana_program.program.'+x for x in ['invoke','invoke_signed','get_return_data']]
        # Plants BEFORE real checks: a second named-boundary call, and a direct
        # SDK call in the raw body, must violate the respective emission rule.
        expected=1
        assert lean_count(funs+'\n  '+boundary+' planted\n',boundary)!=expected,'second emitted boundary plant escaped'
        assert any(lean_count(funs+'\n  '+forbidden[0]+' planted\n',n)>0 for n in forbidden),'direct SDK plant escaped'
        diagnostics.append(f'{label} emitted second-site and direct SDK plants: rejected')
        for target in ['host','sbf']:
            feats=C.features(run/'tree'/f'{label}-{target}-pkgfeatures.txt')[pkg]
            texts=[active(tree/folder/file,feats,target) for file in files]
            pat=r'(?:solana_program::)?program::'+effect+r'\s*\('
            source='\n'.join(texts)
            # One added SDK site is the source-side second-site plant.
            assert len(re.findall(pat,source+'\nprogram::'+effect+'();')) != 1,'second source site plant escaped'
            sites=len(re.findall(pat,source))
            assert sites==1,(label,target,effect,sites)
            if label=='verifier':
                for n in ['invoke','invoke_signed','get_return_data']:
                    assert not re.search(r'(?:solana_program::)?program::'+n+r'\s*\(',source),(label,n)
            diagnostics.append(f'{label} {target}: exactly one source {effect} SDK site; source second-site plant rejected')
        assert lean_count(funs,boundary)==1,(label,boundary,lean_count(funs,boundary))
        for name in forbidden: assert lean_count(funs,name)==0,(label,name)
        diagnostics.append(f'{label}: exactly one emitted {boundary} call; zero direct forbidden SDK calls (body opaque)')
    return diagnostics

if __name__=='__main__':
    print(STATUS)
    try:
        for line in inspect(Path(sys.argv[1]),Path(sys.argv[2])): print(line)
    except Exception as e:
        print('gate (R2I-sites): FAIL',repr(e));raise
    print('gate (R2I-sites): pass')
