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

SYSCALLS = ('sol_set_return_data','sol_get_return_data','sol_invoke_signed_c','sol_invoke_signed_rust')

def source_valid(source, label, effect):
    # Fail closed on every renamed import in these bounded production files,
    # including nested use trees, crate/module aliases and effect aliases.
    for declaration in re.findall(r'\b(?:use|extern\s+crate)\b[^;]*;',source,flags=re.S):
        assert not re.search(r'\bas\b',declaration),('aliased import',declaration)
        leaves=[effect] + (['invoke','invoke_signed','get_return_data'] if label=='verifier' else [])
        assert not any(re.search(r'\b'+n+r'\b',declaration) for n in leaves),('primitive import alias/reference',declaration)
    for name in SYSCALLS:
        assert not re.search(r'\b'+name+r'\b',source),('direct syscall or its import',name)
    pat=r'(?:solana_program::)?program::'+effect+r'\b'
    assert len(re.findall(pat,source))==1,(label,effect,'source site count')
    if label=='verifier':
        for n in ['invoke','invoke_signed','get_return_data']:
            assert not re.search(r'(?:(?:solana_program::)?program|solana_cpi)::'+n+r'\b',source),(label,n)

def lean_valid(funs, boundary, forbidden):
    text=re.sub(r'/\-.*?\-/','',funs,flags=re.S)
    text='\n'.join(l.split('--')[0] for l in text.splitlines())
    for name in SYSCALLS:
        assert not re.search(r'\b'+name+r'\b',text),('direct syscall or alias target',name)
    assert lean_count(funs,boundary)==1,(boundary,'emitted site count')
    for name in forbidden:
        # Check declaration right-hand sides and imported/aliased spellings too.
        leaf=name.rsplit('.',1)[-1]
        assert not re.search(r'\b'+re.escape(leaf)+r'\b',text),('forbidden SDK leaf or alias target',leaf)

def rejected(check, value, name):
    try: check(value)
    except AssertionError: return name+': rejected'
    raise AssertionError(name+' escaped')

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
        emitted_check=lambda text: lean_valid(text,boundary,forbidden)
        for name,plant in [
            ('emitted second-site',funs+'\n  '+boundary+' planted\n'),
            ('emitted direct SDK',funs+'\n  '+forbidden[0]+' planted\n'),
            ('emitted direct-syscall second-site',funs+'\n  sol_set_return_data planted\n'),
            ('emitted syscall alias',funs+'\ndef planted_alias := sol_set_return_data\n'),
            ('emitted SDK alias',funs+'\ndef planted_sdk_alias := '+forbidden[0]+'\n  planted_sdk_alias planted\n')]:
            diagnostics.append(label+' '+rejected(emitted_check,plant,name))
        for target in ['host','sbf']:
            feats=C.features(run/'tree'/f'{label}-{target}-pkgfeatures.txt')[pkg]
            texts=[active(tree/folder/file,feats,target) for file in files]
            source='\n'.join(texts)
            source_check=lambda text: source_valid(text,label,effect)
            for name,plant in [
                ('source second-site',source+'\nprogram::'+effect+'();'),
                ('source direct-syscall second-site',source+'\nunsafe { sol_set_return_data(p,n); }'),
                ('source aliased syscall import',source+'\nuse solana_program::syscalls::sol_set_return_data as hidden;'),
                ('source aliased SDK import',source+'\nuse solana_program::program::{set_return_data as hidden};'),
                ('source aliased module',source+'\nuse solana_program::{program as hidden};'),
                ('source SDK function-value alias',source+'\nlet hidden = program::'+effect+'; hidden(&[]);'),
                ('source grouped primitive import',source+'\nuse solana_program::program::{'+effect+'};')]:
                diagnostics.append(f'{label} {target} '+rejected(source_check,plant,name))
            source_check(source)
            diagnostics.append(f'{label} {target}: exactly one source {effect} SDK site; zero direct syscalls/renamed imports')
        emitted_check(funs)
        diagnostics.append(f'{label}: exactly one emitted {boundary} call; zero direct forbidden SDK calls (body opaque)')
    return diagnostics

if __name__=='__main__':
    print(STATUS)
    try:
        for line in inspect(Path(sys.argv[1]),Path(sys.argv[2])): print(line)
    except Exception as e:
        print('gate (R2I-sites): FAIL',repr(e));raise
    print('gate (R2I-sites): pass')
