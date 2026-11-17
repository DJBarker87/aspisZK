# Status: target not yet established. Tool record, nothing proved.
import csv, json, re
ALLOWED={'pair_forest.decode_checkpoint_lanes_box_v1','vault.withdrawal_vault_authority_v1'}
def normalized(s):
    return re.sub(r'^.*Source:.*\n', '', s, flags=re.M)
def check_sources(new, old):
    names={str(p.relative_to(old)) for p in old.rglob('*.lean')}
    assert names=={str(p.relative_to(new)) for p in new.rglob('*.lean')}, 'source file inventory REFUSED'
    changes={}
    for name in sorted(names):
        a,b=normalized((old/name).read_text()),normalized((new/name).read_text())
        if name!='AspisX2/Funs.lean':
            assert a==b, 'unreviewed source change REFUSED: '+name
            continue
        def blocks(s):
            xs=re.split(r'(?=^def )',s,flags=re.M)
            return xs[0],{re.match(r'def\s+(\S+)',x)[1]:x for x in xs[1:]}
        ah,aa=blocks(a); bh,bb=blocks(b)
        assert ah==bh and aa.keys()==bb.keys(), 'declaration inventory REFUSED'
        changed={n for n in aa if aa[n]!=bb[n]}
        assert changed==ALLOWED, 'unreviewed bodies REFUSED: '+repr(changed)
        for n in changed:
            assert aa[n].split(':=',1)[0]==bb[n].split(':=',1)[0], 'changed declaration type REFUSED'
        changes[name]=sorted(changed)
    (new.parent/'source-delta.json').write_text(json.dumps({'status':'target not yet established','changed_bodies':changes,'other_changes':'Source comments only'},indent=2)+'\n')
def check_externals(run, old):
    for prog in ['verifier','pool']:
        def rows(root):
            return {r['rust_path']:r for r in csv.DictReader((root/prog/'externals.tsv').open(),delimiter='\t')}
        a,b=rows(old),rows(run)
        assert a.keys()==b.keys(), 'externals inventory REFUSED'
        for n in a:
            assert {k:v for k,v in a[n].items() if not k.startswith('aspis_callers')}=={k:v for k,v in b[n].items() if not k.startswith('aspis_callers')}, 'external trust/class REFUSED: '+n
