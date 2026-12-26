"""Compute the separate MODEL4 import closure with the PIN-3 wire grammar."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import profile4
import certificate
import emission


# Re-elaborate the old proof terms that contain the previous wire literals.
REFRESH = {
    'Priv.P12.Layout', 'Priv.P16.SimCore', 'Referee.XCost2Probe',
    'Priv3.Priv.P12.Layout', 'Priv3.Priv.P16.SimCore', 'Priv3.Priv.P16.SimSound',
    'model.Bridge.Ordered', 'model.Bridge.Book', 'model.Bridge.Batch', 'model.Bridge.Simulation',
}


def selection(bm,ix,g,obs):
    ix,g,obs=ix.copy(),g.copy(),obs.copy()
    for path in ROOT.glob('*.lean'):
        ix['model4.'+path.stem]=('model4',path)
    for m,s in certificate.generate():
        g['model4.'+m]=('model4-fixture','generated:model4/'+m+'.lean',
                        s.encode(),'docs/v2-128/model4/certificate.py')
    for m,digest in emission.OUTPUT.items():
        deps={'TypesExternal':[], 'Types':['TypesExternal'], 'FunsExternal':['Types'],
              'Funs':['Types','FunsExternal']}[m]
        obs['FGProver.'+m]=dict(rule='model4-prover',source_path='emit:FGProver/'+m+'.lean',
                                sha256=digest,origin='docs/v2-128/model4/emission.py',
                                deps=['Aeneas']+['FGProver.'+d for d in deps])
    roots=['model4.WireAudit', 'model4.WorkBounds']
    rows,_,_=bm.compute_closure(roots,ix,g,obs)
    for row in rows:
        m=row['module']
        if m in g:
            src=g[m][2].decode()
        elif m in ix:
            src=ix[m][1].read_text()
        else:
            continue
        revised=profile4.specialise(m,src)
        if ('header.length = 70' in revised or ' = 2139' in revised or
                ('ASPIS5BG' in revised and m != 'model4.Wire')):
            raise ValueError('old wire literal in ' + m)
        if revised!=src:
            g[m]=('model4-wire','generated:'+m.replace('.','/')+'.lean',
                  revised.encode(),'docs/v2-128/model4/profile4.py')
    rows,deps,_=bm.compute_closure(roots,ix,g,obs)
    return rows,deps,g


def manifest(bm,ix,g,obs):
    rows,_,_=selection(bm,ix,g,obs)
    # Keep the topological order and source checksums of the entire model profile.
    lines=['order\tmodule\tsha256\trule']
    for r in rows:
        lines.append('\t'.join(r[k] for k in ['order','module','sha256','rule']))
    for path in sorted([*ROOT.glob('*.sh'),*ROOT.glob('*.py'),*ROOT.glob('*.inc'),*ROOT.glob('*.bin'),
                        ROOT/'work.csv', ROOT.parent/'model/evaluate.py', ROOT.parent/'campaign/evaluate.py',
                        ROOT.parent/'lean436/Pin3/campaign.py',
                        ROOT.parent/'pin3/pin3-lean.sha256', ROOT.parent/'pin3/pin3-fixtures.tsv']):
        lines.append('0\t'+str(path.relative_to(bm.REPO_ROOT))+'\t'+bm.sha256_file(path)+'\tinput')
    return '\n'.join(lines)+'\n'
