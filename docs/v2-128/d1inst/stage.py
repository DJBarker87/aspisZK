"""Generate focused Lean sources from the two V2-PIN-5 captures."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OLD = ROOT/'model4'
sys.path.insert(0, str(OLD))
from certificate import vec,tree,START,END
import capture as fixture
import packet
from port import port
import chain

def base():
    # Only the generic block and bit lemmas. No old witness or profile.
    lines = (ROOT/'lean436/Priv/P15/NonVacuity.lean').read_text().splitlines(True)
    generic = '''import d1sound.Adaptive
noncomputable section
namespace V2.ZK3.P15
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open scoped Classical V2.Sound.Concrete
'''
    for a,b in [(11,17),(49,100),(138,139),(147,431),(435,435),(650,662)]:
        generic += ''.join(lines[a-1:b]).replace('private ','')
    yield 'Generic', generic+'\nend V2.ZK3.P15\n'
    blocks = (OLD/'Blocks.lean').read_text()
    yield 'Blocks', ('import d1inst.Generic\n'+blocks[blocks.index('noncomputable section'):]).replace(
        'V2Model.Withdrawal','V2Model.D1Inst')

def data(tr,proof,ks,rows,pub,indices,states,other):
    unique={}
    names={}
    for r,x in enumerate(rows):
        if r<912 and r%16 not in (0,11,12):
            continue
        v=x[:24] if r<912 else x[:]
        if r>=912 or r%16!=11:
            while v and not v[-1]:
                v.pop()
        names[r]=unique.setdefault(tuple(v), f'row{r}' if v else 'zeroRow')
    data='import model4.Blocks\n'+START
    for xs,name in unique.items():
        data+=f'def {name} : List ℕ := {vec(xs)}\n'
    data+='\ndef table : Table := fun r => '+tree(list(names.items()))+'\n'
    yield 'Table',data+END
    data='import model4.Table\n'+START
    def dig(i):
        return f'(digestOf {vec(fixture.words(pub[i:i+40]))})'
    data+=f"""
def digestOf (l : List ℕ) : Payment.Digest := fun i => (l.getD i.val 0 : ℕ)
def pay : Payment.Public where
  transfer := {str(tr).lower()}
  asset := 77
  fee := 37
  amount := {0 if tr else 700}
  anchor := {dig(92)}
  nullifier := {dig(132)}
  recipient := {dig(172) if tr else 0}
  change := {dig(212)}
  nextRoot := {dig(1197)}
  appendIndex := 5
  frontier j := if j = 0 then {dig(389)} else if j = 2 then {dig(469)} else Payment.emptyAt j
  after j := if j = 1 then {dig(1277)} else if j = 2 then {dig(1317)} else Payment.emptyAt j
  pool := fun _ => 65
  domain := fun _ => 85
  destination := fun _ => 136
  payout := fun _ => 153
  livePool := fun _ => 65
  liveDomain := fun _ => 85
  sequenceNumber := 5
  next := 6
  current := {dig(349)}

abbrev stmt := pay.toStatement
"""
    yield 'Public',data+END
    groups=[]
    # Rows with neither a message nor an initial state have the same output.
    fixed=[3] if tr else [3,27,28,32]
    groups.append(('Fixed',fixed))
    rest=[i for i in range(57) if i not in fixed]
    groups.extend((f'Batch{i//8}',rest[i:i+8]) for i in range(0,len(rest),8))
    for name,blocks in groups:
        s='import model4.Table\n'+START
        if tr:
            s=''.join(f'import d1inst.W{m}\n' for m in ['Fixed']+[f'Batch{i}' for i in range(7)])+s
        for b in blocks:
            x,y,z=(names[16*b+i] for i in (0,12,11))
            if tr and rows[16*b:16*b+13]==other[16*b:16*b+13]:
                s+=f'theorem cert{b} : certified table {b} := W.cert{b}\n'
                continue
            if b in fixed[1:]:
                assert [x,y,z]==[names[48+i] for i in (0,12,11)]
            else:
                # Each equality has literal input and spans at most two rounds.
                mids='\n    '.join(map(vec,states[b][:-1]))
                s+=f'theorem rounds{b} : poseidonBlockNat {x} {y} = {z} :=\n'
                s+=f'  @poseidonBlockNat_steps2 {x} {y}\n    {mids}\n    {z}\n'
                s+='    '+' '.join(['(Eq.refl _)']*16)+'\n'
            s+=f'theorem cert{b} : certified table {b} := rounds{3 if b in fixed else b}\n\n'
        yield name,s+f'#print axioms cert{blocks[-1]}\n'+END
    s=''.join(f'import model4.{m}\n' for m,_ in groups)+START
    s+='theorem allCertified (b : ℕ) (hb : b < 57) : certified table b := by\n  interval_cases b\n'
    s+=''.join(f'  · exact cert{i}\n' for i in range(57))
    yield 'AllBlocks',s+'\n#print axioms allCertified\n'+END

    # These finite checks read only the boundary table. No step evaluates a permutation.
    for name,check,n in [('Init','initCheck',64),('Pads','padCheck',57),
                         ('Paths','pathCheck',24),('Links','matchesLink',138)]:
        s='import model4.Shape\n'+START
        idx='i' if name=='Links' else 'i.val'
        for k in range(n):
            s+=f'theorem test{name}{k} : {check} {k} := by decide +kernel\n'
        s+=f'\ntheorem all{name} (i : Fin {n}) : {check} {idx} := by\n  fin_cases i\n'
        s+=''.join(f'  · exact test{name}{k}\n' for k in range(n))
        yield name,s+f'\n#print axioms all{name}\n'+END

    yield from packet.emit(proof,ks,indices)

def specialise(s,prefix):
    return s.replace('model4.Blocks','d1inst.Blocks').replace('model4.','d1inst.'+prefix).replace(
        'V2Model.Withdrawal','V2Model.D1Inst.'+prefix).replace('2142 :=','2143 :=')

def emit():
    yield 'Markers',(HERE/'Markers.lean').read_text()
    yield from base()
    wd=fixture.check('withdrawal')
    tx=fixture.check('transfer')
    for item in ("Routing","Cells"):
        yield item,(HERE/(item+".lean")).read_text()
    yield from chain.emit(tx[2])
    for item in ("Ledger","Registry"):
        yield item,(HERE/(item+".lean")).read_text()
    for prefix,info in [('W',wd),('T',tx)]:
        for name in ('Checks','Shape','Digests','Amounts','Tail','Valid','Normal','Client',
                     'Packet','Offer','Chronology','Recorded'):
            yield prefix+name,specialise(port(name,prefix=='T',len(info[1])),prefix)
        for name,s in data(prefix=='T',*info,wd[2]):
            if name=='Transcript':
                s=s.replace('1287',str(len(info[1])))
            yield prefix+name,specialise(s,prefix)

    for item in ('Privacy','Opening','Frozen','Guard','Audit'):
        yield item,(HERE/(item+'.lean')).read_text()


def ordered():
    sources=dict(emit())
    done=set()
    while sources:
        count=len(sources)
        for name,src in list(sources.items()):
            deps=set(re.findall(r'^import d1inst\.(\w+)',src,re.M))
            if not deps<=done:
                continue
            if re.search(r'\b(sorry|axiom|native_decide|admit)\b',src):
                raise ValueError(name)
            if name in ('Deposit','Transfer','Withdrawal') or re.fullmatch('[TW](Batch[0-6]|Fixed)',name):
                for l in src.splitlines():
                    if 'poseidonBlockNat ' in l and 'theorem ' not in l:
                        raise ValueError((name,l))
                    if re.search(r'\b(rfl|simp|norm_num)\b',l):
                        raise ValueError((name,l))
            yield name,src
            del sources[name]
            done.add(name)
        if len(sources)==count:
            raise ValueError(list(sources))


if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('dest',type=Path)
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    manifest=['module\tmode\tsha256']
    for name,src in ordered():
        path=args.dest/'d1inst'/(name+'.lean')
        if args.check:
            assert path.read_text()==src,name
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(src)
        manifest.append(f'd1inst.{name}\tfocused\t{sha256(src.encode()).hexdigest()}')
    text='\n'.join(manifest)+'\n'
    if args.check:
        assert (HERE/'selection.tsv').read_text()==text
    else:
        (args.dest/'selection.tsv').write_text(text)
    print(len(manifest)-1,'targets')
