"""Emit bounded Poseidon steps, with one shared zero-input block."""
import argparse
from pathlib import Path

import fixture

STAGE = fixture.HERE/'stage/model4'
START = """
noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

"""
END = '\nend V2Model.Withdrawal\n'


def vec(xs):
    return '['+','.join(map(str,xs))+']'


def tree(pairs):
    if len(pairs)==1:
        return pairs[0][1]
    m=len(pairs)//2
    return f'(if r < {pairs[m][0]} then {tree(pairs[:m])} else {tree(pairs[m:])})'


def generate():
    proof,ks,rows=fixture.load()
    pub,indices=fixture.transcript(proof,ks)
    fixture.merkle(proof,ks,indices)
    states=[]
    fixture.check_trace(pub,rows,states)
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
  transfer := false
  asset := 77
  fee := 37
  amount := 700
  anchor := {dig(92)}
  nullifier := {dig(132)}
  recipient := 0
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
    fixed=[3,27,28,29,32]
    groups.append(('Fixed',fixed))
    rest=[i for i in range(57) if i not in fixed]
    groups.extend((f'Batch{i//8}',rest[i:i+8]) for i in range(0,len(rest),8))
    for name,blocks in groups:
        s='import model4.Table\n'+START
        for b in blocks:
            x,y,z=(names[16*b+i] for i in (0,12,11))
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
                         ('Paths','pathCheck',24),('Links','matchesLink',139)]:
        s='import model4.Shape\n'+START
        idx='i' if name=='Links' else 'i.val'
        for k in range(n):
            s+=f'theorem test{name}{k} : {check} {k} := by decide +kernel\n'
        s+=f'\ntheorem all{name} (i : Fin {n}) : {check} {idx} := by\n  fin_cases i\n'
        s+=''.join(f'  · exact test{name}{k}\n' for k in range(n))
        yield name,s+f'\n#print axioms all{name}\n'+END


    import packet
    yield from packet.emit(proof,ks,indices)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    mode=ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write',action='store_true')
    mode.add_argument('--check',action='store_true')
    args=ap.parse_args()
    for module,src in generate():
        path=STAGE/(module+'.lean')
        if args.write:
            STAGE.mkdir(parents=True,exist_ok=True)
            path.write_text(src)
        elif not path.exists() or path.read_text()!=src:
            raise SystemExit(f'stale {module}')
        print(module,fixture.H(src.encode()).hex())
