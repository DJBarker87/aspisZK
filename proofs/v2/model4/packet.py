"""Represent the whole withdrawal and public query log as balanced Lean values."""
import fixture

START = """
noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

"""
END='\nend V2Model.Withdrawal\n'


def join(xs):
    if len(xs)==1:
        return xs[0]
    m=len(xs)//2
    return f'(cat {join(xs[:m])}\n    {join(xs[m:])})'


def literal(x):
    n=int.from_bytes(x,'little')
    assert bytes((n>>(8*i))&255 for i in range(len(x))) == x
    return hex(n)


def blob(data):
    return join([f'(packed {len(x)} {literal(x)})'
                 for j in range(0,len(data),128) for x in [data[j:j+128]]])


def emit(x,ks,indices):
    # Keep the proof root separate so that the first oracle input shares it.
    s='import model4.Packet\n'+START
    s+=f'def rootBytes : Blob 32 := {blob(x[16:48])}\n'
    s+=f'def prefixBytes : Blob 12936 := cat rootBytes {blob(x[48:12952])}\n'
    s+=f'def suffixBytes : Blob 32932 := {blob(x[32440:])}\n'
    s+=f'def claimsBytes : Blob 80 := {blob(ks[169][38:])}\n'
    s+=f'def positions : List ℕ := {indices}\n'
    for i in range(21):
        o=x[12952+928*i:12952+928*(i+1)]
        a,b=fixture.words(o[:672]),fixture.words(o[736:896])
        s+=f'def leaf{i} : Opening := ⟨{a}, {blob(o[672:736])}, {b}, {blob(o[896:])}⟩\n'
    s+='def leaves (i : Fin 21) : Opening :=\n  '
    s+=''.join(f'if i.val = {i} then leaf{i} else\n  ' for i in range(20))+'leaf20\n'
    s+='''
def proofBytes := packet prefixBytes leaves suffixBytes

theorem fullFormat : format proofBytes := packetFormat _ _ _

def initialKey : Blob 2142 :=
  ⟨header ++ Strict.Run.publicBytes pay envelope ++ rootBytes.data,
    by rw [List.length_append,List.length_append,V2.SimSound3.header_length,
           (Strict.Run.sizes pay envelope).2,rootBytes.size]⟩

#print axioms fullFormat
'''
    yield 'ProofBytes',s+END
    groups=[]
    for j in range(0,len(ks),128):
        g=ks[j:j+128]
        pieces=[]
        for i,key in enumerate(g,j):
            k='initialKey' if i==0 else blob(key)
            pieces.append(f'(answer {k} {literal(fixture.H(key))})')
        s='import model4.ProofBytes\n'+START
        name=f'Reads{j//128}'
        groups.append(name)
        yield name,s+f'def {name} : Log {len(g)} := {join(pieces)}\n'+END
    s=''.join(f'import model4.{g}\n' for g in groups)+START
    s+='def frozenLog : Log 1287 := '+join(groups)+'\n'
    yield 'Transcript',s+END
