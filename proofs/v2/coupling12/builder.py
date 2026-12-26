"""Compare the two symbolic builder layouts with every pinned copy edge.

A permutation output is a fresh vector of indeterminates. A path direction
selects the order, never the value of the preceding digest. This check
covers the copy equations and the row addresses, not permutation semantics.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("run without -O")
root = Path(sys.argv[1])
pins = Path(__file__).resolve().parents[1] / 'pin5/pin5-prover-sources.sha256'
files = {}
for line in pins.read_text().splitlines():
    digest, name = line.split()
    if Path(name).stem in ('f5w24_trace','f5w24_copy','poseidon24'):
        raw = (root / name).read_bytes()
        assert sha256(raw).hexdigest() == digest
        files[Path(name).stem] = raw.decode()
trace, copy, poseidon = [files[x] for x in ('f5w24_trace','f5w24_copy','poseidon24')]
salt = list(map(int,re.findall(r'st\[(\d+)\]',poseidon.split('fn extract_packed_salt_24')[1].split('}')[0])))
assert salt == [10,11,12,13,0,1,2,3,4,5]
loc = list(map(int,re.findall(r'\d+',trace.split('const LOCALS:')[1].split('=')[1].split(';')[0])))
assert loc == [1,5,9,13]
links = [dict((k,int(v)) for k,v in re.findall(r'(\w+): (\d+)',line))
         for line in copy.splitlines() if line.startswith('    CopyLink24 { tag:')]
assert len(links) == 138
patterns = [range(24),range(10),range(1,11),range(10,20),range(10,14),range(6),
            [0],[1],[2],[6],[10],[22]]

# Compare the source weights, slots and coordinate windows to the exact
# edge list imported by the privacy proof, including ordering of tags.
air = (Path(sys.argv[2])/'src/model/Bridge/Air.lean').read_text()
edges = air.split('def edges : List Edge :=')[1].split('theorem length_edges')[0]
data = [list(map(int,re.findall(r'\d+',row))) for row in edges.splitlines() if '⟨' in row]
assert len(data) == 138
for i,e in enumerate(links):
    assert e['tag'] == 0x44000000 + i
    row = [e['wk'],e['wl']]
    for side in ['p','c']:
        pattern = patterns[e[side+'_pat']]
        row += [e[side+'_row'],e[side+'_slot'],pattern[0],len(pattern)]
    assert row == data[i], (i,row,data[i])

def vector(tag,n=10):
    return [(tag,i) for i in range(n)]

def layout(transfer):
    rows = {}
    def write(r, values):
        assert 0 <= r < 1023 and r not in rows and len(values) <= 24
        rows[r] = values
    def permute(b,pre,absorb):
        assert len(absorb) <= 14 and len(pre) == 24
        write(16*b,pre)
        for i in range(1,12):
            write(16*b+i,vector((b,i),24))
        write(16*b+12,absorb+[0]*(14-len(absorb)))
        return rows[16*b+11]
    def sponge(b,domain,words):
        pre = [0]*14+[domain,len(words)]+[0]*8
        for start in range(0,len(words),14):
            pre = permute(b+start//14,pre,words[start:start+14])
        return pre
    def node(b,left,right,occ=None):
        tag = [0,'node'] if occ is None else [occ,'pair']
        return permute(b,[0]*10+right+[0]*2+tag,left)[:10]
    key,nonce = vector('key'),vector('nonce')
    owner = sponge(0,'owner',key)[:10]
    current = sponge(1,'note',owner+nonce+['input','asset'])[:10]
    permute(3,[0]*24,[])
    for j,b in enumerate([4,*range(5,25),54,55,56]):
        # Each expression represents an ordered pair, for either bit value.
        bit = ('path',j)
        pair = [(bit,x,y) for x,y in zip(current,vector(('sibling',j)))]
        left = [('left',x) for x in pair]
        right = [('right',x) for x in pair]
        r = 912 + 16*(j//4) + loc[j%4]
        write(r,[bit]+current)
        write(r+1,left+right)
        current = node(b,left,right,'occupied' if j==0 else None)
    nf = sponge(25,'nullifier',key+nonce)
    def note(b,s,who):
        state = permute(s,nf,[who])
        return sponge(b,'note',vector(who)+[state[i] for i in salt]+[who,'asset'])[:10]
    change = note(30,29,'change')
    if transfer:
        recipient = note(27,32,'recipient')
        current = node(33,recipient,change,1)
    else:
        for b in (27,28,32):
            permute(b,[0]*24,[])
        current = node(33,change,[0]*10,0)
    # Append bits are independent formal selectors. Neither evaluation
    # of a selector can alter a different level's copy of the digest.
    for j in range(20):
        other = vector(('frontier',j))
        left = [('mux',j,x,y) for x,y in zip(current,other)]
        right = [('mux',j,y,x) for x,y in zip(current,other)]
        current = node(34+j,left,right)
    for j,value in enumerate(['input','recipient' if transfer else 'amount','change']):
        r = 1008 + 2*j
        for k,index in enumerate([r,r+1,r^12]):
            write(index,[(value,i) for i in range(k*10,k*10+10)]+([value] if not k else []))
    write(1014,['input','recipient' if transfer else 'amount','partial']+vector('partial',16))
    write(1015,['partial','change']+vector('partial',30)[16:])
    write(1017,['occupied',('path',0)])
    return rows

covered = set()
print('variant\trows_written\tconditional_edges\tcoordinate_equalities')
for transfer in [False,True]:
    rows = layout(transfer)
    count = terms = 0
    for n,e in enumerate(links):
        w,j = e['wk'],e['wl']
        assert w in range(5)
        if w == 1 and not transfer or w == 2 and transfer:
            continue
        def get(side):
            row = rows[e[side+'_row']]
            return [row[i] for i in patterns[e[side+'_pat']]]
        src,dst = get('p'),get('c')
        if w in (3,4):
            assert j < 20
            assert all(x[:2] == ('mux',j) for x in dst)
            dst = [x[w-1] for x in dst]
        assert src == dst,(n,src,dst)
        covered.add(n)
        count += 1
        terms += len(src)
    assert len(rows) == 801
    print('transfer' if transfer else 'withdrawal',len(rows),count,terms,sep='\t')
assert covered == set(range(138))
