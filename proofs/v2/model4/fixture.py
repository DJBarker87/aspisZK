"""Check the frozen public withdrawal, verifier hash inputs and synthetic trace."""
import ast
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import struct

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
P = 2**31-1
H = lambda x: sha256(x).digest()
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def read(name, size, digest):
    b = (HERE/name).read_bytes()
    assert len(b) == size and H(b).hex() == digest
    return b


def words(b):
    w = struct.unpack('<'+'I'*(len(b)//4), b)
    assert all(x < P for x in w)
    return list(w)


def load():
    pin = (ROOT/'pin3/pin3-fixtures.tsv').read_text().splitlines()[1].split()
    assert pin[:3] == ['v2_record_fixture', 'withdrawal', '65372']
    proof = read('withdrawal.bin', 65372, pin[3])
    raw = read('queries.bin', 112530, '100ebb659c3a45e09ebdbceb1d5dfa076bcc9e5c3ed13fb5e1b02ea4630709cf')
    trace = read('trace.bin', 110592, '3ed729db49db909aa42cd15fb1ab88185b4ae9252fb06a7bdcac859ec7a330aa')
    ks = []
    while raw:
        n = int.from_bytes(raw[:2], 'little')
        assert 0 < n <= len(raw)-2
        ks.append(raw[2:2+n])
        raw = raw[2+n:]
    assert len(ks) == len(set(ks)) == 1287
    a = words(trace)
    return proof, ks, [a[i::1024] for i in range(1024)]


def transcript(x, ks):
    assert x[:16] == b'ASPIS5FG\x02'+bytes(7)
    pub = ks[0][73:-32]
    assert len(pub) == 2037
    head = b'UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-fg'
    assert ks[0] == head + b'\0' + struct.pack('<I', len(pub)) + pub + x[16:48]
    # Each row consumes its own frame before any of its squeezes.
    i = 1
    def query(key):
        nonlocal i
        assert ks[i] == key, (i,len(key),ks[i][:8].hex())
        i += 1
        return H(key)
    state = H(ks[0])
    pos, indices = 48, []
    for r in [*range(28), *range(30,36), *range(49,56)]:
        if r <= 27:
            tag,n = (1,32) if r == 4 else (2,20) if r == 16 else (2,540) if 17 <= r < 27 else (3,2400) if r == 27 else (0,0)
            assert x[pos:pos+5] == bytes([tag])+struct.pack('<I', n)
            data, frame = x[pos+5:pos+5+n], x[pos:pos+5+n]
            pos += 5+n
        else:
            n = {30:1800,31:40,32:240,33:272,34:2560,35:0}.get(r,80)
            if r == 49:
                assert pos == 12952
                pos = 64472
                data = ks[i][38:]
            else:
                data = x[pos:pos+n]
                pos += n
            frame = struct.pack('<I',n)+data
        assert len(data) == n
        if r != 4:
            words(data[32:] if r == 33 else data)
        d = query(state+bytes([0,160+r])+frame)
        if r == 27:
            for j in range(3):
                query(d+bytes([1,j,0]))
            state = query(b'UNPROVED:V2:F5G:PRIVATE-SALTED:P3\x02'+query(d+b'\x02\0\0\0'))
        elif r == 34:
            state = d
            for _ in range(3):
                q = query(state+b'\x01')
                state = query(state+b'\x02')
                for w in struct.unpack('<8I',q):
                    v = w % 2**21
                    if v not in indices and len(indices) < 21:
                        indices.append(v)
        else:
            if r == 30:
                for j in range(1,30):
                    for c in range(2):
                        query(d+bytes([1,j,c]))
            elif r in (32,33):
                for c in range(2):
                    query(d+bytes([1,c]))
            else:
                query(d+b'\x01')
            state = query(d+b'\x02')
    assert (pos,i,len(indices)) == (64952,190,21)
    assert len(words(x[pos:])) == 105
    return pub,indices


def merkle(x, ks, indices):
    inputs = []
    pos = 12952 + 21*928
    for t,(n,cap,root) in enumerate([(338,347,16),(338,347,73),(298,307,10120)]):
        level = {}
        for j,u in enumerate(indices):
            off = 12952+928*j
            data = x[off:off+928]
            if t == 0:
                words(data[:672])
                words(data[736:896])
            leaf = (b'\x10\x71'+data[:512]+data[672:704],
                    b'\x10\xf1'+data[512:672]+data[704:736],
                    b'\x10\x72'+data[736:])[t]
            inputs.append(leaf)
            level[u//4 if t == 2 else u] = H(leaf)
        start = pos
        for _ in range(21):
            for j in sorted({k^1 for k in level}-level.keys()):
                level[j] = x[pos:pos+32]
                pos += 32
            parents = {}
            for k in {j//2 for j in level}:
                key = b'\x52\x02'+level[2*k]+level[2*k+1]
                inputs.append(key)
                parents[k] = H(key)
            level = parents
        assert pos == start+32*n and level == {0:x[root:root+32]}, (t,(pos-start)//32)
        assert x[pos:start+32*cap] == bytes((cap-n)*32)
        pos = start+32*cap
    assert pos == 64472 and Counter(inputs) == Counter(ks[190:])


def constants():
    params = (ROOT/'lean436/P6/Parameters.lean').read_text()
    air = (ROOT/'model/Bridge/Air.lean').read_text()
    def array(name):
        return ast.literal_eval(params.split('def '+name+' :')[1].split(':=')[1].split('\n\n')[0].strip())
    links = []
    for text in [params,air]:
        for line in text.split('def edges :')[1].split('\n\n')[0].splitlines():
            if '⟨' in line:
                links.append(list(map(int, re.findall(r'\d+',line))))
    assert len(links) == 139
    return array('fullConstants'),array('partialConstants'),array('emptyRoots'),links


def external(z):
    a=[]
    for j in range(24):
        row=z[4*(j//4):4*(j//4)+4]
        rot=row[j%4:]+row[:j%4]
        a.append(sum(row)+rot[0]+2*rot[1])
    return [(u+sum(a[j%4::4]))%P for j,u in enumerate(a)]


def check_trace(pub,rows,states=None):
    full, partial, empty, links = constants()
    def dig(i):
        return words(pub[i:i+40])
    assert pub[:16] == b'ASF24V01ASP24WD1'
    assert pub[16:80] == bytes([65])*32+bytes([85])*32
    assert pub[176:212] == bytes([136])*32+bytes(4)
    assert pub[256:324] == bytes([153])*32+bytes([187])*32+bytes(4)
    assert pub[324] == dig(132)[0]%8 == 0
    assert [int.from_bytes(pub[i:i+8],'little') for i in [80,325,333,341,1189]] == [1,1,5,5,6]
    assert [words(pub[i:i+4])[0] for i in (88,172,252)] == [77,700,37]
    for b in range(57):
        base=16*b
        for t in range(16):
            if t>12:
                assert not any(rows[base+t])
            elif t not in (2,3,4,5):
                assert not any(rows[base+t][24:])
        fixed=b in (3,27,28,29,32)
        node=4<=b<25 or 33<=b<57
        z=rows[base][:24]
        msg=rows[base+12][:24]
        if node:
            assert z[:10]+z[20:] == [0]*13+[0x41531005]
        elif b not in (2,26,31):
            dom,length = (0,0) if fixed else (0x41530001,10) if b == 0 else (0x41530002,20) if b==25 else (0x41530003,22)
            assert z == [0]*14+[dom,length]+[0]*8
        n=0 if fixed else 6 if b==26 else 8 if b in (2,31) else 10 if node or b==0 else 14
        assert not any(msg[n:])
        z=external([(v+msg[j])%P if j<14 else v for j,v in enumerate(z)])
        steps = [z[:]]
        for t in range(11):
            if t in (0,1,9,10):
                start=2*t if t<2 else 4+2*(t-9)
                for c in full[start:start+2]:
                    z=external([pow(a+k,5,P) for a,k in zip(z,c)])
                steps.append(z[:])
            else:
                start,width=(4*(t-2),4) if t<=5 else (16+2*(t-6),2)
                for j in range(width):
                    z[0]=pow(z[0]+partial[start+j],5,P)
                    total=sum(z)
                    z=[(total+(-2 if k==0 else 2**(k-1))*v)%P for k,v in enumerate(z)]
                    if j%2:
                        steps.append(z[:])
                    if width==4 and j<3:
                        assert rows[base+t][24+j]==z[0]
            assert rows[base+t+1][:24] == z,(b,t)
        if states is not None:
            assert len(steps) == 16
            states.append(steps)
    for b,off in [(56,92),(26,132),(31,212),(53,1197),(34,1237+40)]:
        assert rows[16*b+11][:10] == dig(off)
    for j in range(20):
        frontier,after = dig(389+40*j),dig(1237+40*j)
        base=16*(34+j)
        if (5>>j)&1:
            assert rows[base+12][:10]==frontier
        else:
            assert rows[base][10:20]==frontier==empty[j]
        if j != 1:
            assert after == (frontier if j==2 else empty[j])
    for r in range(913,1008,4):
        bit=rows[r][0]
        assert bit in (0,1) and rows[r][1:11]==rows[r+1][10*bit:10*bit+10]
    for r,value in [(1008,1000),(1010,700),(1012,263)]:
        bits=rows[r][:10]+rows[r+1][:10]+rows[r^12][:10]
        assert bits == [(value>>j)&1 for j in range(30)]
        assert [rows[k][10] for k in (r,r+1,r^12)] == [value,0,0]
    assert rows[1014][:3]==[1000,700,300] and rows[1015][:2]==[300,263]
    assert rows[1014][3:19]+rows[1015][2:16] == [(300>>j)&1 for j in range(30)]
    assert rows[44][7]==rows[508][7]==77
    assert not any(rows[1017][:13]+rows[1018][:12])
    assert all(rows[1019][i]*rows[1019][i+1]%P==1 for i in (0,2))
    enabled=[]
    for i,(kind,j,r,_,c,w,s,_,d,v) in enumerate(links):
        if [True,False,True,not (5>>j)&1,(5>>j)&1][kind]:
            assert w==v and rows[r][c:c+w]==rows[s][d:d+v],i
            enabled.append(i)
    return enabled


def check():
    x,ks,rows = load()
    pub,indices = transcript(x,ks)
    merkle(x,ks,indices)
    enabled=check_trace(pub,rows)
    print(f'1024 rows, {len(enabled)}/139 enabled links, 41 frames, 21 openings, {len(ks)} hash inputs')
    return x,ks,rows,pub,indices


if __name__ == '__main__':
    check()
