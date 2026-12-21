"""Check the frozen public payments, verifier hash inputs and synthetic trace."""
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


def load(kind):
    case = ('withdrawal','transfer').index(kind)
    pins = (ROOT/'pin5/pin5-fixtures.tsv').read_text().splitlines()
    pin = pins[1+case].split()
    assert pin[:3] == ['v2_record_fixture',kind,'65372']
    proof = read(kind+'.proof',65372,pin[3])
    raw = read(kind+'.queries',[113347,112123][case],[
        '61e849b5582c59617fca89462df228a67bc9a62ba5022380a09c01c5a599255b',
        'e588c811f42c02be746cafd2981e3c7a2dbb6dd4c0d417843fa8079f4ecbf683'][case])
    trace = read(kind+'.trace',110592,[
        '433ddeaa0edf165f3065b514558ce622467e359a68a5f59bb205c9299694d2dc',
        'c6f79064d4cea813dce4a75a056cf08a86c427c051b7de1eb0c18929426c6603'][case])
    ks = []
    while raw:
        n = int.from_bytes(raw[:2], 'little')
        assert 0 < n <= len(raw)-2
        ks.append(raw[2:2+n])
        raw = raw[2+n:]
    assert len(ks) == len(set(ks)) == [1299,1281][case]
    a = words(trace)
    return proof, ks, [a[i::1024] for i in range(1024)]


def transcript(x, ks):
    assert x[:16] == b'ASPIS5F5\x02'+bytes(7)
    pub = ks[0][74:-32]
    assert len(pub) == 2037
    head = b'UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-fg5'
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
    m = 336 if len(ks)==1281 else 342
    inputs = []
    pos = 12952 + 21*928
    for t,(n,cap,root) in enumerate([(m,347,16),(m,347,73),(m-40,307,10120)]):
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
    def array(name):
        return ast.literal_eval(params.split('def '+name+' :')[1].split(':=')[1].split('\n\n')[0].strip())
    links = []
    import sys
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    from pin5.rank_cert_pin5 import build_pin5_raw_links, PATTERNS_PIN5
    links = []
    for wk, wl, pr, pp, cr, cp in build_pin5_raw_links():
        ps, pw = PATTERNS_PIN5[pp]
        cs, cw = PATTERNS_PIN5[cp]
        links.append([wk, wl, pr, 0, ps, pw, cr, 0, cs, cw])
    assert len(links)==138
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
    tr = pub[8:16] == b'ASP24PT1'
    assert pub[:8] == b'ASF24V01' and (tr or pub[8:16] == b'ASP24WD1')
    assert pub[16:80] == bytes([65])*32+bytes([85])*32
    if tr:
        assert dig(172)==rows[459][:10]
    else:
        assert pub[176:212] == bytes([136])*32+bytes(4)
    assert pub[256:324] == bytes([153])*32+bytes([170 if tr else 187])*32+bytes(4)
    assert pub[324] == dig(132)[0]%8 == 0
    assert [int.from_bytes(pub[i:i+8],'little') for i in [80,325,333,341,1189]] == [1,1,5,5,6]
    assert [words(pub[i:i+4])[0] for i in (88,252)] == [77,37]
    if not tr:
        assert words(pub[172:176]) == [700]
    # Slot, 20 pair-index bits, then three lane bits, all low bit first.
    assert [rows[913+4*j][0] for j in range(24)] == [0]*21+[1,1,0]
    for b in range(57):
        base=16*b
        for t in range(16):
            if t>12:
                assert not any(rows[base+t])
            elif t not in (2,3,4,5):
                assert not any(rows[base+t][24:])
        fixed=b==3 or (not tr and b in (27,28,32))
        node=4<=b<25 or 33<=b<57
        z=rows[base][:24]
        msg=rows[base+12][:24]
        if b == 4:
            assert z[20:22] == [0,0] and z[22] in (0,1) and z[23] == 0x41531006
        elif b == 33:
            assert z[20:22] == [0,0] and z[22] == int(tr) and z[23] == 0x41531006
            if not tr:
                assert z[10:20] == [0]*10
        elif node:
            assert z[:10]+z[20:] == [0]*13+[0x41531005]
        elif b==29 or (b==32 and tr):
            assert z==rows[427][:24]
            assert msg==[0x41530007+(b==32)]+[0]*23
        elif b not in (2,26,28,31) or (b==28 and not tr):
            dom,length = (0,0) if fixed else (0x41530001,10) if b == 0 else (0x41530002,20) if b==25 else (0x41530003,22)
            assert z == [0]*14+[dom,length]+[0]*8
        n=0 if fixed else 6 if b==26 else 8 if b in (2,28,31) else 10 if node or b==0 else 14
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
    out = 600 if tr else 700
    change = 1000-out-37
    for r,value in [(1008,1000),(1010,out),(1012,change)]:
        bits=rows[r][:10]+rows[r+1][:10]+rows[r^12][:10]
        assert bits == [(value>>j)&1 for j in range(30)]
        assert [rows[k][10] for k in (r,r+1,r^12)] == [value,0,0]
    assert rows[1014][:3]==[1000,out,1000-out] and rows[1015][:2]==[1000-out,change]
    assert rows[1014][3:19]+rows[1015][2:16] == [((1000-out)>>j)&1 for j in range(30)]
    assert rows[44][7]==rows[508][7]==77
    assert rows[1017][0] in (0,1) and rows[1017][1] in (0,1) and rows[1017][1] * (1 - rows[1017][0]) == 0
    assert rows[1017][0] == rows[64][22] and rows[1017][1] == rows[913][0]
    assert not any(rows[1018]) and not any(rows[1019])
    enabled=[]
    for i,(kind,j,r,_,c,w,s,_,d,v) in enumerate(links):
        if [True,tr,not tr,not (5>>j)&1,(5>>j)&1][kind]:
            assert w==v and rows[r][c:c+w]==rows[s][d:d+v],i
            enabled.append(i)
    return enabled


def check(kind):
    proof,ks,rows = load(kind)
    pub,indices = transcript(proof,ks)
    assert (kind=='transfer') == (pub[8:16]==b'ASP24PT1')
    merkle(proof,ks,indices)
    states=[]
    enabled = check_trace(pub,rows,states)
    print(kind, H(proof).hex(), len(ks), 'reads',len(enabled),'enabled links')
    return proof,ks,rows,pub,indices,states


if __name__=='__main__':
    a,b=[check(c) for c in ('withdrawal','transfer')]
    assert a[3][92:172]==b[3][92:172]
    assert a[2][:432]==b[2][:432]
    for rows in (a[2],b[2]):
        assert rows[11][:10]!=rows[492][:10]
        assert rows[28][10:14]+rows[44][:6]!=rows[492][10:14]+rows[508][:6]
    print('Common nullifier',words(a[3][132:172]))
