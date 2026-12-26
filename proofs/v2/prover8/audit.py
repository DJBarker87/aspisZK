"""Check each log input and reply against its position in the expanded recording."""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from
from log import base, source

N = 1 << 21


def plan():
    tables = {}
    source(tables.__setitem__)
    raw = (base/"extract6/withdrawal.roq").read_bytes()
    required = set(tables["frames"].values())
    targets = {}
    pos = off = 0
    for t,width,group in [(0,512,1024),(1,160,1024),(2,160,256),(3,0,0)]:
        if t == 3:
            size = len(raw)-pos
        else:
            size, = unpack_from("<I",raw,pos)
            pos += 4
        end = pos+size
        while pos < end:
            n, = unpack_from("<I",raw,pos)
            key = raw[pos+4:pos+4+n]
            pair = key,raw[pos+4+n:pos+36+n]
            if pair in required:
                targets[off] = pair
                required.remove(pair)
            pos += 36+n
            off += 36+n
        if t == 3:
            break
        stride = width+142
        span = group*stride + group//256*255*102
        for k,entry in tables[f"tree{t}"].items():
            level = 22-k.bit_length()
            index = k-(N >> level)
            g,block = divmod(index << level,group)
            if level == 0:
                step = g*span + block*stride+72
            elif level <= 8:
                j = block//256*255 + 256-(512>>level) + index%(256>>level)
                step = g*span + group*stride+102*j
            else:
                j = N//256-(2*N>>level)+index
                step = N//group*span+102*j
            assert off+step not in targets
            targets[off+step] = entry
        off += N//group*span+(N//256-1)*102
        pos += 256*stride+32
    assert not required and off == 3289815025
    assert len(targets) == sum(map(len,tables.values()))
    print("Matched positions",len(targets))
    return b"".join(pack("<QI",idx,len(key))+key+d for idx,(key,d) in sorted(targets.items()))


def overlay():
    rust = (base/"extract6/codec.rs").read_text()
    rust = rust.replace("struct Stream {","struct Stream {\n    checks: &'static [u8], checked: usize,")
    rust = rust.replace("Stream{sha:",'Stream{checks:include_bytes!("events.bin"),checked:0,sha:')
    rust = rust.replace("        self.push(&(s.len()",'''        let c=self.checks;
        if !c.is_empty() {
            let offset=u64::from_le_bytes(c[..8].try_into().unwrap()) as usize;
            assert!(self.bytes<=offset);
            if self.bytes==offset {
                let n=word(&c[8..]);
                assert_eq!(s,&c[12..12+n]);
                assert_eq!(digest,&c[12+n..44+n]);
                self.checks=&c[44+n..];
                self.checked+=1;
            }
        }
        self.push(&(s.len()''')
    return rust.replace("    stream.out.flush()",'''    assert!(stream.checks.is_empty());
    println!("Checked {} events",stream.checked);
    stream.out.flush()''')


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("out",type=Path)
    p.add_argument("--check",action="store_true")
    args = p.parse_args()
    for name,b in [("events.bin",plan()),("audit.rs",overlay().encode())]:
        path = args.out/name
        if args.check:
            if path.read_bytes()!=b:
                raise SystemExit("projection differs")
        else:
            path.write_bytes(b)
        print(sha256(b).hexdigest(),name)
