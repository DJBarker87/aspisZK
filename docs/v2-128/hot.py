from pathlib import Path
import sys
import subprocess
assert sys.argv[1] in ("scatter","contiguous")
subprocess.run([sys.executable,"scan_opt.py","word4"],check=True)
p=Path('crates/aspis-r1-cost-probe/src/one_tx.rs')
s=p.read_text()
key='            let mut next=0;'
assert s.count(key)==1
start="""
            if bits==3 && (i+1==n || ix[i+1]>>3!=parent) {
                let siblings=nodes.get(at..at+224).ok_or(Error::Parse)?;
                let cut=(ix[i] as usize & 7)*32;
"""
end="""
                at+=224;
                ix[w]=parent;
                w+=1;
                i+=1;
                continue;
            }
"""
if sys.argv[1]=='scatter':
    body="""
                val[w]=hash.digest(&[&[0x52,8],&siblings[..cut],&val[i],&siblings[cut..]]);
"""
else:
    body="""
                buf[2..2+cut].copy_from_slice(&siblings[..cut]);
                buf[2+cut..34+cut].copy_from_slice(&val[i]);
                buf[34+cut..258].copy_from_slice(&siblings[cut..]);
                hash.digest_into(&[&buf],&mut val[w]);
"""
if len(sys.argv)>2 and sys.argv[2]=='mix':
    single=start+body+end
    four=single.replace('bits==3','bits==2').replace('>>3','>>2').replace('224','96').replace('& 7','& 3').replace('258','130').replace('&[&buf]', '&[&buf[..130]]').replace('0x52,8','0x52,4')
    s=s.replace(key,four+key)
p.write_text(s.replace(key,start+body+end+key))
