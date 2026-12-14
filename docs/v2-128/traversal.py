"""Paired supplemental parent traversals over the real sorted fixture positions."""
from pathlib import Path
import os,sys
q=int(os.environ.get('QUERIES','25'))
assert q in (24,25)
mode=sys.argv[1]
assert mode in ('ref32','tree432','tree440','tree832','tree840','tree836')
s=Path('tree.orig').read_text()
needle='    merkle_verdict(multiproof::verify_counting_merged(hash, root, &mut idx, &mut val, d, nodes), nodes)'
assert s.index(needle) < s.index("fn merged_merkle<")
if mode=='ref32':
    add="""
    let mut copy_idx=idx;
    let mut copy_val=val;
    let r=multiproof::verify_counting_merged(hash,root,&mut copy_idx,&mut copy_val,d,nodes);
    merkle_verdict(core::hint::black_box(r),nodes)?;
"""
else:
    add="""
    measure_parents(hash,&idx,&val,d,proof);
"""
    s+="""
#[inline(never)]
fn measure_parents<H: Digest32>(hash:H, src:&[u32;25], leaves:&[[u8;32];25], mut n:usize, proof:&[u8]) {
    const W:usize=WIDTH;
    let mut positions=*src;
    let mut values=[[0u8;W];25];
    for k in 0..n { values[k][..32].copy_from_slice(&leaves[k]); }
    let mut offset=0usize;
    let mut height=0usize;
    let mut buf=[0u8;W*ARITY+2];
    while height<19 {
        let shift=core::cmp::min(STEP,19-height);
        height+=shift;
        let count=1usize<<shift;
        let mut i=0;
        let mut w=0;
        while i<n {
            let parent=positions[i]>>shift;
            let mut next=0usize;
            while i<n && positions[i]>>shift==parent {
                let slot=positions[i] as usize & (count-1);
                if slot>next {
                    let size=(slot-next)*W;
                    buf[2+next*W..2+slot*W].copy_from_slice(&proof[offset..offset+size]);
                    offset+=size;
                }
                buf[2+slot*W..2+(slot+1)*W].copy_from_slice(&values[i]);
                next=slot+1;
                i+=1;
            }
            if next<count {
                let size=(count-next)*W;
                buf[2+next*W..2+count*W].copy_from_slice(&proof[offset..offset+size]);
                offset+=size;
            }
            positions[w]=parent;
            buf[0]=0x12;
            buf[1]=count as u8;
            hash.digest_into(&[&buf[..2+count*W]], (&mut values[w][..32]).try_into().unwrap());
            if W>32 {
                buf[0]=0x13;
                let b=hash.digest(&[&buf[..2+count*W]]);
                values[w][32..].copy_from_slice(&b[..W-32]);
            }
            w+=1;
        }
        n=w;
    }
    assert!(n==1 && positions[0]==0);
    core::hint::black_box((values[0],offset));
}
""".replace(";25]",f";{q}]").replace('WIDTH',mode[-2:]).replace('ARITY',mode[4]).replace('STEP',str(int(mode[4]).bit_length()-1))
Path('crates/aspis-r1-cost-probe/src/one_tx.rs').write_text(s.replace(needle,add+needle,1))
