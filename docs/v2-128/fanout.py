"""Extra syscall workload only. Keep the real verifier and all checks intact."""
from pathlib import Path
import sys
mode=sys.argv[1]
assert mode in ['bin32','bin40','four40','eight40','sixteen40','four32','eight32']
bits={'bin':1,'four':2,'eight':3,'sixteen':4}[mode[:-2]]
width=int(mode[-2:])
p=Path('crates/aspis-r1-cost-probe/src/one_tx.rs')
s=Path('tree.orig').read_text()
anchor='    merged_merkle(proof, &p, &folded_root, hash)?;'
assert s.count(anchor)==1
s=s.replace(anchor,anchor+'\n    fanout_cost(&p.queries,proof,hash);')
s+="""
// Reuse the sorted positions for C1 and C2. Folded positions are /4.
// Hash contiguous synthetic preimages, with no extra proof parsing or node assembly.
#[inline(never)]
fn fanout_cost<H: Digest32>(q:&[u32;25], proof:&[u8], hash:H) {
    let keys=merged_keys(q,false);
    let mut height=0usize;
    while height<19 {
        let step=core::cmp::min(STEP,19-height);
        height+=step;
        let mut n=0usize;
        let mut prev=u64::MAX;
        let mut prev_folded=u64::MAX;
        for k in keys.iter() {
            let parent=*k >> (8+height);
            if parent!=prev { n+=2; prev=parent; }
            if parent>>2!=prev_folded { n+=1; prev_folded=parent>>2; }
        }
        let len=2+(WIDTH << step);
        for i in 0..n {
            let start=i*16;
            let a=hash.digest(&[&proof[start..start+len]]);
            core::hint::black_box(a);
            if WIDTH==40 {
                let b=hash.digest(&[&proof[start+1..start+len+1]]);
                core::hint::black_box(b);
            }
        }
    }
}
""".replace('STEP',str(bits)+'usize').replace('WIDTH',str(width)+'usize')
p.write_text(s)
