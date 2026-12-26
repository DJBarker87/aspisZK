"""Disposable merged-only prover and verifier. Run after q.py and opt.py."""
from pathlib import Path
import sys,re
q=int(sys.argv[1])
assert q in (24,25)
root=Path('crates/aspis-r1-cost-probe/src')
a,c={24:(776,685),25:(803,712)}[q]
size=10055+832*q+32*(2*a+c)
p=root/'compact.rs'
s=p.read_text()
old=re.search(r'MAX_PROOF == (\d+)',s)[1]
s=re.sub(r'MAX_NODES: usize = \d+;',f'MAX_NODES: usize = {2*a+c};',s)
s=re.sub(r'SLOT_NODES: \[usize; 6\] = .*;',f'SLOT_NODES: [usize; 6] = {[a,a,c,0,0,0]};',s)
p.write_text(s.replace(old,str(size)))
for p in (root/'verifier.rs',Path('programs/r1-cost-probe/src/lib.rs')):
    assert old in p.read_text()
    p.write_text(p.read_text().replace(old,str(size)))
p=root/'multiproof.rs'
s=p.read_text()
i=s.index('        for depth in 0..LEAF_BITS as usize',s.index('impl BinaryTree {'))
j=s.index('\n}',i)
s=s[:i]+"""
        for depth in 0..7 {
            let arity=if depth==6 {2} else {8};
            let mut next=Vec::with_capacity(levels[depth].len()/arity);
            let mut buf=[0u8;258];
            buf[0]=0x52;
            buf[1]=arity as u8;
            for group in levels[depth].chunks_exact(arity) {
                for (j,child) in group.iter().enumerate() {
                    buf[2+j*32..34+j*32].copy_from_slice(child);
                }
                next.push(hash.digest(&[&buf[..2+arity*32]]));
            }
            levels.push(next);
        }
        Some(Self { levels })
    }
    pub fn root(&self)->[u8;32] {self.levels[6+1][0]}
    pub fn node(&self,level:u32,index:u32)->[u8;32] {self.levels[level as usize][index as usize]}
    pub fn multiproof(&self,indices:&[u32])->Option<Vec<u8>> {
        let mut out=Vec::new();
        let mut row=indices.to_vec();
        for depth in 0..7 {
            let arity=if depth==6 {2} else {8};
            let mut next=Vec::new();
            let mut i=0;
            while i<row.len() {
                let parent=row[i]/arity;
                for child in parent*arity..parent*arity+arity {
                    if row.get(i)==Some(&child) {i+=1;}
                    else {out.extend_from_slice(&self.node(depth,child));}
                }
                next.push(parent);
            }
            row=next;
        }
        Some(out)
    }
"""+s[j:]
p.write_text(s)
p=root/'prover.rs'
s=p.read_text()
i=s.index('    let out=append_node_slot(',s.index('fn append_node_slots('))
j=s.index('\n}',i)
s=s[:i]+"""
    let mut out=out;
    for t in 0..3 {
        let mut idx: Vec<u32>=queries.iter().map(|&u| if t==2 {u/4} else {u}).collect();
        idx.sort_unstable();
        idx.dedup();
        let bytes=some_or(match t {0=>cc1.multiproof(&idx),1=>cc2.multiproof(&idx),_=>tree.multiproof(&idx)},Error::Allocation)?;
        out.extend_from_slice(&bytes);
        let end=crate::compact::slot_offset(t+1);
        if out.len()>end {return Err(Error::Merkle);}
        out.resize(end,0);
    }
    Ok(out)
"""+s[j:]
p.write_text(s)
p=root/'one_tx.rs'
s=p.read_text()
s=re.sub(r'SLOT_NODES: \[usize; 3\] = .*;',f'SLOT_NODES: [usize; 3] = {[a,a,c]};',s)
s=re.sub(r'assert!\(PROOF_BYTES == \d+\)',f'assert!(PROOF_BYTES == {size+384})',s)
i=s.index('    pack_tree(&mut out, proof, queries, 0)?;')
j=s.index('    out.extend_from_slice(certificate);',i)
s=s[:i]+'''    let _=queries;
    out.extend_from_slice(&proof[compact::OFF_NODES..]);
'''+s[j:]
i=s.index('    merkle_verdict(multiproof::verify_counting_merged')
j=s.index('\n}',i)
s=s[:i]+'''    oct_parents(hash,root,&mut idx,&mut val,d,nodes)
'''+s[j:]
s+=Path('oct.rs').read_text().replace('NQUERY',str(q))
p.write_text(s)
