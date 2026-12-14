"""Protocol-preserving overlay 3: zero-copy multi-slice sol_sha256 in Merkle paths and leaves.

1. In crates/aspis-r1-cost-probe/src/one_tx.rs (oct_parents):
   - Replace the 258-byte stack copy buffer with zero-copy multi-slice
     hash.digest_into(&[prefix, sib_left, val[i], sib_right], &mut out).
     For multi-child parents, collect up to 9 slices into [&[u8]; 10] and hash
     directly without copying sibling digests.
2. In crates/aspis-r1-cost-probe/src/candidate.rs (batch_leaf):
   - Pass salt slices by reference instead of copying 32 bytes by value.

All SHA-256 inputs and Merkle digests are byte-for-byte identical.
"""
from pathlib import Path


def edit(path: str, edits: list[tuple[str, str]]) -> None:
    p = Path(path)
    s = p.read_text()
    for a, b in edits:
        cnt = s.count(a)
        assert cnt == 1, (path, cnt, a[:120])
        s = s.replace(a, b, 1)
    p.write_text(s)


# 1. one_tx.rs: zero-copy multi-slice oct_parents
p = Path('crates/aspis-r1-cost-probe/src/one_tx.rs')
s = p.read_text()
start = s.index('#[inline(never)]\nfn oct_parents<H:Digest32>(')
end = s.index('#[inline(never)]\nfn checked_geometry(', start)
new_oct = '''#[inline(never)]
fn oct_parents<H:Digest32>(hash:H, root:&[u8;32], ix:&mut [u32;17],
    val:&mut [[u8;32];17], mut n:usize, nodes:&[u8])->Result<(),Error> {
    let mut at=0usize;
    let prefix8:[u8;2]=[0x52,8];
    let mut tmp=[0u8;32];
    for _level in 0..8 {
        let mut i=0usize;
        let mut w=0usize;
        while i<n {
            let parent=ix[i]>>3;
            if i+1==n || ix[i+1]>>3!=parent {
                let sib=nodes.get(at..at+224).ok_or(Error::Parse)?;
                let slot=(ix[i] as usize)&7;
                if slot==0 {
                    hash.digest_into(&[&prefix8, &val[i], sib], &mut tmp);
                } else if slot==7 {
                    hash.digest_into(&[&prefix8, sib, &val[i]], &mut tmp);
                } else {
                    let cut=slot*32;
                    hash.digest_into(&[&prefix8, &sib[..cut], &val[i], &sib[cut..]], &mut tmp);
                }
                val[w]=tmp;
                at+=224;
                ix[w]=parent;
                w+=1;
                i+=1;
                continue;
            }
            let mut slices:[&[u8];10]=[&[];10];
            slices[0]=&prefix8;
            let mut k=1usize;
            let mut next=0usize;
            while i<n && ix[i]>>3==parent {
                let slot=(ix[i] as usize)&7;
                if slot>next {
                    let end=at+32*(slot-next);
                    slices[k]=nodes.get(at..end).ok_or(Error::Parse)?;
                    k+=1;
                    at=end;
                }
                slices[k]=&val[i];
                k+=1;
                next=slot+1;
                i+=1;
            }
            if next<8 {
                let end=at+32*(8-next);
                slices[k]=nodes.get(at..end).ok_or(Error::Parse)?;
                k+=1;
                at=end;
            }
            hash.digest_into(&slices[..k], &mut tmp);
            val[w]=tmp;
            ix[w]=parent;
            w+=1;
        }
        n=w;
    }
    if n!=1 || ix[0]!=0 || val[0]!=*root {return Err(Error::Merkle);}
    if nodes[at..].chunks_exact(8).any(|b|u64::from_le_bytes(b.try_into().unwrap())!=0) {
        return Err(Error::Parse);
    }
    Ok(())
}

'''
s = s[:start] + new_oct + s[end:]
p.write_text(s)

# 2. candidate.rs: zero-copy salt references in batch_leaf
edit(
    'crates/aspis-r1-cost-probe/src/candidate.rs',
    [
        (
            '#[inline(always)]\n'
            'fn batch_leaf<H: Digest32>(hash: H, tree: usize, q: &[u8]) -> [u8; 32] {\n'
            '    match tree {\n'
            '        0 => {\n'
            '            let salt: [u8; 32] = q[608..640].try_into().unwrap();\n'
            '            private_leaf_hash_with_digest(hash, merkle::C1_TAG, &q[..480], &salt)\n'
            '        }\n'
            '        1 => {\n'
            '            let salt: [u8; 32] = q[640..672].try_into().unwrap();\n'
            '            private_leaf_hash_with_digest(hash, merkle::C2_TAG, &q[480..608], &salt)\n'
            '        }\n'
            '        _ => {\n'
            '            let salt: [u8; 32] = q[800..832].try_into().unwrap();\n'
            '            private_leaf_hash_with_digest(hash, 0x72, &q[672..800], &salt)\n'
            '        }\n'
            '    }\n'
            '}',
            '#[inline(always)]\n'
            'fn batch_leaf<H: Digest32>(hash: H, tree: usize, q: &[u8]) -> [u8; 32] {\n'
            '    match tree {\n'
            '        0 => private_leaf_hash_with_digest(hash, merkle::C1_TAG, &q[..480], q[608..640].try_into().unwrap()),\n'
            '        1 => private_leaf_hash_with_digest(hash, merkle::C2_TAG, &q[480..608], q[640..672].try_into().unwrap()),\n'
            '        _ => private_leaf_hash_with_digest(hash, 0x72, &q[672..800], q[800..832].try_into().unwrap()),\n'
            '    }\n'
            '}',
        ),
    ],
)

print('Applied rest_opt3_merkle.py cleanly.')
