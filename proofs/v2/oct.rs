
#[inline(never)]
fn oct_parents<H:Digest32>(hash:H, root:&[u8;32], ix:&mut [u32;NQUERY],
    val:&mut [[u8;32];NQUERY], mut n:usize, nodes:&[u8])->Result<(),Error> {
    let mut at=0;
    let mut buf=[0u8;258];
    buf[0]=0x52;
    for level in 0..7 {
        let bits=if level==6 {1} else {3};
        let arity=1usize<<bits;
        buf[1]=arity as u8;
        let mut i=0;
        let mut w=0;
        while i<n {
            let parent=ix[i]>>bits;
            let mut next=0;
            while i<n && ix[i]>>bits==parent {
                let slot=ix[i] as usize & (arity-1);
                if slot>next {
                    let end=at+32*(slot-next);
                    buf[2+32*next..2+32*slot].copy_from_slice(nodes.get(at..end).ok_or(Error::Parse)?);
                    at=end;
                }
                buf[2+32*slot..34+32*slot].copy_from_slice(&val[i]);
                next=slot+1;
                i+=1;
            }
            if next<arity {
                let end=at+32*(arity-next);
                buf[2+32*next..2+32*arity].copy_from_slice(nodes.get(at..end).ok_or(Error::Parse)?);
                at=end;
            }
            ix[w]=parent;
            hash.digest_into(&[&buf[..2+32*arity]], &mut val[w]);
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
