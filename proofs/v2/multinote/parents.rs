// Fixed synthetic inputs. Only measure the parent reductions on the three trees.
extern crate alloc;
use alloc::vec;
use aspis_core::Digest32;
use solana_program::{account_info::AccountInfo, entrypoint, entrypoint::ProgramResult,
    hash::hashv, log::sol_log_compute_units, msg, pubkey::Pubkey};

// PINNED_KERNELS

#[inline(never)]
fn mark(tag: &str) {
    msg!(tag);
    sol_log_compute_units();
}

// Hash contiguous runs of missing siblings directly from the proof buffer.
#[inline(never)]
fn wider<const Q: usize>(bits: usize, ix: &mut [u32;Q], n: usize, mut at: usize,
                        src: &[PrefixedNode;Q], dst: &mut [PrefixedNode;Q], nodes: &[u8])
                        -> (usize,usize) {
    let arity = 1usize << bits;
    let prefix = [0x52,arity as u8];
    let mut i = 0;
    let mut w = 0;
    while i < n {
        let parent = ix[i] >> bits;
        let mut slot = 0;
        let mut parts: [&[u8];10] = [&prefix;10];
        let mut k = 1;
        while i < n && ix[i] >> bits == parent {
            let next = ix[i] as usize & (arity-1);
            if next > slot {
                let end = at + (next-slot)*32;
                parts[k] = &nodes[at..end];
                at = end;
                k += 1;
            }
            parts[k] = &src[i].0[8..];
            k += 1;
            i += 1;
            slot = next+1;
        }
        if slot < arity {
            let end = at + (arity-slot)*32;
            parts[k] = &nodes[at..end];
            at = end;
            k += 1;
        }
        SolanaDigest.digest_into(&parts[..k],dst[w].digest_mut());
        ix[w] = parent;
        w += 1;
    }
    (w,at)
}

#[inline(never)]
fn trees<const Q:usize>(levels:&[usize], folded:bool, nodes:&[u8], name:&str) {
    let bits:usize = levels.iter().sum();
    let depth = bits - if folded {2} else {0};
    let mut ix: [u32;Q] = core::array::from_fn(|i| {
        let head = (i as u32).reverse_bits() >> 27;
        (head << (depth-5)) | ((1 << (depth-5))-1)
    });
    ix.sort_unstable();
    let init = PrefixedNode::new_parent_prefixed();
    let (mut x,mut y,mut z,mut t) = (alloc::boxed::Box::new([init;Q]),alloc::boxed::Box::new([init;Q]),
                                   alloc::boxed::Box::new([init;Q]),alloc::boxed::Box::new([init;Q]));
    let mut sib = init;
    let (mut at,mut n) = (0,Q);
    mark(name);
    for &b in levels {
        if b == 1 {
            (n,at) = if folded {
                parent_level(SolanaDigest,&mut ix,n,at,&mut sib,nodes.len(),&x,&mut y,nodes).unwrap()
            } else {
                parent_pair_level(SolanaDigest,&mut ix,n,at,&mut sib,nodes.len(),&x,&mut y,nodes,
                                  &z,&mut t,nodes).unwrap()
            };
            core::mem::swap(&mut z,&mut t);
        } else {
            if !folded {
                let mut ix2 = ix;
                wider(b,&mut ix2,n,at,&z,&mut t,nodes);
                core::mem::swap(&mut z,&mut t);
            }
            (n,at) = wider(b,&mut ix,n,at,&x,&mut y,nodes);
        }
        core::mem::swap(&mut x,&mut y);
    }
    mark("end");
    assert!(n == 1 && ix[0] == 0);
    solana_program::log::sol_log_64(at as u64 / 32,0,0,0,0);
    core::hint::black_box((x,z));
}

fn entry(_p: &Pubkey, _a: &[AccountInfo], _data: &[u8]) -> ProgramResult {
    let data = vec![9u8; 1024*32];
    mark("empty"); mark("end");
    for f in [false,true] {
        trees::<21>(&[1;21],f,&data,"base");
        trees::<21>(&[1;22],f,&data,"wide");
        trees::<18>(&[1;24],f,&data,"large");
        trees::<18>(&[1,2,3,3,3,3,3,3,3],f,&data,"mixed");
        trees::<21>(&[1,2,3,3,3,3,3,3],f,&data,"near8");
        trees::<21>(&[1,3,3,3,3,3,3,3],f,&data,"wide8");
        trees::<17>(&[1,3,3,3,3,3,3,3,3],f,&data,"long8");
    }
    Ok(())
}
entrypoint!(entry);
