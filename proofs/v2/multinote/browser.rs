// Time the witness and parent hashing separately in a single WASM thread.
use sha2::{Digest, Sha256};

#[no_mangle]
pub fn witness(wide: u32, seed: u32) -> u32 {
    let key = [M31(seed);10];
    let owner = derive_owner_key_24(&key);
    let recipient = derive_owner_key_24(&[M31(23);10]);
    let m = VALUE_LIMIT-1;
    let same = false;
    // FIXTURE
    let result = build(wide != 0,notes,root,snapshot,recipient,m,m-37,37).unwrap();
    std::hint::black_box(&result);
    result.after.next_root[0].0
}

#[no_mangle]
pub fn parents(id: usize, seed: u32) -> u32 {
    let plan: &[usize] = match id {
        0 => &[1;21],
        1 => &[1,2,3,3,3,3,3,3],
        2 => &[1;22],
        3 => &[1,3,3,3,3,3,3,3],
        4 => &[1;24],
        5 => &[1,2,3,3,3,3,3,3,3],
        6 => &[1,3,3,3,3,3,3,3,3],
        _ => unreachable!(),
    };
    let n = 1usize << plan.iter().sum::<usize>();
    let mut pending = [[0u8;258];26];
    let mut count = [0;26];
    let mut check = 0;
    for tree in 0..3 {
        for i in 0..n {
            let mut d = [tree as u8;32];
            d[..4].copy_from_slice(&((i as u32)^seed).to_le_bytes());
            for (j,&bits) in plan.iter().enumerate() {
                let arity = 1 << bits;
                let pos = 2+32*count[j];
                pending[j][pos..pos+32].copy_from_slice(&d);
                count[j] += 1;
                if count[j] < arity { break; }
                pending[j][0..2].copy_from_slice(&[0x52,arity as u8]);
                d = Sha256::digest(&pending[j][..pos+32]).into();
                count[j] = 0;
            }
            if i+1 == n { check ^= u32::from_le_bytes(d[..4].try_into().unwrap()); }
        }
        assert_eq!(count,[0;26]);
    }
    check
}
