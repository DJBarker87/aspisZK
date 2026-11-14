
#[cfg(test)]
mod r2b_review_extra {
    use super::*;
    extern crate std;
    fn run<T>(f: impl FnOnce() -> T) -> Result<T, std::string::String> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|e| {
            if let Some(s) = e.downcast_ref::<std::string::String>() { s.clone() } else if let Some(s) = e.downcast_ref::<&str>() { std::string::String::from(*s) } else { std::string::String::from("?") }
        })
    }
    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    fn limb(s: &mut u64) -> u32 { match next(s) % 24 { 0 => 0, 1 => 0x7fff_fffe, 2 => 0x7fff_ffff, 3 => 0x8000_0000, 4 => u32::MAX, _ => (next(s) as u32) % 0x7fff_ffff } }
    fn bytes(s: &mut u64, n: usize) -> std::vec::Vec<u8> {
        let mut o = std::vec::Vec::new();
        while o.len() < n { let z = next(s) % 3 == 0; for _ in 0..4 { let v = if z { 0 } else { limb(s) }; o.extend_from_slice(&v.to_le_bytes()); } }
        o.truncate(n); o
    }

    fn old_decode_lane_from_pool_release(
    bytes: &[u8],
) -> Result<Box<PoolV1PairForestLaneStateV1>, ProgramError> {
    use v7_pair_empty_roots::V7_PAIR_EMPTY_ROOTS;
    if bytes.len() != POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
        || bytes[..4] != POOL_V1_PAIR_FOREST_LANE_MAGIC
        || bytes[4] != POOL_V1_PAIR_FOREST_LANE_VERSION
        || usize::from(bytes[5]) >= POOL_V1_PAIR_FOREST_LANE_COUNT
        || bytes[6] != POOL_V1_PAIR_FOREST_LANE_COUNT as u8
        || bytes[7] != POOL_V1_PAIR_TREE_DEPTH as u8
        || bytes[8..40] != POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING
        || bytes[73..POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES]
            .iter()
            .any(|byte| *byte != 0)
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let master: [u8; 32] = bytes[40..72]
        .try_into()
        .map_err(|_| ProgramError::InvalidAccountData)?;
    if master == [0u8; 32] {
        return Err(ProgramError::InvalidAccountData);
    }
    let tree = &bytes[POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES..];
    if tree[..4] != POOL_V1_TREE_STATE_MAGIC
        || tree[4] != POOL_V1_TREE_STATE_VERSION
        || tree[5] != POOL_V1_PAIR_TREE_DEPTH as u8
        || tree[6] != POOL_V1_TREE_HASH_VERSION
        || tree[7] != POOL_V1_DIGEST_ENCODING_VERSION
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let next_leaf_index = u64::from_le_bytes(
        tree[8..16]
            .try_into()
            .map_err(|_| ProgramError::InvalidAccountData)?,
    );
    if next_leaf_index > POOL_V1_PAIR_CAPACITY {
        return Err(ProgramError::InvalidAccountData);
    }
    let root = decode_digest_canonical(
        tree[16..48]
            .try_into()
            .map_err(|_| ProgramError::InvalidAccountData)?,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    let frontier = lane_frontier(tree, next_leaf_index)?;
    if next_leaf_index == 0 && root != V7_PAIR_EMPTY_ROOTS[POOL_V1_PAIR_TREE_DEPTH] {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(Box::new(PoolV1PairForestLaneStateV1 {
        bump: bytes[72],
        master,
        lane_id: bytes[5],
        tree: IncrementalMerkleTreeV1 {
            next_leaf_index,
            root,
            frontier,
        },
    }))
}
    #[test]
    fn decode_lane_header_same() {
        // a header-only reading: both functions on buffers of the account length whose header bytes are flipped one at a time
        let mut s = 71u64;
        let n = POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES;
        let mut base = std::vec![0u8; n];
        base[..4].copy_from_slice(&POOL_V1_PAIR_FOREST_LANE_MAGIC);
        base[4] = POOL_V1_PAIR_FOREST_LANE_VERSION;
        base[6] = POOL_V1_PAIR_FOREST_LANE_COUNT as u8;
        base[7] = POOL_V1_PAIR_TREE_DEPTH as u8;
        base[8..40].copy_from_slice(&POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING);
        base[40] = 1;
        let mut cases = 0;
        for pos in 0..POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES + 8 { for v in [0u8, 1, 0x7f, 0xff] {
            let mut p = base.clone(); p[pos] = v;
            let a = run(|| decode_lane_from_pool_release(&p).map(|_| ()));
            let b = run(|| old_decode_lane_from_pool_release(&p).map(|_| ()));
            assert_eq!(a, b, "{pos} {v}"); cases += 1;
        } }
        for len in [0usize, 1, n - 1, n + 1, POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES, 73, 74] {
            let p = std::vec![0u8; len];
            assert_eq!(run(|| decode_lane_from_pool_release(&p).map(|_| ())), run(|| old_decode_lane_from_pool_release(&p).map(|_| ())));
        }
        for _ in 0..300 { let mut p = base.clone(); let i = 73 + (next(&mut s) as usize % (POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES - 73)); p[i] = 1;
            assert_eq!(run(|| decode_lane_from_pool_release(&p).map(|_| ())), run(|| old_decode_lane_from_pool_release(&p).map(|_| ()))); }
        assert!(cases > 100);
    }
    #[test]
    fn is_close_checkpoint_exhaustive() {
        fn old(data: &[u8]) -> bool {
            data.len() >= 3 && data[0] == crate::pool_route::CLOSE_CHECKPOINT_TAG && data[1] as usize == data.len() - 2 && (1..=32).contains(&data[1])
        }
        let mut t = 0u64;
        for b0 in 0..=255u8 { for b1 in 0..=255u8 { for tail in 0..40usize {
            let mut d = std::vec![b0, b1]; d.resize(2 + tail, 9);
            assert_eq!(crate::pool_route::is_close_checkpoint(&d), old(&d)); t += 1;
        } } }
        for d in [&[][..], &[7][..], &[7, 0][..], &[7, 1][..]] { assert_eq!(crate::pool_route::is_close_checkpoint(d), old(d)); }
        assert!(t > 2_000_000);
        // admitted()
        for b0 in 0..=255u8 { for b1 in 0..=255u8 { let d = [b0, b1]; let _ = crate::pool_route::admitted(&d); } }
    }
}
