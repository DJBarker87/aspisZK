//! Differential test comparing the Pool-swap `permute24_pool` (via `solmath_fields::poseidon2::permute`)
//! against the exact V2-PIN-9 `permute24_pool` implementation and `aspis_statement::poseidon24`.

use aspis_core::field::{M31, P};
use aspis_statement::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK;
use aspis_statement::poseidon24::{
    derive_deposit_salt_24, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, pair_leaf_compress_24, Digest24, EXTERNAL_FINAL_24,
    EXTERNAL_INITIAL_24, INTERNAL_24, INTERNAL_SHIFTS_24, POSEIDON24_RATE,
};

// Exact V2-PIN-9 Pool permutation (copied verbatim from V2-PIN-9 pair_forest_w24.rs).
fn sbox5_old(x: M31) -> M31 {
    let x2 = x.mul(x);
    let x4 = x2.mul(x2);
    x4.mul(x)
}

fn external_linear_old(st: &mut [M31; 24]) {
    let mut g = 0usize;
    while g < 6 {
        let s = 4 * g;
        let a = st[s].0 as u64;
        let b = st[s + 1].0 as u64;
        let c = st[s + 2].0 as u64;
        let d = st[s + 3].0 as u64;
        st[s] = M31::reduce_u62(2 * a + 3 * b + c + d);
        st[s + 1] = M31::reduce_u62(a + 2 * b + 3 * c + d);
        st[s + 2] = M31::reduce_u62(a + b + 2 * c + 3 * d);
        st[s + 3] = M31::reduce_u62(3 * a + b + c + 2 * d);
        g += 1;
    }
    let mut col = 0usize;
    while col < 4 {
        let sum = st[col].0 as u64
            + st[4 + col].0 as u64
            + st[8 + col].0 as u64
            + st[12 + col].0 as u64
            + st[16 + col].0 as u64
            + st[20 + col].0 as u64;
        st[col] = M31::reduce_u62(st[col].0 as u64 + sum);
        st[4 + col] = M31::reduce_u62(st[4 + col].0 as u64 + sum);
        st[8 + col] = M31::reduce_u62(st[8 + col].0 as u64 + sum);
        st[12 + col] = M31::reduce_u62(st[12 + col].0 as u64 + sum);
        st[16 + col] = M31::reduce_u62(st[16 + col].0 as u64 + sum);
        st[20 + col] = M31::reduce_u62(st[20 + col].0 as u64 + sum);
        col += 1;
    }
}

fn internal_linear_old(st: &mut [M31; 24]) {
    let mut sum = 0u64;
    let mut i = 0usize;
    while i < 24 {
        sum += st[i].0 as u64;
        i += 1;
    }
    let s0 = st[0].0 as u64;
    let p_u64 = P as u64;
    st[0] = M31::reduce_u62(sum + 2 * p_u64 - 2 * s0);
    let mut lane = 1usize;
    while lane < 24 {
        let sh = u32::from(INTERNAL_SHIFTS_24[lane - 1]);
        st[lane] = M31::reduce_u62(sum + ((st[lane].0 as u64) << sh));
        lane += 1;
    }
}

fn full_round_old(st: &mut [M31; 24], rc: &[u32; 24]) {
    let mut i = 0usize;
    while i < 24 {
        st[i] = sbox5_old(st[i].add(M31(rc[i])));
        i += 1;
    }
    external_linear_old(st);
}

fn internal_round_old(st: &mut [M31; 24], rc: u32) {
    st[0] = sbox5_old(st[0].add(M31(rc)));
    internal_linear_old(st);
}

fn permute24_old(st: &mut [M31; 24]) {
    external_linear_old(st);
    let mut r = 0usize;
    while r < 4 {
        full_round_old(st, &EXTERNAL_INITIAL_24[r]);
        r += 1;
    }
    let mut r = 0usize;
    while r < 22 {
        internal_round_old(st, INTERNAL_24[r]);
        r += 1;
    }
    let mut r = 0usize;
    while r < 4 {
        full_round_old(st, &EXTERNAL_FINAL_24[r]);
        r += 1;
    }
}

// Exact Pool-swap permutation (identical to overlay_poolswap.py's permute24_pool).
fn permute24_new(st: &mut [M31; 24]) {
    let mut tmp = [solmath_fields::M31::ZERO; 24];
    let mut i = 0usize;
    while i < 24 {
        tmp[i] = solmath_fields::M31::reduce(st[i].0 as u64);
        i = i.wrapping_add(1);
    }
    solmath_fields::poseidon2::permute(&mut tmp);
    let mut i = 0usize;
    while i < 24 {
        st[i] = M31(tmp[i].get());
        i = i.wrapping_add(1);
    }
}

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn rand_m31(rng: &mut u64) -> M31 {
    M31((splitmix64(rng) % (P as u64)) as u32)
}

fn rand_digest(rng: &mut u64) -> Digest24 {
    let mut d = [M31::ZERO; 10];
    for x in &mut d {
        *x = rand_m31(rng);
    }
    d
}

fn digest_from_state(st: &[M31; 24]) -> Digest24 {
    [
        st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9],
    ]
}

#[test]
fn permute24_matches_old_pool_and_noncanonical() {
    let mut rng = 0x1234_5678_9abc_def0u64;

    // 1. Boundary & impulse states
    let edges = [0u32, 1, 2, 3, P - 2, P - 1, P, P + 1, 1u32 << 31, u32::MAX];
    for &v in &edges {
        let mut a = [M31(v); 24];
        let mut b = a;
        permute24_old(&mut a);
        permute24_new(&mut b);
        assert_eq!(a, b, "uniform state v={v:#x} diverged");
    }
    for lane in 0..24 {
        for &v in &edges {
            let mut a = [M31::ZERO; 24];
            a[lane] = M31(v);
            let mut b = a;
            permute24_old(&mut a);
            permute24_new(&mut b);
            assert_eq!(a, b, "impulse lane={lane} v={v:#x} diverged");
        }
    }

    // 2. 10,000 pseudorandom canonical states
    for t in 0..10_000usize {
        let mut a = [M31::ZERO; 24];
        for lane in &mut a {
            *lane = rand_m31(&mut rng);
        }
        let mut b = a;
        permute24_old(&mut a);
        permute24_new(&mut b);
        assert_eq!(a, b, "canonical random trial {t} diverged");
        for lane in &b {
            assert!(lane.0 < P);
        }
    }

    // 3. 1,000 pseudorandom full u32 (including non-canonical) states
    for t in 0..1_000usize {
        let mut a = [M31::ZERO; 24];
        for lane in &mut a {
            *lane = M31(splitmix64(&mut rng) as u32);
        }
        let mut b = a;
        permute24_old(&mut a);
        permute24_new(&mut b);
        assert_eq!(a, b, "non-canonical random trial {t} diverged");
    }
}

#[test]
fn pool_hash_primitives_match_statement_and_old_pool() {
    let mut rng = 0xfedc_ba98_7654_3210u64;
    const DOMAIN_NOTE_24: M31 = M31(0x4153_0003);
    const DOMAIN_DEPOSIT_SALT_24: M31 = M31(0x4153_0006);
    const PAIR_LEAF_COMPRESSION_V3_TWEAK: M31 = M31(0x4153_1006);

    for t in 0..1_000usize {
        let left = rand_digest(&mut rng);
        let right = rand_digest(&mut rng);
        let salt = rand_digest(&mut rng);
        let val = (splitmix64(&mut rng) % (P as u64)) as u32;
        let asset = rand_m31(&mut rng);

        // merkle_node_compress
        let mut st = [M31::ZERO; 24];
        st[..10].copy_from_slice(&left);
        st[10..20].copy_from_slice(&right);
        st[23] = MERKLE_NODE_COMPRESSION_V3_TWEAK;
        let mut st_old = st;
        permute24_old(&mut st_old);
        permute24_new(&mut st);
        assert_eq!(digest_from_state(&st), digest_from_state(&st_old), "node compress {t}");
        assert_eq!(digest_from_state(&st), merkle_node_compress_24(&left, &right), "node compress stmt {t}");

        // pair_leaf_compress (both occ = false and true)
        for occ in [false, true] {
            let mut st = [M31::ZERO; 24];
            st[..10].copy_from_slice(&left);
            st[10..20].copy_from_slice(&right);
            st[22] = if occ { M31(1) } else { M31::ZERO };
            st[23] = PAIR_LEAF_COMPRESSION_V3_TWEAK;
            let mut st_old = st;
            permute24_old(&mut st_old);
            permute24_new(&mut st);
            assert_eq!(digest_from_state(&st), digest_from_state(&st_old), "pair leaf {t} occ={occ}");
            assert_eq!(digest_from_state(&st), pair_leaf_compress_24(&left, &right, occ), "pair leaf stmt {t}");
        }

        // derive_deposit_salt
        let lane = (t % 8) as u8;
        let idx = splitmix64(&mut rng) % (1u64 << 20);
        let mut st = [M31::ZERO; 24];
        st[0] = M31(u32::from(lane));
        st[1] = M31(idx as u32);
        st[POSEIDON24_RATE] = DOMAIN_DEPOSIT_SALT_24;
        st[POSEIDON24_RATE + 1] = M31(2);
        let mut st_old = st;
        permute24_old(&mut st_old);
        permute24_new(&mut st);
        assert_eq!(digest_from_state(&st), digest_from_state(&st_old), "salt {t}");
        assert_eq!(digest_from_state(&st), derive_deposit_salt_24(lane, idx), "salt stmt {t}");

        // note_commitment
        let mut st = [M31::ZERO; 24];
        st[..10].copy_from_slice(&left);
        st[10..14].copy_from_slice(&salt[..4]);
        st[POSEIDON24_RATE] = DOMAIN_NOTE_24;
        st[POSEIDON24_RATE + 1] = M31(22);
        let mut st_old = st;
        permute24_old(&mut st_old);
        permute24_new(&mut st);
        for j in 0..6 {
            st[j] = st[j].add(salt[4 + j]);
            st_old[j] = st_old[j].add(salt[4 + j]);
        }
        st[6] = st[6].add(M31(val));
        st_old[6] = st_old[6].add(M31(val));
        st[7] = st[7].add(asset);
        st_old[7] = st_old[7].add(asset);
        permute24_old(&mut st_old);
        permute24_new(&mut st);
        assert_eq!(digest_from_state(&st), digest_from_state(&st_old), "note cm {t}");
        assert_eq!(digest_from_state(&st), note_commitment_24(&left, val, asset, &salt), "note cm stmt {t}");
    }

    // pair_forest_global_root
    for t in 0..200usize {
        let lanes: [Digest24; 8] = core::array::from_fn(|_| rand_digest(&mut rng));
        let compress = |a: &Digest24, b: &Digest24| {
            let mut st = [M31::ZERO; 24];
            st[..10].copy_from_slice(a);
            st[10..20].copy_from_slice(b);
            st[23] = MERKLE_NODE_COMPRESSION_V3_TWEAK;
            permute24_new(&mut st);
            digest_from_state(&st)
        };
        let l1_0 = compress(&lanes[0], &lanes[1]);
        let l1_1 = compress(&lanes[2], &lanes[3]);
        let l1_2 = compress(&lanes[4], &lanes[5]);
        let l1_3 = compress(&lanes[6], &lanes[7]);
        let l2_0 = compress(&l1_0, &l1_1);
        let l2_1 = compress(&l1_2, &l1_3);
        let root = compress(&l2_0, &l2_1);
        assert_eq!(root, pair_forest_global_root_24(&lanes), "global root {t}");
    }
}
