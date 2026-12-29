#![allow(dead_code, unused_imports)]
//! Plonky3 0.6.1 width-24 Poseidon2 over M31 (R_F = 8, R_P = 22, d = 10, c = 10, r = 14).
//!
//! Generic collision scale for 10-limb digests is p^5 ~= 2^155.0; sponge
//! indifferentiability with capacity c = 10 also has inner collision scale p^5 ~= 2^155.0.

use aspis_core::field::{M31, P};

use crate::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK;
use crate::spend::{DOMAIN_NOTE, DOMAIN_NULLIFIER, DOMAIN_OWNER_KEY};

pub const POSEIDON24_WIDTH: usize = 24;
pub const POSEIDON24_RATE: usize = 14;
pub const POSEIDON24_CAPACITY: usize = 10;
pub const POSEIDON24_DIGEST_ELEMS: usize = 10;
pub const POSEIDON24_DIGEST_BYTES: usize = 40;
pub const POSEIDON24_ROUNDS: usize = 30;

pub type Digest24 = [M31; POSEIDON24_DIGEST_ELEMS];

pub const EXTERNAL_INITIAL_24: [[u32; 24]; 4] = [
    [0x1feaba61, 0x53224454, 0x6bceb9e2, 0x5019f9b4, 0x48726592, 0x2b22d0a8, 0x6151bbf9, 0x2f474b21, 0x2eb5f337, 0x3b645d87, 0x0942cef0, 0x65228c52, 0x78ffb30f, 0x4d2837c8, 0x0e17ac4f, 0x05546686, 0x046c06cc, 0x0b51c3b6, 0x568db763, 0x38b334e4, 0x57f5acf0, 0x19d32611, 0x77d02f4b, 0x6c82e9b8],
    [0x7148c1b6, 0x08067c75, 0x46d1e8c9, 0x30973b07, 0x20614f3b, 0x5c3ff851, 0x30503329, 0x4972e7cc, 0x02d1d8bc, 0x09d5bfa6, 0x097104c0, 0x7ba49a34, 0x4a07c2fc, 0x24c1ee69, 0x28a6ab41, 0x5d9108a0, 0x3a7851c7, 0x1dd495f9, 0x12b49ff4, 0x7bad5760, 0x5fed64c2, 0x66f5c96c, 0x7eafbd02, 0x39b3593b],
    [0x4a653b49, 0x75091dc1, 0x56e488e0, 0x1704a355, 0x745e4ff3, 0x392ef16e, 0x31e33fdf, 0x02c28c66, 0x36c3083a, 0x3104d1fa, 0x5b03cda3, 0x6641e1af, 0x37754b56, 0x396f5af9, 0x1a1a461a, 0x688e26f2, 0x6f829784, 0x1bb91d69, 0x5b788016, 0x704aa5c5, 0x0181869c, 0x41211e56, 0x0ce803a0, 0x23bff3a0],
    [0x17fb7064, 0x47317220, 0x76914b53, 0x219c1905, 0x16655528, 0x4df35544, 0x60808465, 0x3350f833, 0x03bccdc7, 0x0a87180a, 0x017a99f5, 0x6e945726, 0x15445504, 0x780533b1, 0x3b91bf38, 0x3fc77eb1, 0x4b4d960e, 0x3cd93d2e, 0x0ea4e976, 0x1d5306cc, 0x3a7ac284, 0x0ec22934, 0x4d979713, 0x51a41c65]
];

pub const EXTERNAL_FINAL_24: [[u32; 24]; 4] = [
    [0x1c662299, 0x057c955a, 0x7ab6c0f2, 0x25a6ad0a, 0x75850b58, 0x48fd3793, 0x0b4366b1, 0x0fdd0d49, 0x7db419f9, 0x49b9cc0f, 0x48949716, 0x29c35890, 0x76445485, 0x1c27d30c, 0x10aa7a3b, 0x30f34fb6, 0x6fe06435, 0x02135ecd, 0x6caaba96, 0x3eb290d0, 0x22fd8d3b, 0x768b1525, 0x5be95814, 0x523d7fe9],
    [0x55e94cec, 0x47c42e1f, 0x1aa53b5e, 0x2fd1fe7e, 0x59230e91, 0x7472da66, 0x6443f2df, 0x2d9de19d, 0x6f7f6a84, 0x77800430, 0x0f014bc8, 0x7bf3d095, 0x26afd318, 0x582561f7, 0x5ee3198c, 0x6acc0000, 0x2f315e26, 0x27cac040, 0x2595081e, 0x5963b7da, 0x7e073565, 0x6cf3f5f1, 0x09f8a3a4, 0x0da8ccfe],
    [0x60be2365, 0x7ed742f5, 0x668b8031, 0x4bb03494, 0x59019333, 0x700e2878, 0x1cc45856, 0x1d1617f7, 0x7b988da6, 0x4eb4936c, 0x78c9f87e, 0x63ce3e94, 0x7178341b, 0x45bc2f86, 0x05b775bc, 0x704b0244, 0x29eed278, 0x47f43032, 0x2127b2e5, 0x1997903f, 0x24b3ce03, 0x0c32298c, 0x7d2b6f3a, 0x17fcaa81],
    [0x72f37fef, 0x3028e7a9, 0x5edd4d96, 0x1f96583b, 0x4cd6918a, 0x14880f0e, 0x69170359, 0x173cbd33, 0x0969e7f4, 0x6e7f23ab, 0x6182ea87, 0x4dcb1f5c, 0x585fa113, 0x729cb3b6, 0x01b3a27a, 0x1ba173e7, 0x4b33bcea, 0x63d93bbb, 0x6b3fbf99, 0x6f17e9d1, 0x0c3dd8ba, 0x0bc1f9a8, 0x64d3f370, 0x465a6a18]
];

pub const INTERNAL_24: [u32; 22] = [0x22776a11, 0x5fa34268, 0x1415528d, 0x563fbd14, 0x34f45244, 0x120ea1b6, 0x261368a5, 0x27665ec1, 0x36be2805, 0x345c4784, 0x17efdcc1, 0x393e6530, 0x6da0b4b8, 0x31e5ded3, 0x675b27ac, 0x0ae88c30, 0x577841cc, 0x5fe06dec, 0x56b0691a, 0x7242de1f, 0x3c377529, 0x339b7523];

pub const INTERNAL_SHIFTS_24: [u8; 23] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
];

pub const PAIR_EMPTY_ROOTS_24: [Digest24; 21] = [
    [M31(0), M31(0), M31(0), M31(0), M31(0), M31(0), M31(0), M31(0), M31(0), M31(0)],
    [M31(2140456624), M31(1390796924), M31(1064867263), M31(276216548), M31(1808941444), M31(1858958425), M31(988092504), M31(562871015), M31(1095298031), M31(1586273709)],
    [M31(1096155146), M31(198139368), M31(230850831), M31(960138457), M31(730561717), M31(1753915815), M31(1361362705), M31(186826950), M31(2125747052), M31(1104305786)],
    [M31(864994584), M31(2019509119), M31(217643215), M31(35264065), M31(1917727334), M31(1834654775), M31(323606843), M31(1280975850), M31(967211905), M31(1142962308)],
    [M31(1790562023), M31(680375348), M31(904679172), M31(675649059), M31(623904648), M31(555817679), M31(701200975), M31(1238442664), M31(64499383), M31(1148673204)],
    [M31(1743723332), M31(609992561), M31(2076476356), M31(495490394), M31(221639164), M31(398591796), M31(489992488), M31(759249974), M31(1123601531), M31(512152680)],
    [M31(1748707230), M31(1735094754), M31(1870658641), M31(632580645), M31(1554805493), M31(1489452226), M31(1336433866), M31(760404564), M31(818668520), M31(336208955)],
    [M31(114208618), M31(443290832), M31(146938586), M31(593316034), M31(1252909589), M31(62921798), M31(1479620854), M31(1754271392), M31(116888757), M31(593958244)],
    [M31(2057770858), M31(1250847056), M31(1335641250), M31(1033338213), M31(1542427968), M31(1602336148), M31(1385863828), M31(1588908624), M31(2000450434), M31(1985859227)],
    [M31(1628448688), M31(838302947), M31(1331195960), M31(463717178), M31(1775648302), M31(674416145), M31(198375732), M31(557619997), M31(1607819863), M31(816973027)],
    [M31(1512872759), M31(1895307617), M31(524449987), M31(783946311), M31(290308768), M31(1941520207), M31(877182558), M31(2034106590), M31(338059592), M31(1366876649)],
    [M31(1136773453), M31(1717640940), M31(1457167422), M31(475397175), M31(1160877009), M31(1468413388), M31(1255415906), M31(9261778), M31(1897124224), M31(1522555211)],
    [M31(1028191208), M31(408074940), M31(2011144644), M31(888246158), M31(151291966), M31(1813528405), M31(1626873359), M31(852059728), M31(343123885), M31(694762850)],
    [M31(1010797251), M31(1210203744), M31(365301984), M31(2146631335), M31(1258669022), M31(859291987), M31(479074026), M31(389004844), M31(1831214465), M31(118127985)],
    [M31(1303842662), M31(1658991711), M31(416478424), M31(919652476), M31(1296940328), M31(173763355), M31(1605784801), M31(671824397), M31(1175070571), M31(1784695339)],
    [M31(1047943163), M31(427379836), M31(2106605532), M31(331753327), M31(1512252198), M31(1425235915), M31(661480702), M31(2095218511), M31(438011382), M31(807326545)],
    [M31(253752778), M31(505368224), M31(1527672968), M31(1229075356), M31(1047508474), M31(229725267), M31(1182419171), M31(764489251), M31(1642662831), M31(164809156)],
    [M31(717151823), M31(805081789), M31(2117763121), M31(793855561), M31(2133656776), M31(329502087), M31(564788102), M31(1233242762), M31(1526536013), M31(1063023419)],
    [M31(1410028516), M31(815094038), M31(615223247), M31(986053391), M31(1421143348), M31(1276935327), M31(1464024472), M31(1163104879), M31(546654446), M31(255379676)],
    [M31(710056504), M31(1233460882), M31(981998175), M31(355644760), M31(451055928), M31(1227352776), M31(1858038790), M31(1579515092), M31(314168576), M31(1150830150)],
    [M31(678879819), M31(1864044442), M31(1272916149), M31(82329594), M31(1937208602), M31(659792025), M31(847224557), M31(781225763), M31(2138396702), M31(1826871295)]
];

#[inline]
pub fn digest24_canonical(d: &Digest24) -> bool {
    let mut i = 0;
    while i < POSEIDON24_DIGEST_ELEMS {
        if d[i].0 >= P {
            return false;
        }
        i += 1;
    }
    true
}

#[inline]
pub fn encode_digest24_canonical(d: &Digest24) -> [u8; POSEIDON24_DIGEST_BYTES] {
    let mut out = [0u8; POSEIDON24_DIGEST_BYTES];
    let mut i = 0;
    while i < POSEIDON24_DIGEST_ELEMS {
        let bytes = d[i].0.to_le_bytes();
        out[4 * i] = bytes[0];
        out[4 * i + 1] = bytes[1];
        out[4 * i + 2] = bytes[2];
        out[4 * i + 3] = bytes[3];
        i += 1;
    }
    out
}

#[inline]
pub fn decode_digest24_canonical(bytes: &[u8; POSEIDON24_DIGEST_BYTES]) -> Result<Digest24, ()> {
    let mut out = [M31::ZERO; POSEIDON24_DIGEST_ELEMS];
    let mut i = 0;
    while i < POSEIDON24_DIGEST_ELEMS {
        let word = u32::from_le_bytes([
            bytes[4 * i],
            bytes[4 * i + 1],
            bytes[4 * i + 2],
            bytes[4 * i + 3],
        ]);
        if word >= P {
            return Err(());
        }
        out[i] = M31(word);
        i += 1;
    }
    Ok(out)
}

#[inline]
fn sbox5(x: M31) -> M31 {
    let x2 = x.mul(x);
    let x4 = x2.mul(x2);
    x4.mul(x)
}

#[inline]
fn external_linear_24(st: &mut [M31; 24]) {
    let mut g = 0;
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
    let mut col = 0;
    while col < 4 {
        let sum = st[col].0 as u64
            + st[4 + col].0 as u64
            + st[8 + col].0 as u64
            + st[12 + col].0 as u64
            + st[16 + col].0 as u64
            + st[20 + col].0 as u64;
        st[0 + col] = M31::reduce_u62(st[0 + col].0 as u64 + sum);
        st[4 + col] = M31::reduce_u62(st[4 + col].0 as u64 + sum);
        st[8 + col] = M31::reduce_u62(st[8 + col].0 as u64 + sum);
        st[12 + col] = M31::reduce_u62(st[12 + col].0 as u64 + sum);
        st[16 + col] = M31::reduce_u62(st[16 + col].0 as u64 + sum);
        st[20 + col] = M31::reduce_u62(st[20 + col].0 as u64 + sum);
        col += 1;
    }
}

#[inline]
fn internal_linear_24(st: &mut [M31; 24]) {
    let mut sum = 0u64;
    let mut i = 0;
    while i < 24 {
        sum += st[i].0 as u64;
        i += 1;
    }
    let s0 = st[0].0 as u64;
    let p_u64 = P as u64;
    st[0] = M31::reduce_u62(sum + 2 * p_u64 - 2 * s0);
    let mut lane = 1;
    while lane < 24 {
        let sh = u32::from(INTERNAL_SHIFTS_24[lane - 1]);
        st[lane] = M31::reduce_u62(sum + ((st[lane].0 as u64) << sh));
        lane += 1;
    }
}

#[inline]
fn full_round_24(st: &mut [M31; 24], rc: &[u32; 24]) {
    let mut i = 0;
    while i < 24 {
        st[i] = sbox5(st[i].add(M31(rc[i])));
        i += 1;
    }
    external_linear_24(st);
}

#[inline]
fn internal_round_24(st: &mut [M31; 24], rc: u32) {
    st[0] = sbox5(st[0].add(M31(rc)));
    internal_linear_24(st);
}

pub fn permute24(st: &mut [M31; 24]) {
    external_linear_24(st);
    let mut r = 0;
    while r < 4 {
        full_round_24(st, &EXTERNAL_INITIAL_24[r]);
        r += 1;
    }
    let mut r = 0;
    while r < 22 {
        internal_round_24(st, INTERNAL_24[r]);
        r += 1;
    }
    let mut r = 0;
    while r < 4 {
        full_round_24(st, &EXTERNAL_FINAL_24[r]);
        r += 1;
    }
}

/// Permute `st` and record the 11 post-transition states `rows[1..=11]` plus
/// the 4 quad-partial intermediate lane-0 witnesses `aux[0..4]` (for local rows 2..=5).
pub fn permute24_with_quad_trace(
    st: &mut [M31; 24],
    rows: &mut [[M31; 24]; 12],
    aux: &mut [[M31; 3]; 4],
) {
    external_linear_24(st);
    // Row 0 -> Row 1: full rounds 0, 1
    full_round_24(st, &EXTERNAL_INITIAL_24[0]);
    full_round_24(st, &EXTERNAL_INITIAL_24[1]);
    rows[1] = *st;
    // Row 1 -> Row 2: full rounds 2, 3
    full_round_24(st, &EXTERNAL_INITIAL_24[2]);
    full_round_24(st, &EXTERNAL_INITIAL_24[3]);
    rows[2] = *st;
    // Rows 2..=5 -> Rows 3..=6: four quad-partial steps (16 partial rounds)
    let mut q = 0;
    while q < 4 {
        internal_round_24(st, INTERNAL_24[4 * q]);
        aux[q][0] = st[0];
        internal_round_24(st, INTERNAL_24[4 * q + 1]);
        aux[q][1] = st[0];
        internal_round_24(st, INTERNAL_24[4 * q + 2]);
        aux[q][2] = st[0];
        internal_round_24(st, INTERNAL_24[4 * q + 3]);
        rows[3 + q] = *st;
        q += 1;
    }
    // Rows 6..=8 -> Rows 7..=9: three double-partial steps (6 partial rounds)
    let mut d = 0;
    while d < 3 {
        internal_round_24(st, INTERNAL_24[16 + 2 * d]);
        internal_round_24(st, INTERNAL_24[16 + 2 * d + 1]);
        rows[7 + d] = *st;
        d += 1;
    }
    // Row 9 -> Row 10: final full rounds 0, 1
    full_round_24(st, &EXTERNAL_FINAL_24[0]);
    full_round_24(st, &EXTERNAL_FINAL_24[1]);
    rows[10] = *st;
    // Row 10 -> Row 11: final full rounds 2, 3
    full_round_24(st, &EXTERNAL_FINAL_24[2]);
    full_round_24(st, &EXTERNAL_FINAL_24[3]);
    rows[11] = *st;
}

pub const DOMAIN_DEPOSIT_SALT: M31 = M31(0x4153_0006);
pub const DOMAIN_CHANGE_SALT: M31 = M31(0x4153_0007);
pub const DOMAIN_RECIPIENT_SALT: M31 = M31(0x4153_0008);
/// Domain tweak for pair-leaf compression (`MERKLE_NODE_COMPRESSION_V3_TWEAK + 1`).
/// Separates pair leaves from internal Merkle nodes (`0x4153_1005`) and pairs with
/// explicit `second_occupied` bit in lane 22 so every canonical commitment is valid.
pub const PAIR_LEAF_COMPRESSION_TWEAK: M31 = M31(0x4153_1006);

pub fn hash_fields_state_24(domain: M31, input: &[M31]) -> [M31; POSEIDON24_WIDTH] {
    let mut st = [M31::ZERO; 24];
    st[POSEIDON24_RATE] = domain;
    st[POSEIDON24_RATE + 1] = M31(input.len() as u32);
    if input.is_empty() {
        permute24(&mut st);
    } else {
        let mut offset = 0;
        while offset < input.len() {
            let end = core::cmp::min(offset + POSEIDON24_RATE, input.len());
            let mut lane = 0;
            while offset + lane < end {
                st[lane] = st[lane].add(input[offset + lane]);
                lane += 1;
            }
            permute24(&mut st);
            offset = end;
        }
    }
    st
}

pub fn hash_fields_24(domain: M31, input: &[M31]) -> Digest24 {
    let st = hash_fields_state_24(domain, input);
    [
        st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9],
    ]
}

pub fn derive_owner_key_24(nullifier_key: &Digest24) -> Digest24 {
    hash_fields_24(DOMAIN_OWNER_KEY, nullifier_key)
}

/// Full 24-lane final state of the width-24 nullifier sponge (`FAERIE-V2.md` §2.1).
/// Rate lanes `0..10` form the public nullifier; parallel domain-separated squeezes
/// from the full state derive mutually independent output salts (Option D1 / `B1_packed`).
pub fn derive_nullifier_state_24(nullifier_key: &Digest24, salt: &Digest24) -> [M31; 24] {
    let mut input = [M31::ZERO; 20];
    input[..10].copy_from_slice(nullifier_key);
    input[10..20].copy_from_slice(salt);
    hash_fields_state_24(DOMAIN_NULLIFIER, &input)
}

pub fn derive_nullifier_24(nullifier_key: &Digest24, salt: &Digest24) -> Digest24 {
    let st = derive_nullifier_state_24(nullifier_key, salt);
    [
        st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9],
    ]
}

/// Evaluate one domain-separated output-salt squeeze `T = permute24(S + [domain, 0^23])`.
pub fn derive_salt_state_from_nullifier_state_24(
    nf_state: &[M31; 24],
    domain: M31,
) -> [M31; 24] {
    let mut st = *nf_state;
    st[0] = st[0].add(domain);
    permute24(&mut st);
    st
}

/// Packed Option D1 (`B1_packed`) 10-limb salt slice `T[10..14] || T[0..6]` matching
/// note-commitment absorption patterns `5` (`10..14`) and `6` (`0..6`).
#[inline]
pub fn extract_packed_salt_24(st: &[M31; 24]) -> Digest24 {
    [
        st[10], st[11], st[12], st[13], st[0], st[1], st[2], st[3], st[4], st[5],
    ]
}

/// Derive Option D1 `(change_salt, recipient_salt)` from the final 24-lane nullifier state
/// via parallel domain-separated Poseidon2-24 squeezes (`DOMAIN_CHANGE_SALT`,
/// `DOMAIN_RECIPIENT_SALT`) with `T[10..14] || T[0..6]` lane extraction.
pub fn output_salts_from_state_24(st: &[M31; 24]) -> (Digest24, Digest24) {
    let chg_st = derive_salt_state_from_nullifier_state_24(st, DOMAIN_CHANGE_SALT);
    let rec_st = derive_salt_state_from_nullifier_state_24(st, DOMAIN_RECIPIENT_SALT);
    (extract_packed_salt_24(&chg_st), extract_packed_salt_24(&rec_st))
}

/// Derive Faerie Gold `(change_salt, recipient_salt)` from the spent note's `(nk, salt)`.
pub fn derive_output_salts_24(
    nullifier_key: &Digest24,
    salt: &Digest24,
) -> (Digest24, Digest24) {
    let st = derive_nullifier_state_24(nullifier_key, salt);
    output_salts_from_state_24(&st)
}

/// Valid width-24 deposit position: `lane_id < 8` and `leaf_index < 2^20`.
#[inline]
pub const fn is_valid_deposit_position_24(lane_id: u8, leaf_index: u64) -> bool {
    (lane_id as usize) < 8 && leaf_index < (1u64 << 20u32)
}

/// Deterministic public width-24 deposit salt (`FAERIE-V2.md` §2.3):
/// one width-24 Poseidon2 permutation under `DOMAIN_DEPOSIT_SALT = 0x4153_0006`.
pub fn derive_deposit_salt_24(lane_id: u8, leaf_index: u64) -> Digest24 {
    assert!(is_valid_deposit_position_24(lane_id, leaf_index));
    hash_fields_24(
        DOMAIN_DEPOSIT_SALT,
        &[M31(u32::from(lane_id)), M31(leaf_index as u32)],
    )
}

/// Width-24 note commitment: absorbs `[owner_key(10), salt(10), value(1), asset_id(1)]`
/// (22 limbs = 2 rate-14 permutations; capacity c = 10, generic collision scale p^5 ~= 2^155).
pub fn note_commitment_24(
    owner_key: &Digest24,
    value: u32,
    asset_id: M31,
    salt: &Digest24,
) -> Digest24 {
    let mut input = [M31::ZERO; 22];
    input[..10].copy_from_slice(owner_key);
    input[10..20].copy_from_slice(salt);
    input[20] = M31(value);
    input[21] = asset_id;
    hash_fields_24(DOMAIN_NOTE, &input)
}

/// Width-24 fixed-arity Merkle node compression:
/// state = `[left(10), right(10), 0, 0, 0, MERKLE_NODE_COMPRESSION_V3_TWEAK]`.
/// Domain-separated from all rate-14 sponges (which leave lane 23 zero on initial absorption).
pub fn merkle_node_compress_24(left: &Digest24, right: &Digest24) -> Digest24 {
    let mut st = [M31::ZERO; 24];
    st[..10].copy_from_slice(left);
    st[10..20].copy_from_slice(right);
    st[23] = MERKLE_NODE_COMPRESSION_V3_TWEAK;
    permute24(&mut st);
    [st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9]]
}

/// Width-24 domain-separated pair-leaf compression (`V2-PIN-5` Option B3):
/// state = `[first(10), second(10), 0, 0, second_occupied, PAIR_LEAF_COMPRESSION_TWEAK]`.
/// Single-output leaves (deposits, withdrawals) set `second = [0; 10]` and `second_occupied = false`;
/// two-output leaves (private transfers) set `second_occupied = true`.
pub fn pair_leaf_compress_24(
    first: &Digest24,
    second: &Digest24,
    second_occupied: bool,
) -> Digest24 {
    let mut st = [M31::ZERO; 24];
    st[..10].copy_from_slice(first);
    st[10..20].copy_from_slice(second);
    st[22] = if second_occupied { M31::ONE } else { M31::ZERO };
    st[23] = PAIR_LEAF_COMPRESSION_TWEAK;
    permute24(&mut st);
    [st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9]]
}

pub fn pair_forest_global_root_24(lane_roots: &[Digest24; 8]) -> Digest24 {
    let l1: [Digest24; 4] = core::array::from_fn(|i| {
        merkle_node_compress_24(&lane_roots[2 * i], &lane_roots[2 * i + 1])
    });
    let l2: [Digest24; 2] = core::array::from_fn(|i| {
        merkle_node_compress_24(&l1[2 * i], &l1[2 * i + 1])
    });
    merkle_node_compress_24(&l2[0], &l2[1])
}

/// Domain separator for split-key authentication digest `ak = H(AUTH_DOMAIN, sk)` (V2-PIN-8).
pub const AUTH_DOMAIN: M31 = M31(0x4153_0009);
/// Compression tweak for split-key owner `owner = P(nk || ak || 0 || 0 || 0 || OWNER_TWEAK)[0..10]` (V2-PIN-8).
pub const OWNER_TWEAK: M31 = M31(0x4153_1007);

/// Derive the 10-limb authentication digest `ak = H(AUTH_DOMAIN, sk)` (Aeneas-translatable).
pub fn derive_auth_key_24(auth_secret: &Digest24) -> Digest24 {
    hash_fields_24(AUTH_DOMAIN, auth_secret)
}

/// Derive the 10-limb split-key owner `P(nk || ak || 0 || 0 || 0 || OWNER_TWEAK)[0..10]` (Aeneas-translatable).
pub fn split_owner(ak: &Digest24, nk: &Digest24) -> Digest24 {
    let mut state = [M31::ZERO; 24];
    state[..10].copy_from_slice(nk);
    state[10..20].copy_from_slice(ak);
    state[23] = OWNER_TWEAK;
    permute24(&mut state);
    [
        state[0], state[1], state[2], state[3], state[4],
        state[5], state[6], state[7], state[8], state[9],
    ]
}
