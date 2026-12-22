//! Native verifier and mutation rejection harness for Aspis V2-PIN-5R.
//!
//! Reads the recorded V2-PIN-5 linked-chain transfer and withdrawal proofs
//! (65,372 bytes each) and their public statements (2,037 bytes each), checks
//! acceptance with `aspis_r1_cost_probe::f5w24_one_tx::verify_unobserved`,
//! times 31 verification runs per proof, and verifies that tampered statements,
//! non-canonical field limbs, truncated/extended inputs, downgrade headers, and
//! bit flips in every wire-format section are rejected.

use aspis_core::field::{M31, P};
use aspis_core::Digest32;
use aspis_r1_cost_probe::f5w24_format::{
    slot_offset, C1_LEAF_BYTES, C2_LEAF_BYTES, OFF_CERTIFICATE, OFF_FINAL, OFF_FOLDED_ROOT,
    OFF_GEOMETRY, OFF_HEADER, OFF_INACTIVE, OFF_OOD, OFF_OPENINGS, OFF_ROUND0, OFF_ROUND1,
    OFF_SEMANTIC, PROOF_BYTES, SEMANTIC_PREFIX_BYTES,
};
use aspis_r1_cost_probe::f5w24_one_tx::verify_unobserved;
use aspis_statement::pool_v1::f5w24_types::{
    IncrementalMerkleTree24, PairForestTerminalStatement24, PairLatePublicStatement24,
    PairLiveSnapshot24, PairVerifiedAfterstate24, PaymentPublic24, PAYMENT_STATEMENT_24_BYTES,
    TREE_STATE_24_BYTES,
};
use std::env;
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::time::Instant;

const STATEMENT_MAGIC: &[u8; 8] = b"ASF24V01";
const STATEMENT_BYTES: usize = 8 + PAYMENT_STATEMENT_24_BYTES + 1 + 8 + 8 + 2 * TREE_STATE_24_BYTES;

// Self-contained FIPS 180-4 SHA-256 so this harness compiles offline with zero external crates.
const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

struct Sha256State {
    h: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Sha256State {
    fn new() -> Self {
        Self {
            h: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for (i, slot) in w[..16].iter_mut().enumerate() {
            let b = &block[i * 4..i * 4 + 4];
            *slot = u32::from_be_bytes([b[0], b[1], b[2], b[3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        self.h[0] = self.h[0].wrapping_add(a);
        self.h[1] = self.h[1].wrapping_add(b);
        self.h[2] = self.h[2].wrapping_add(c);
        self.h[3] = self.h[3].wrapping_add(d);
        self.h[4] = self.h[4].wrapping_add(e);
        self.h[5] = self.h[5].wrapping_add(f);
        self.h[6] = self.h[6].wrapping_add(g);
        self.h[7] = self.h[7].wrapping_add(h);
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_len += data.len() as u64;
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                self.compress(&block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let block: [u8; 64] = data[..64].try_into().unwrap();
            self.compress(&block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn finalize(mut self, out: &mut [u8; 32]) {
        let bit_len = self.total_len * 8;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            self.buf[self.buf_len..64].fill(0);
            let block = self.buf;
            self.compress(&block);
            self.buf_len = 0;
        }
        self.buf[self.buf_len..56].fill(0);
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        self.compress(&block);
        for (i, word) in self.h.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
    }
}

fn sha256_bytes(bytes: &[u8]) -> [u8; 32] {
    let mut s = Sha256State::new();
    s.update(bytes);
    let mut out = [0u8; 32];
    s.finalize(&mut out);
    out
}

#[derive(Clone, Copy)]
struct HostSha256;

impl Digest32 for HostSha256 {
    fn digest(&self, inputs: &[&[u8]]) -> [u8; 32] {
        let mut out = [0u8; 32];
        self.digest_into(inputs, &mut out);
        out
    }

    fn digest_into(&self, inputs: &[&[u8]], out: &mut [u8; 32]) {
        let mut s = Sha256State::new();
        for part in inputs {
            s.update(part);
        }
        s.finalize(out);
    }
}

fn sha256_hex(bytes: &[u8]) -> String {
    let d = sha256_bytes(bytes);
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn decode_statement(bytes: &[u8]) -> Result<PairForestTerminalStatement24, &'static str> {
    if bytes.len() != STATEMENT_BYTES || &bytes[0..8] != STATEMENT_MAGIC {
        return Err("statement length or magic");
    }
    let mut off = 8;
    let payment = PaymentPublic24::decode(&bytes[off..off + PAYMENT_STATEMENT_24_BYTES])
        .map_err(|_| "payment decode")?;
    off += PAYMENT_STATEMENT_24_BYTES;
    let output_lane = bytes[off];
    off += 1;
    let checkpoint_sequence = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let live_sequence = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let live_tree = IncrementalMerkleTree24::decode(&bytes[off..off + TREE_STATE_24_BYTES])
        .map_err(|_| "live tree decode")?;
    off += TREE_STATE_24_BYTES;
    let candidate_afterstate =
        PairVerifiedAfterstate24::decode(&bytes[off..off + TREE_STATE_24_BYTES])
            .map_err(|_| "afterstate decode")?;
    let stmt = PairForestTerminalStatement24 {
        payment,
        transition: PairLatePublicStatement24 {
            live_snapshot: PairLiveSnapshot24 {
                pool: payment.pool(),
                deployment_domain: payment.deployment_domain(),
                sequence: live_sequence,
                next_pair_index: live_tree.next_leaf_index,
                current_root: live_tree.root,
                frontier: live_tree.frontier,
            },
            candidate_afterstate,
            output_lane,
            checkpoint_sequence,
        },
    };
    stmt.validate().map_err(|_| "statement validate")?;
    Ok(stmt)
}

fn bump_m31(x: M31) -> M31 {
    M31((x.0 + 1) % P)
}

fn verify_one(
    label: &str,
    stmt_bytes: &[u8],
    proof: &[u8],
    other_stmt: &PairForestTerminalStatement24,
    expected_proof_sha: &str,
    expected_stmt_sha: &str,
) -> Result<(u128, usize, usize), String> {
    if proof.len() != PROOF_BYTES || PROOF_BYTES != 65_372 {
        return Err(format!("{label}: unexpected proof length {}", proof.len()));
    }
    let got_proof_sha = sha256_hex(proof);
    if got_proof_sha != expected_proof_sha {
        return Err(format!(
            "{label}: proof SHA-256 mismatch: {got_proof_sha} != {expected_proof_sha}"
        ));
    }
    let got_stmt_sha = sha256_hex(stmt_bytes);
    if got_stmt_sha != expected_stmt_sha {
        return Err(format!(
            "{label}: statement SHA-256 mismatch: {got_stmt_sha} != {expected_stmt_sha}"
        ));
    }
    let stmt = decode_statement(stmt_bytes)
        .map_err(|e| format!("{label}: failed to decode valid statement: {e}"))?;
    verify_unobserved(&stmt, proof, HostSha256)
        .map_err(|e| format!("{label}: valid proof rejected: {e:?}"))?;

    // Check statement decoder rejects malformed / non-canonical statement encodings.
    let mut stmt_bad_count = 0usize;
    let check_stmt_rej = |mut_bytes: &[u8], name: &str, cnt: &mut usize| -> Result<(), String> {
        if decode_statement(mut_bytes).is_ok() {
            return Err(format!("{label}: statement decoder accepted {name}"));
        }
        *cnt += 1;
        Ok(())
    };
    check_stmt_rej(&stmt_bytes[..stmt_bytes.len() - 1], "truncated statement", &mut stmt_bad_count)?;
    let mut bad_magic = stmt_bytes.to_vec();
    bad_magic[7] ^= 1;
    check_stmt_rej(&bad_magic, "bad statement magic", &mut stmt_bad_count)?;
    let mut bad_limb = stmt_bytes.to_vec();
    // Offset 8 (magic) + 84 (anchor_root start in PaymentPublic24) = 92; write P (non-canonical).
    bad_limb[92..96].copy_from_slice(&P.to_le_bytes());
    check_stmt_rej(&bad_limb, "non-canonical anchor_root limb", &mut stmt_bad_count)?;
    let mut bad_after_limb = stmt_bytes.to_vec();
    // Live tree ends at STATEMENT_BYTES - TREE_STATE_24_BYTES; root starts 8 bytes into afterstate.
    let after_root_off = STATEMENT_BYTES - TREE_STATE_24_BYTES + 8;
    bad_after_limb[after_root_off..after_root_off + 4].copy_from_slice(&P.to_le_bytes());
    check_stmt_rej(&bad_after_limb, "non-canonical afterstate root limb", &mut stmt_bad_count)?;

    // Check verifier rejects tampered statements (decoded structs with valid canonical limbs).
    let check_ver_rej =
        |s: &PairForestTerminalStatement24, p: &[u8], name: &str, cnt: &mut usize| -> Result<(), String> {
            if verify_unobserved(s, p, HostSha256).is_ok() {
                return Err(format!("{label}: verifier accepted tampered input: {name}"));
            }
            *cnt += 1;
            Ok(())
        };

    check_ver_rej(other_stmt, proof, "swapped statement", &mut stmt_bad_count)?;

    let mut s_fee = stmt;
    match &mut s_fee.payment {
        PaymentPublic24::PrivateTransfer(p) => p.fee_amount = p.fee_amount.wrapping_add(1),
        PaymentPublic24::Withdrawal(p) => p.fee_amount = p.fee_amount.wrapping_add(1),
    }
    check_ver_rej(&s_fee, proof, "statement fee +1", &mut stmt_bad_count)?;

    let mut s_root = stmt;
    match &mut s_root.payment {
        PaymentPublic24::PrivateTransfer(p) => p.anchor_root[0] = bump_m31(p.anchor_root[0]),
        PaymentPublic24::Withdrawal(p) => p.anchor_root[0] = bump_m31(p.anchor_root[0]),
    }
    check_ver_rej(&s_root, proof, "statement anchor_root[0] +1", &mut stmt_bad_count)?;

    let mut s_nf = stmt;
    match &mut s_nf.payment {
        PaymentPublic24::PrivateTransfer(p) => p.nullifier[0] = bump_m31(p.nullifier[0]),
        PaymentPublic24::Withdrawal(p) => p.nullifier[0] = bump_m31(p.nullifier[0]),
    }
    check_ver_rej(&s_nf, proof, "statement nullifier[0] +1", &mut stmt_bad_count)?;

    let mut s_lane = stmt;
    s_lane.transition.output_lane ^= 1;
    check_ver_rej(&s_lane, proof, "statement output_lane ^1", &mut stmt_bad_count)?;

    let mut s_next_root = stmt;
    s_next_root.transition.candidate_afterstate.next_root[0] =
        bump_m31(s_next_root.transition.candidate_afterstate.next_root[0]);
    check_ver_rej(&s_next_root, proof, "statement next_root[0] +1", &mut stmt_bad_count)?;

    let mut s_idx = stmt;
    s_idx.transition.live_snapshot.next_pair_index += 1;
    s_idx.transition.candidate_afterstate.next_pair_index += 1;
    check_ver_rej(&s_idx, proof, "statement next_pair_index +1", &mut stmt_bad_count)?;

    let mut s_seq = stmt;
    s_seq.transition.checkpoint_sequence += 1;
    check_ver_rej(&s_seq, proof, "statement checkpoint_sequence +1", &mut stmt_bad_count)?;

    // Check proof byte / shape / canonicality mutations across every wire section.
    let mut proof_bad_count = 0usize;
    check_ver_rej(&stmt, &proof[..PROOF_BYTES - 1], "truncated proof", &mut proof_bad_count)?;
    let mut extended = proof.to_vec();
    extended.push(0);
    check_ver_rej(&stmt, &extended, "extended proof", &mut proof_bad_count)?;

    // Downgrade header magic ASPIS5F5 -> ASPIS5F4 (V2-PIN-4 header).
    let mut pin4_hdr = proof.to_vec();
    assert_eq!(&pin4_hdr[..8], b"ASPIS5F5");
    pin4_hdr[7] = b'4';
    check_ver_rej(&stmt, &pin4_hdr, "PIN-4 downgrade magic ASPIS5F4", &mut proof_bad_count)?;

    // Exact sem_prefix offsets (see f5w24_verify.rs / f5w24_format.rs):
    //   c1_root: [0..32], rows 0..=3: [32..52], row 4 header: [52..57], c2_root: [57..89],
    //   rows 5..=15: [89..144], row 16 header: [144..149], mask_sum: [149..169],
    //   row 17 (round 0) header: [169..174], payload: [174..714].
    let flip_offsets: &[(&str, usize)] = &[
        ("header magic", OFF_HEADER),
        ("header variant tag", OFF_HEADER + 8),
        ("header reserved byte", OFF_HEADER + 9),
        ("semantic c1_root", OFF_SEMANTIC + 5),
        ("semantic c2_root", OFF_SEMANTIC + 57 + 5),
        ("semantic mask_sum", OFF_SEMANTIC + 149 + 5),
        ("semantic round 0 coeff", OFF_SEMANTIC + 174 + 5),
        ("semantic terminal claims", OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES - 20),
        ("ood endpoints", OFF_OOD),
        ("inactive evaluation", OFF_INACTIVE),
        ("fold round 0", OFF_ROUND0),
        ("folded root", OFF_FOLDED_ROOT),
        ("fold round 1", OFF_ROUND1),
        ("final evaluations", OFF_FINAL),
        ("opening c1 leaf", OFF_OPENINGS),
        ("opening c2 leaf", OFF_OPENINGS + C1_LEAF_BYTES),
        ("opening folded leaf", OFF_OPENINGS + C1_LEAF_BYTES + C2_LEAF_BYTES + 64),
        ("merkle slot 0 node", slot_offset(0)),
        ("merkle slot 1 node", slot_offset(1)),
        ("merkle slot 2 node", slot_offset(2)),
        ("certificate", OFF_CERTIFICATE),
        ("geometry first byte", OFF_GEOMETRY),
        ("geometry last byte", PROOF_BYTES - 1),
    ];
    let mut buf = proof.to_vec();
    for (name, off) in flip_offsets {
        buf[*off] ^= 1;
        check_ver_rej(&stmt, &buf, name, &mut proof_bad_count)?;
        buf[*off] ^= 1;
    }

    // Non-canonical M31 limb (>= P) inside OOD endpoints and inside semantic mask_sum.
    let mut noncanon_ood = proof.to_vec();
    noncanon_ood[OFF_OOD..OFF_OOD + 4].copy_from_slice(&P.to_le_bytes());
    check_ver_rej(&stmt, &noncanon_ood, "non-canonical OOD limb == P", &mut proof_bad_count)?;

    let mut noncanon_mask = proof.to_vec();
    let mask_sum_off = OFF_SEMANTIC + 149;
    noncanon_mask[mask_sum_off..mask_sum_off + 4].copy_from_slice(&P.to_le_bytes());
    check_ver_rej(
        &stmt,
        &noncanon_mask,
        "non-canonical semantic mask_sum limb == P",
        &mut proof_bad_count,
    )?;

    // Measure median host verification time over 31 runs.
    let mut times_us = [0u128; 31];
    for slot in &mut times_us {
        let t0 = Instant::now();
        verify_unobserved(black_box(&stmt), black_box(proof), HostSha256).unwrap();
        *slot = t0.elapsed().as_micros();
    }
    times_us.sort_unstable();
    let median_us = times_us[15];

    println!(
        "PASS {label}: {PROOF_BYTES} B accepted (sha256={expected_proof_sha:.8}), \
         {stmt_bad_count} statement mutations and {proof_bad_count} proof mutations rejected, \
         host median {median_us} us (31 runs)"
    );
    Ok((median_us, stmt_bad_count, proof_bad_count))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("Usage: aspis-v2-review <chain-fixtures-dir>");
        std::process::exit(2);
    }
    let dir = Path::new(&args[1]);
    let read = |name: &str| {
        fs::read(dir.join(name)).unwrap_or_else(|e| panic!("failed reading {name}: {e}"))
    };

    let tr_proof = read("step2_transfer_A_to_R_C1.proof.bin");
    let tr_stmt_bytes = read("step2_transfer_A_to_R_C1.statement.bin");
    let wd_proof = read("step3_withdrawal_C1_to_C2.proof.bin");
    let wd_stmt_bytes = read("step3_withdrawal_C1_to_C2.statement.bin");

    let tr_stmt = decode_statement(&tr_stmt_bytes).expect("decode transfer statement");
    let wd_stmt = decode_statement(&wd_stmt_bytes).expect("decode withdrawal statement");

    let (_, tr_sm, tr_pm) = verify_one(
        "transfer (PIN-5 chain step 2, occ=0)",
        &tr_stmt_bytes,
        &tr_proof,
        &wd_stmt,
        "8434fcae4683369229630444e47140101702ef4ebbfec5c4aa0aa55b50c4a071",
        "9b7d7a95e5875a7ff52ae64d9f9b2802bce18d42f5cc41129f421e7b3ad0b0bc",
    )
    .unwrap_or_else(|e| {
        eprintln!("FAIL {e}");
        std::process::exit(1);
    });

    let (_, wd_sm, wd_pm) = verify_one(
        "withdrawal (PIN-5 chain step 3, occ=1)",
        &wd_stmt_bytes,
        &wd_proof,
        &tr_stmt,
        "ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f",
        "b547173079cf496291d996b6fc7d08e73d9c7561e7d32b709783d9b7f3d4b4dd",
    )
    .unwrap_or_else(|e| {
        eprintln!("FAIL {e}");
        std::process::exit(1);
    });

    println!(
        "PASS total mutations rejected: {} ({} statement, {} proof across 2 PIN-5 proofs)",
        tr_sm + wd_sm + tr_pm + wd_pm,
        tr_sm + wd_sm,
        tr_pm + wd_pm
    );
}
