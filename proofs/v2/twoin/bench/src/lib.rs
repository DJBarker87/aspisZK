//! Compute-unit micro-benchmarks for the two-input feasibility study.
//!
//! Each section runs on pseudo-random canonical field elements (compute units do not depend on the
//! values) and is bracketed by `sol_log_compute_units`. The driver subtracts the cost of an empty
//! bracket. Sections:
//!   1  empty bracket
//!   2  pinned copy check: Selectors24::boxed_at_point (6+4 coordinates) and evaluate_pair_with_selectors_24
//!   3  two-input copy check: the same code on the regenerated schedule (128 blocks)
//!   4  final-message evaluation and equality tables at the pinned size (64 entries, 6 variables)
//!   5  the same at the doubled trace size (128 entries, 7 variables)
extern crate alloc;
use alloc::vec::Vec;
use aspis_core::field::quintic::{DenseDot, Prepared, Quintic as F};
use solana_program::{account_info::AccountInfo, entrypoint, entrypoint::ProgramResult, log::sol_log_compute_units, msg, pubkey::Pubkey};

#[path = "../gen/copy_base.rs"]
mod copy_base;
#[path = "../gen/copy_twoin.rs"]
mod copy_twoin;

const P: u32 = 0x7fff_ffff;
fn rnd(s: &mut u64) -> u32 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    ((*s >> 33) as u32) % P
}
fn rf(s: &mut u64) -> F {
    F([rnd(s), rnd(s), rnd(s), rnd(s), rnd(s)])
}

#[inline(never)]
fn mark(tag: &str) {
    msg!(tag);
    sol_log_compute_units();
}

#[inline(never)]
fn field_f(bytes: &[u8], i: usize) -> F {
    let b = &bytes[20 * i..20 * i + 20];
    F([
        u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
        u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
        u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
        u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
        u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
    ])
}

/// Copy of `final_message_at_g` (f5w24_one_tx.rs) with the message length as a parameter.
#[inline(never)]
fn final_message_dot<const N: usize>(msgb: &[u8], eq: &[F]) -> (F, F) {
    let mut lo = DenseDot::new();
    let mut j = 0;
    while j < N {
        lo.push(field_f(msgb, 2 * j), eq[j]);
        j += 1;
    }
    let mut hi = DenseDot::new();
    let mut j = 0;
    while j < N {
        hi.push(field_f(msgb, 2 * j + 1), eq[j]);
        j += 1;
    }
    (lo.finish(), hi.finish())
}

/// Copy of `equality_tables_f5` with the number of variables as a parameter (R even or odd).
#[inline(never)]
fn equality_tables<const R: usize>(r: &[F; R], eq: &mut Vec<F>) {
    let n0 = 4;
    let digits: [[F; 4]; 3] = core::array::from_fn(|d| {
        let (a, b) = (r[2 * d], r[2 * d + 1]);
        let ab = a.mul(b);
        [F::ONE.sub(a).sub(b).add(ab), a.sub(ab), b.sub(ab), ab]
    });
    eq[..4].copy_from_slice(&digits[0]);
    let mut n = n0;
    for b in 2..R {
        let pr = Prepared::new(r[b]);
        for j in 0..n {
            let high = pr.mul(eq[j]);
            eq[j + n] = high;
            eq[j] = eq[j].sub(high);
        }
        n *= 2;
    }
    core::hint::black_box(&digits);
}

fn entry(_p: &Pubkey, _a: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let mut s = 0x9e37_79b9_7f4a_7c15u64 ^ u64::from(data.first().copied().unwrap_or(0));
    mark("S1-begin");
    mark("S1-end");

    // 2: pinned copy check
    {
        use copy_base::*;
        let pt: [F; 10] = core::array::from_fn(|_| rf(&mut s));
        let openings: [F; 24] = core::array::from_fn(|_| rf(&mut s));
        let (h1, h2, l1, c1, l2, c2) = (rf(&mut s), rf(&mut s), rf(&mut s), rf(&mut s), rf(&mut s), rf(&mut s));
        mark("S2-begin");
        let sel = Selectors24::boxed_at_point(&pt);
        mark("S2-selectors");
        let out = evaluate_pair_with_selectors_24(&openings, h1, h2, &sel, l1, c1, l2, c2, 12345, Variant24::PrivateTransfer);
        mark("S2-evaluate");
        core::hint::black_box(&out);
    }
    // 3: two-input copy check
    {
        use copy_twoin::*;
        let pt: [F; 11] = core::array::from_fn(|_| rf(&mut s));
        let openings: [F; 24] = core::array::from_fn(|_| rf(&mut s));
        let (h1, h2, l1, c1, l2, c2) = (rf(&mut s), rf(&mut s), rf(&mut s), rf(&mut s), rf(&mut s), rf(&mut s));
        mark("S3-begin");
        let sel = Selectors24::boxed_at_point(&pt);
        mark("S3-selectors");
        let out = evaluate_pair_with_selectors_24(&openings, h1, h2, &sel, l1, c1, l2, c2, 12345, Variant24::PrivateTransfer);
        mark("S3-evaluate");
        core::hint::black_box(&out);
    }
    // 4 and 5: final message and equality tables
    {
        let mut bytes = alloc::vec![0u8; 2 * 128 * 20];
        for i in 0..bytes.len() / 4 {
            bytes[4 * i..4 * i + 4].copy_from_slice(&rnd(&mut s).to_le_bytes());
        }
        let eq64: Vec<F> = (0..64).map(|_| rf(&mut s)).collect();
        let eq128: Vec<F> = (0..128).map(|_| rf(&mut s)).collect();
        let r6: [F; 6] = core::array::from_fn(|_| rf(&mut s));
        let r7: [F; 7] = core::array::from_fn(|_| rf(&mut s));
        let mut t64 = alloc::vec![F::ZERO; 64];
        let mut t128 = alloc::vec![F::ZERO; 128];
        mark("S4-begin");
        let a = final_message_dot::<64>(&bytes, &eq64);
        mark("S4-final-message");
        equality_tables::<6>(&r6, &mut t64);
        mark("S4-equality");
        let b = final_message_dot::<128>(&bytes, &eq128);
        mark("S5-final-message");
        equality_tables::<7>(&r7, &mut t128);
        mark("S5-equality");
        core::hint::black_box((&a, &b, &t64, &t128));
    }
    Ok(())
}
entrypoint!(entry);
