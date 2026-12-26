#!/usr/bin/env python3
"""Create the V2-PIN-6 record harnesses from the V2-PIN-5 record harnesses.

usage: patch_record_pin6.py SRC_BIN_DIR DEST_BIN_DIR

Reads  SRC/v2_record_fixture.rs, SRC/v2_record_negative.rs   (the harness copies adapted for V2-PIN-5 by
       pin5/patch_harnesses_pin5.py in a scratch build directory; input hashes are checked below)
Writes DEST/v2_pin6_record_fixture.rs, DEST/v2_pin6_record_negative.rs

Changes (all assert the exact V2-PIN-5 text they replace):

record fixture
  * the statements carry expiry_slot = EXPIRY_SLOT (0x01020304, four distinct bytes);
  * the encoded statement is checked to hold the field little endian at bytes 312..315;
  * expiry mutations: each of the four bytes xor 0x01, 0x80 and 0xff (12), the values 0, 1, EXPIRY-1,
    EXPIRY+1 and u32::MAX substituted after proving (5, the first three lie before the proved expiry), and the
    four bytes of the canonical public slice flipped (4).  Every one must be rejected by the verifier.

record negative
  * Fixture::build takes the expiry slot; the four standard fixtures carry 300 (clock 150 + window 150);
    a fifth fixture, proved for expiry 100, is already expired at clock 150;
  * section D (expiry) in the Pool and adapter: expired by one slot, boundary slot == expiry, proved in the past,
    request expiry changed after proving (-1, +1, 0, u32::MAX, each byte xor 0x01/0x80/0xff), the same flips
    sent to the verifier adapter directly.  Each rejected case checks that the rejection came from the
    expected layer (PaymentExpired before the verifier CPI, or inside the verifier CPI) and that every
    protected account is unchanged.
"""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from v2_pin6 import literal_sites, rep  # noqa: E402

PIN5_INPUTS = {
    "v2_record_fixture.rs": "bb87409f4d1fb509acd9eb891711a31736881c4a6f1a1288616a69c0931d7011",
    "v2_record_negative.rs": "fb57ee50c83ad8a152f58e88bbe3bbc6542089a2515ea11b21955a241a1eab05",
}
EXPIRED_CODE = "0x4153_203Bu32"

FIXTURE_BLOCK = r'''    // 11. V2-PIN-6 expiry mutations. The four bytes at 312..316 of the statement are `expiry_slot`; the
    // statement bytes enter the transcript, so a statement whose expiry differs from the proved one is rejected.
    assert_eq!(&pay_bytes[312..316], &EXPIRY_SLOT.to_le_bytes(), "expiry_slot is not at statement bytes 312..316");
    let set_expiry = |e: u32| {
        let mut b = stmt;
        match &mut b.payment {
            PaymentPublic24::PrivateTransfer(p) => p.expiry_slot = e,
            PaymentPublic24::Withdrawal(p) => p.expiry_slot = e,
        }
        b
    };
    for byte in 0..4usize {
        for mask in [0x01u32, 0x80, 0xff] {
            let e = EXPIRY_SLOT ^ (mask << (8 * byte));
            check_rej(&proof, &set_expiry(e), &format!("expiry.byte{byte}.xor{mask:02x}"));
        }
    }
    for (label, e) in [
        ("zero", 0u32),
        ("one", 1u32),
        ("proved_minus_one", EXPIRY_SLOT - 1),
        ("proved_plus_one", EXPIRY_SLOT + 1),
        ("u32_max", u32::MAX),
    ] {
        check_rej(&proof, &set_expiry(e), &format!("expiry.value.{label}"));
    }
    // 11b. The same four bytes in the canonical public slice handed to the verifier.
    for byte in 0..4usize {
        let mut bad_pay = pay_bytes;
        bad_pay[312 + byte] ^= 1;
        tested += 1;
        let r = f5w24_one_tx::verify_unobserved_with_slices(
            &stmt,
            Some(CanonicalPublicSlices { pay_bytes: &bad_pay, live_tree_bytes: &live_tree_bytes, afterstate_bytes: &afterstate_bytes }),
            &proof,
            hash,
        );
        assert!(r.is_err(), "slices expiry byte {byte} NOT rejected");
        rejected += 1;
    }

'''


def patch_fixture(s: str) -> str:
    s = literal_sites(s)
    s = s.replace("expiry_slot: u32::MAX,", "expiry_slot: EXPIRY_SLOT,")
    s = rep(s, "fn main() {\n", "/// V2-PIN-6 fixture expiry: four distinct bytes, so that a flip of each byte is a different statement.\nconst EXPIRY_SLOT: u32 = 0x0102_0304;\n\nfn main() {\n", "fixture const")
    anchor = "    let transcript_calls = sha_calls.get() - sha_parents.get() - sha_leaves.get();\n"
    s = rep(s, anchor, FIXTURE_BLOCK + anchor, "fixture block")
    s = rep(s, "v2_record_fixture({kind}): OK | arity", "v2_record_fixture({kind}): OK | expiry_slot={EXPIRY_SLOT} | arity", "fixture println")
    return s.replace("v2_record_fixture", "v2_pin6_record_fixture")


ADAPTER_BLOCK = r'''    // The verifier adapter alone (no Pool clock check): the same flips are rejected by the verifier.
    for byte in 0..4usize {
        for mask in [0x01u8, 0x80, 0xff] {
            run_adapter(&format!("adapter_expiry_byte{byte}_xor{mask:02x}"), false, false, &|_, _| Ok(()), &|ix, _| {
                ix.data[113 + 312 + byte] ^= mask;
            })?;
        }
    }
'''

NEG_BLOCK = r'''    // ===== D. V2-PIN-6 payment expiry =====
    // Clock slot 150 in every world. Standard fixtures carry expiry 300; `fix_past` was proved for expiry 100.
    {
        let expired_code = format!("Custom({})", __CODE__);
        let verifier_cpi = format!("{} invoke [2]", VERIFIER);
        #[derive(Clone, Copy, PartialEq)]
        enum Want { Accepted, Expired, VerifierRejects }
        let mut run_exp = |name: &str, fix: &Fixture, clock: u64, want: Want, mutate_ixs: &dyn Fn(&mut Vec<Instruction>)| -> Result<()> {
            let mut s = new_world(fix, &pool_elf, &verifier_elf, &noop_elf, false)?;
            s.warp_to_slot(clock);
            let mut ixs = default_pool_ixs(fix, false)?;
            mutate_ixs(&mut ixs);
            let keys = protected_keys(fix);
            let before = snap(&s, &keys);
            let res = send_signed(&mut s, &ixs);
            let unchanged = snap(&s, &keys) == before;
            match want {
                Want::Accepted => record(name, true, res, unchanged),
                Want::Expired => {
                    let err = res.as_ref().err().cloned().unwrap_or_default();
                    ensure!(err.contains(&expired_code) && !err.contains(&verifier_cpi), "{name}: expected PaymentExpired before the verifier CPI, got {err}");
                    record(name, false, res, unchanged)
                }
                Want::VerifierRejects => {
                    let err = res.as_ref().err().cloned().unwrap_or_default();
                    ensure!(err.contains(&verifier_cpi) && !err.contains(&expired_code), "{name}: expected rejection inside the verifier CPI, got {err}");
                    record(name, false, res, unchanged)
                }
            }
        };
        let set_expiry = |ixs: &mut Vec<Instruction>, e: u32| ixs[1].data[113 + 312..113 + 316].copy_from_slice(&e.to_le_bytes());
        run_exp("pool_expiry_boundary_clock_equals_expiry_ok", &fix_spl, 300, Want::Accepted, &|_| {})?;
        run_exp("pool_expiry_boundary_clock_equals_expiry_ok_sol", &fix_sol, 300, Want::Accepted, &|_| {})?;
        run_exp("pool_expiry_expired_by_one_slot", &fix_spl, 301, Want::Expired, &|_| {})?;
        run_exp("pool_expiry_expired_by_one_slot_sol", &fix_sol, 301, Want::Expired, &|_| {})?;
        run_exp("pool_expiry_expired_far_future_clock", &fix_spl, u64::from(u32::MAX), Want::Expired, &|_| {})?;
        run_exp("pool_expiry_proved_in_the_past", &fix_past, 150, Want::Expired, &|_| {})?;
        run_exp("pool_expiry_request_zero_after_proving", &fix_spl, 150, Want::Expired, &|ixs| set_expiry(ixs, 0))?;
        run_exp("pool_expiry_request_minus_one_after_proving", &fix_spl, 150, Want::VerifierRejects, &|ixs| set_expiry(ixs, 299))?;
        run_exp("pool_expiry_request_plus_one_after_proving", &fix_spl, 150, Want::VerifierRejects, &|ixs| set_expiry(ixs, 301))?;
        run_exp("pool_expiry_request_u32_max_after_proving", &fix_spl, 150, Want::VerifierRejects, &|ixs| set_expiry(ixs, u32::MAX))?;
        for byte in 0..4u32 {
            for mask in [0x01u32, 0x80, 0xff] {
                let e = 300u32 ^ (mask << (8 * byte));
                // A flip that lands before the clock slot (300 ^ 0x100 = 44) is already expired and stops at the clock check;
                // every other flip reaches the verifier.
                let want = if e < 150 { Want::Expired } else { Want::VerifierRejects };
                run_exp(&format!("pool_expiry_byte{byte}_xor{mask:02x}_after_proving"), &fix_spl, 150, want, &|ixs| set_expiry(ixs, e))?;
            }
        }
    }

'''.replace("__CODE__", EXPIRED_CODE)


def patch_negative(s: str) -> str:
    s = rep(
        s,
        "fn build(cache_dir: &Path, native: bool, fee: u32, initial_leaves: usize, seed: u64, tag: &str) -> Result<Self> {",
        "fn build(cache_dir: &Path, native: bool, fee: u32, initial_leaves: usize, seed: u64, tag: &str, expiry_slot: u32) -> Result<Self> {",
        "build signature",
    )
    s = literal_sites(s).replace("expiry_slot: u32::MAX,", "expiry_slot,")
    for old, new in [
        ('false, 37, 5, 0x24_00_01_37, "spl5")?;', 'false, 37, 5, 0x24_00_01_37, "spl5", 300)?;'),
        ('true, 37, 5, 0x24_01_01_37, "sol5")?;', 'true, 37, 5, 0x24_01_01_37, "sol5", 300)?;'),
        ('false, 37, 0, 0x24_00_02_00, "gen0")?;', 'false, 37, 0, 0x24_00_02_00, "gen0", 300)?;'),
        ('false, 37, 127, 0x24_00_02_7f, "rol127")?;', 'false, 37, 127, 0x24_00_02_7f, "rol127", 300)?;\n    // Same notes as spl5, proved for an expiry slot (100) that is already past at clock slot 150.\n    let fix_past = Fixture::build(&cache_dir, false, 37, 5, 0x24_00_01_37, "spl5past", 100)?;'),
    ]:
        s = rep(s, old, new, f"build call {new[:30]}")
    anchor = "    // Helper for Pool settlement negative tests\n"
    s = rep(s, anchor, ADAPTER_BLOCK + "\n" + anchor, "adapter expiry block")
    anchor = "    let total = records.len();\n"
    s = rep(s, anchor, NEG_BLOCK + anchor, "negative block")
    s = rep(s, '"adapter_payment_nonzero_pad_312"', '"adapter_payment_expiry_byte0_set_1"', "pad test rename")
    s = rep(
        s,
        "    // Item 3d: nonzero PaymentPublic24 trailing padding [312..316] (f5w24_types.rs:421, r1_pool_adapter_w24.rs:515)\n",
        "    // Item 3d (V2-PIN-6): the four bytes [312..316] are `expiry_slot`, no longer padding; setting byte 312 to 1 changes\n"
        "    // the expiry and the verifier rejects the statement (the V2-PIN-5 form of this test rejected a nonzero pad).\n",
        "pad comment",
    )
    return s.replace("f5h_negative <", "v2_pin6_record_negative <")


def main() -> None:
    src, dest = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    dest.mkdir(parents=True, exist_ok=True)
    for name, want in PIN5_INPUTS.items():
        got = hashlib.sha256((src / name).read_bytes()).hexdigest()
        if got != want:
            raise SystemExit(f"{name}: input sha256 {got} is not the V2-PIN-5 harness copy {want}")
    for name, fn, out in [
        ("v2_record_fixture.rs", patch_fixture, "v2_pin6_record_fixture.rs"),
        ("v2_record_negative.rs", patch_negative, "v2_pin6_record_negative.rs"),
    ]:
        t = fn((src / name).read_text())
        (dest / out).write_text(t)
        print("wrote", dest / out, len(t))


if __name__ == "__main__":
    main()
