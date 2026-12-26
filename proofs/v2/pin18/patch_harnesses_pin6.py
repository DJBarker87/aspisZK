#!/usr/bin/env python3
"""Create the V2-PIN-6 signed-LiteSVM harness binaries from the committed V2-PIN-5 harness sources.

usage: patch_harnesses_pin6.py REPO_DOCS_V2_128 DEST_BIN_DIR

Reads  pin5/v2_pin5_{lifecycle_matrix,negative,probes,forged,chain_fixtures}.rs
Writes DEST/v2_pin6_{lifecycle_matrix,negative,probes,forged,chain_fixtures}.rs

Every `PrivateTransferPublic24 { .. }` / `WithdrawalPublic24 { .. }` literal gains `expiry_slot: u32::MAX`
(the matrix instead uses current slot + the default window). Added cases:

* lifecycle matrix: for each of the eight payments, on clones of the live state and with that payment's own
  proof: (a) clock slot = expiry + 1 must fail with PaymentExpired before any CPI and leave state unchanged,
  (b) clock slot = expiry must succeed (boundary), (c) request expiry + 1 against the proof of expiry must fail
  in the verifier and leave state unchanged.
* negative suite: tampered expiry, expired (clock past the u32 range), boundary (clock = u32::MAX) and the retired
  width-8 instruction negatives for the Pool (AS8I, AS8C, AS8D, ASQ8) and the verifier ([3,10], [3,11], ASQ8).
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from v2_pin6 import literal_sites, rep  # noqa: E402

EXPIRED_CODE = "0x4153_203Bu32"


def rename(s: str) -> str:
    s = s.replace("v2_pin5_", "v2_pin6_").replace("V2-PIN-5-CANDIDATE", "V2-PIN-6").replace("V2-PIN-5", "V2-PIN-6")
    s = s.replace("v2_pin4_lifecycle_matrix", "v2_pin6_lifecycle_matrix").replace("V2-PIN-4", "V2-PIN-6")
    return s


MATRIX_ANCHOR = (
    "        s.expire_blockhash();\n"
    "        let (cu, tx_bytes, ret_data) =\n"
    "            send_signed_tx(&mut s, &[carrier_ix.clone(), pool_ix.clone()], &[signer()], STRICT_LIMIT)?;\n"
)

MATRIX_EXPIRY = r'''        // V2-PIN-6 expiry cases on clones of the live state, with this payment's own proof.
        let expiry = stmt.payment.expiry_slot();
        let exp_protected = [master_key, ckpt0_key, lane_key, page_key, marker_key, vault_key, PAYOUT, DEST];
        let expired_code = format!("Custom({})", __CODE__);
        let verifier_cpi = format!("{} invoke [2]", VERIFIER);
        let expiry_json = {
            // (a) expired: clock slot = expiry + 1 -> PaymentExpired, no verifier CPI, state unchanged
            let mut sx = s.clone();
            sx.warp_to_slot(u64::from(expiry) + 1);
            let before: Vec<_> = exp_protected.iter().map(|k| sx.get_account(&addr(*k))).collect();
            sx.expire_blockhash();
            let r = send_signed_tx(&mut sx, &[carrier_ix.clone(), pool_ix.clone()], &[signer()], STRICT_LIMIT);
            let e = format!("{}", r.err().ok_or_else(|| anyhow!("{case_name}: expired payment accepted"))?);
            ensure!(e.contains(&expired_code) && !e.contains(&verifier_cpi), "{case_name}: expired rejection mismatch: {e}");
            let after: Vec<_> = exp_protected.iter().map(|k| sx.get_account(&addr(*k))).collect();
            ensure!(before == after, "{case_name}: expired attempt mutated state");
            // (b) boundary: clock slot == expiry is accepted
            let mut sb = s.clone();
            sb.warp_to_slot(u64::from(expiry));
            sb.expire_blockhash();
            let (cu_b, _, _) = send_signed_tx(&mut sb, &[carrier_ix.clone(), pool_ix.clone()], &[signer()], STRICT_LIMIT)
                .map_err(|e| anyhow!("{case_name}: boundary slot == expiry rejected: {e}"))?;
            ensure!(cu_b <= STRICT_LIMIT as u64, "{case_name}: boundary CU {cu_b}");
            // (c) tampered expiry: the proof was made for `expiry`, the request carries expiry + 1
            let mut tam_ix = pool_ix.clone();
            let off = 113 + 312;
            let tampered = u32::from_le_bytes(tam_ix.data[off..off + 4].try_into().unwrap()) + 1;
            tam_ix.data[off..off + 4].copy_from_slice(&tampered.to_le_bytes());
            let mut st = s.clone();
            let before: Vec<_> = exp_protected.iter().map(|k| st.get_account(&addr(*k))).collect();
            st.expire_blockhash();
            let r = send_signed_tx(&mut st, &[carrier_ix.clone(), tam_ix], &[signer()], STRICT_LIMIT);
            let e = format!("{}", r.err().ok_or_else(|| anyhow!("{case_name}: tampered expiry accepted"))?);
            ensure!(e.contains(&verifier_cpi) && !e.contains(&expired_code), "{case_name}: tampered rejection mismatch: {e}");
            let after: Vec<_> = exp_protected.iter().map(|k| st.get_account(&addr(*k))).collect();
            ensure!(before == after, "{case_name}: tampered attempt mutated state");
            println!("  [{asset_label}] expiry {case_name}: expired(slot={})=rejected PaymentExpired, boundary(slot={expiry}) ok CU={cu_b}, tampered(+1)=rejected by verifier", u64::from(expiry) + 1);
            serde_json::json!({"expiry_slot": expiry, "expired_rejected_payment_expired": true, "boundary_slot_equals_expiry_ok": true, "boundary_cu": cu_b, "tampered_expiry_rejected_by_verifier": true, "state_unchanged": true})
        };
'''.replace("__CODE__", EXPIRED_CODE)


def patch_matrix(s: str) -> str:
    s = literal_sites(s)
    s = s.replace(
        "expiry_slot: u32::MAX,",
        "expiry_slot: aspis_statement::pool_v1::f5w24_types::expiry_slot_after_24(150, aspis_statement::pool_v1::f5w24_types::DEFAULT_EXPIRY_WINDOW_SLOTS_24),",
    )
    s = rep(s, MATRIX_ANCHOR, MATRIX_EXPIRY + MATRIX_ANCHOR, "matrix expiry anchor")
    s = rep(
        s,
        '            "proof_sha256": proof_sha,\n            "replay_unchanged": true\n',
        '            "proof_sha256": proof_sha,\n            "replay_unchanged": true,\n            "expiry": expiry_json\n',
        "matrix json",
    )
    return rename(s)


NEG_ANCHOR = "        // 7a-8 (B3): Positive real-verifier PrivateTransfer control on cloned state (kills REF_M06 / B3V06a Block 33 occ=0 on Transfer).\n"

NEG_BLOCK = r'''        // V2-PIN-6: payment expiry and retired width-8 instruction negatives (real verifier, real proof of `pub_t`).
        {
            let expired_code = format!("Custom({})", __CODE__);
            let verifier_cpi = format!("{} invoke [2]", VERIFIER);
            // Tampered expiry: the proof is bound to expiry_slot = u32::MAX; the request carries u32::MAX - 1.
            let mut tampered = pub_t;
            tampered.expiry_slot = pub_t.expiry_slot - 1;
            let ix = build_fg_tr_ix(PaymentPublic24::PrivateTransfer(tampered));
            let err = log.record_neg_multi("asq2_expiry_tampered_after_proving_rejected", &mut s, &[&payer], &[t_carrier_ix.clone(), ix], &fg_prot)?;
            ensure!(err.contains(&verifier_cpi) && !err.contains(&expired_code), "tampered expiry must be rejected by the verifier, got: {err}");
            // Expired: clock slot 2^32 exceeds every u32 expiry (here u32::MAX).
            {
                let mut sx = s.clone();
                sx.warp_to_slot(1u64 << 32);
                let ix = build_fg_tr_ix(PaymentPublic24::PrivateTransfer(pub_t));
                let err = log.record_neg_multi("asq2_expiry_clock_past_u32_range_rejected", &mut sx, &[&payer], &[t_carrier_ix.clone(), ix], &fg_prot)?;
                ensure!(err.contains(&expired_code) && !err.contains(&verifier_cpi), "expired payment must be rejected before the verifier CPI, got: {err}");
            }
            // Boundary: clock slot == expiry (u32::MAX) is accepted.
            {
                let mut sx = s.clone();
                sx.warp_to_slot(u64::from(u32::MAX));
                let ix = build_fg_tr_ix(PaymentPublic24::PrivateTransfer(pub_t));
                let cu = send_signed_multi(&mut sx, &[&payer], &[t_carrier_ix.clone(), ix])
                    .map_err(|e| anyhow!("boundary slot == expiry rejected: {e}"))?;
                log.record_pos("asq2_expiry_clock_equals_expiry_ok", cu);
            }
            // Retired width-8 instructions, Pool: the magic of the retired instruction on an otherwise valid body.
            let invalid = "InvalidInstructionData";
            let mut retired_pool: Vec<(&str, Instruction)> = Vec::new();
            {
                let mut ix = build_fg_tr_ix(PaymentPublic24::PrivateTransfer(pub_t));
                ix.data[..4].copy_from_slice(b"ASQ8");
                retired_pool.push(("retired_pool_asq8_rejected", ix));
                let mut ix = base_sol_init.clone();
                ix.data[..4].copy_from_slice(b"AS8I");
                retired_pool.push(("retired_pool_as8i_rejected", ix));
                let mut ix = make_ckpt_ix(ckpt0);
                ix.data[..4].copy_from_slice(b"AS8C");
                retired_pool.push(("retired_pool_as8c_rejected", ix));
                let lpk = sol_lanes[0];
                let p0 = pool_v1_root_page_address(&POOL, &lpk, 0).0;
                let mut ix = Instruction {
                    program_id: addr(POOL),
                    accounts: vec![
                        meta(sol_master, false, false),
                        meta(lpk, false, true),
                        meta(p0, false, true),
                        meta(payer_pk, true, true),
                        meta(sol_vault, false, true),
                        meta(SYSTEM, false, false),
                    ],
                    data: encode_pair_forest_deposit_w24_instruction(&fg_ok, 1, 0, 1)?.to_vec(),
                };
                ix.data[..4].copy_from_slice(b"AS8D");
                retired_pool.push(("retired_pool_as8d_rejected", ix));
            }
            for (name, ix) in retired_pool {
                let err = log.record_neg_multi(name, &mut s, &[&payer], &[ix], &fg_prot)?;
                ensure!(err.contains(invalid) && !err.contains(&verifier_cpi), "{name}: expected InvalidInstructionData, got {err}");
            }
            // Retired width-8 instructions, verifier: stage-1 tags [3,10] and [3,11], and ASQ8, called directly.
            for (name, data) in [
                ("retired_verifier_stage1_3_10_rejected", vec![3u8, 10]),
                ("retired_verifier_stage1_3_11_rejected", vec![3u8, 11]),
                ("retired_verifier_asq8_rejected", {
                    let mut d = b"ASQ8".to_vec();
                    d.extend_from_slice(&[0u8; 429 - 4]);
                    d
                }),
            ] {
                let ix = Instruction {
                    program_id: addr(VERIFIER),
                    accounts: vec![meta(PROOF_KEY, false, false), meta(VCHECK, false, false), meta(sol_master, false, false)],
                    data,
                };
                let err = log.record_neg_multi(name, &mut s, &[&payer], &[ix], &fg_prot)?;
                ensure!(err.contains(invalid), "{name}: expected InvalidInstructionData, got {err}");
            }
        }
'''.replace("__CODE__", EXPIRED_CODE)


def patch_negative(s: str) -> str:
    s = literal_sites(s)
    s = rep(s, NEG_ANCHOR, NEG_BLOCK + NEG_ANCHOR, "negative anchor")
    return rename(s)


def patch_plain(s: str) -> str:
    return rename(literal_sites(s))


def main() -> None:
    docs = Path(sys.argv[1]).resolve()
    dest = Path(sys.argv[2]).resolve()
    dest.mkdir(parents=True, exist_ok=True)
    plan = {
        "v2_pin5_lifecycle_matrix.rs": ("v2_pin6_lifecycle_matrix.rs", patch_matrix),
        "v2_pin5_negative.rs": ("v2_pin6_negative.rs", patch_negative),
        "v2_pin5_probes.rs": ("v2_pin6_probes.rs", patch_plain),
        "v2_pin5_forged.rs": ("v2_pin6_forged.rs", patch_plain),
        "v2_pin5_chain_fixtures.rs": ("v2_pin6_chain_fixtures.rs", patch_plain),
    }
    for src, (name, fn) in plan.items():
        s = (docs / "pin5" / src).read_text()
        t = fn(s)
        (dest / name).write_text(t)
        print("wrote", dest / name, len(t))


if __name__ == "__main__":
    main()
