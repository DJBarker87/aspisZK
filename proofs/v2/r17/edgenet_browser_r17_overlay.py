#!/usr/bin/env python3
"""Edgenet ML-DSA-44 v2 companion overlay on top of Client R17 + edgenet_browser_pq_overlay.py.

Adapts Client R17's Kora gateway and self-submission transaction builders in `v2-browser-wallet`
from Solana Transaction V1 (Ed25519) to Solana Transaction V2 (`0x82`, SIMD-0385 split layout,
SIMD-0759 ML-DSA-44 typed signatures, 4,200-byte upload chunks, 8,192-byte wire cap) so the
browser wallet runs Automatic Kora transfers, withdrawals, and relayer-down self-submission
end to end on Edgenet using 100% ML-DSA-44 signatures.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise RuntimeError(f"anchor {label!r}: expected 1 occurrence, found {n}")
    return text.replace(old, new, 1)


def apply(root: Path, wasm_integrity: str | None = None) -> None:
    bw = root / "v2-browser-wallet"

    # 1. self_submit_v1.rs: use Solana v2 (0x82) + ML-DSA-44 (0x01) + 4,200 B chunks
    ss = bw / "src/self_submit_v1.rs"
    t = ss.read_text()
    t = once(
        t,
        "pub const UPLOAD_WRITE_CHUNK: usize = 3600;",
        "pub const UPLOAD_WRITE_CHUNK: usize = 4200;",
        "self_submit_v1 chunk size 4200",
    )
    t = once(
        t,
        """pub fn build_and_sign_v1_tx(
    ixs: &[Instruction],
    payer_seed: &[u8; 32],
    blockhash: [u8; 32],
    cu_limit: u32,
) -> Result<(Vec<u8>, String), String> {
    let sk = SigningKey::from_bytes(payer_seed);
    let payer_pk = Pubkey::new_from_array(sk.verifying_key().to_bytes());
    let msg = compile_v1_message(ixs, payer_pk, blockhash, cu_limit)?;
    let raw_msg = msg.serialize();
    let sig_bytes = sk.sign(&raw_msg).to_bytes();
    let sig_b58 = bs58_encode(&sig_bytes);
    let tx = VersionedTransaction {
        signatures: vec![V1Signature::from(sig_bytes)],
        message: msg,
    };
    tx.sanitize()
        .map_err(|e| format!("v1 tx sanitize failed: {e:?}"))?;
    let wire = wincode::serialize(&tx).map_err(|e| format!("v1 wire serialize failed: {e:?}"))?;
    if wire.len() > MAX_V1_WIRE_BYTES {
        return Err(format!("v1 wire {} > {MAX_V1_WIRE_BYTES}", wire.len()));
    }
    Ok((wire, sig_b58))
}

pub fn build_unsigned_v1_tx(
    ixs: &[Instruction],
    payer_pk: Pubkey,
    blockhash: [u8; 32],
    cu_limit: u32,
) -> Result<Vec<u8>, String> {
    let msg = compile_v1_message(ixs, payer_pk, blockhash, cu_limit)?;
    let tx = VersionedTransaction {
        signatures: vec![V1Signature::from([0u8; 64])],
        message: msg,
    };
    tx.sanitize()
        .map_err(|e| format!("v1 unsigned tx sanitize failed: {e:?}"))?;
    let wire = wincode::serialize(&tx).map_err(|e| format!("v1 wire serialize failed: {e:?}"))?;
    if wire.len() > MAX_V1_WIRE_BYTES {
        return Err(format!("v1 wire {} > {MAX_V1_WIRE_BYTES}", wire.len()));
    }
    Ok(wire)
}""",
        """fn with_cu_limit(ixs: &[Instruction], cu_limit: u32) -> Vec<Instruction> {
    let mut out = Vec::with_capacity(ixs.len() + 1);
    let mut data = [0u8; 5];
    data[0] = 2u8;
    data[1..5].copy_from_slice(&cu_limit.to_le_bytes());
    out.push(Instruction {
        program_id: solana_program::pubkey!("ComputeBudget111111111111111111111111111111"),
        accounts: vec![],
        data: data.to_vec(),
    });
    out.extend_from_slice(ixs);
    out
}

pub fn build_and_sign_v1_tx(
    ixs: &[Instruction],
    payer_seed: &[u8; 32],
    blockhash: [u8; 32],
    cu_limit: u32,
) -> Result<(Vec<u8>, String), String> {
    let key = crate::pq_v2::MlDsa44Key::from_bytes(payer_seed);
    let full = with_cu_limit(ixs, cu_limit);
    let (wire, _msg, txid) = crate::pq_v2::build_signed_v2_wire(&full, &[&key], blockhash)?;
    Ok((wire, txid))
}

pub fn build_unsigned_v1_tx(
    ixs: &[Instruction],
    payer_pk: Pubkey,
    blockhash: [u8; 32],
    cu_limit: u32,
) -> Result<Vec<u8>, String> {
    let full = with_cu_limit(ixs, cu_limit);
    let (msg, _keys, _nreq) = crate::pq_v2::compile_v2_message(&full, payer_pk, blockhash)?;
    if msg.len() + crate::pq_v2::ML_DSA_44_TYPED_SIG_LEN > crate::pq_v2::MAX_V2_WIRE_BYTES {
        return Err("v2 unsigned message exceeds 8,192-byte signed cap".into());
    }
    Ok(msg)
}""",
        "self_submit_v1 ML-DSA-44 v2 builders",
    )
    t = once(
        t,
        """    fn plan_from_state(body: &[u8], state: &Value, seed_hex: &str) -> Result<(SelfSubmitPlan, [u8; 32]), String> {
        let seed = unhex32(seed_hex)?;
        let sk = SigningKey::from_bytes(&seed);
        let payer_pk = Pubkey::new_from_array(sk.verifying_key().to_bytes());
        let plan = plan_from_state_with_payer(body, state, payer_pk)?;
        Ok((plan, seed))
    }""",
        """    fn plan_from_state(body: &[u8], state: &Value, seed_hex: &str) -> Result<(SelfSubmitPlan, [u8; 32]), String> {
        let seed = unhex32(seed_hex)?;
        let payer_pk = crate::pq_v2::MlDsa44Key::from_bytes(&seed).pubkey();
        let plan = plan_from_state_with_payer(body, state, payer_pk)?;
        Ok((plan, seed))
    }

    #[wasm_bindgen]
    pub fn self_submit_build_v2_fund_msg(
        from_pk: &str,
        to_pk: &str,
        lamports: u64,
        blockhash: &str,
    ) -> Result<String, JsValue> {
        let from = Pubkey::from_str(from_pk).map_err(js)?;
        let to = Pubkey::from_str(to_pk).map_err(js)?;
        let bh = bs58_decode_32(blockhash).map_err(js)?;
        let ix = SelfSubmitPlan::sys_transfer_ix(from, to, lamports);
        let (msg, _keys, _nreq) = crate::pq_v2::compile_v2_message(&[ix], from, bh).map_err(js)?;
        let out: String = msg.iter().map(|b| format!("{b:02x}")).collect();
        Ok(out)
    }""",
        "self_submit_v1 ML-DSA-44 plan_from_state and v2 fund msg",
    )
    ss.write_text(t)

    # 2. web/page.js: accept format 'v2' for self-submit-fund and pass bridge_txid to checkedSigned
    pj = bw / "web/page.js"
    ps = pj.read_text()
    ps = once(
        ps,
        "       if(a.format!=='v0'||!(a.lamports>0&&a.lamports<=600_000_000))throw Error('self-submit funding terms invalid');",
        "       if(a.format!=='v2'||!(a.lamports>0&&a.lamports<=600_000_000))throw Error('self-submit funding terms invalid');",
        "page.js self-submit-fund v2 format",
    )
    ps = once(
        ps,
        "       worker.postMessage({op:'signed-approval',...checkedSigned(signed,expected,wantSigner,bridge_verify),funding_payer:wantSigner,message:a.message,provider_signatures:signatures});",
        "       worker.postMessage({op:'signed-approval',...checkedSigned(signed,expected,wantSigner,bridge_verify,bridge_txid),funding_payer:wantSigner,message:a.message,provider_signatures:signatures});",
        "page.js self-submit-fund checkedSigned bridge_txid",
    )
    pj.write_text(ps)

    # 3. web/rpc_bridge.js: verify v2 ML-DSA-44 wire in submitSelfFund
    rb = bw / "web/rpc_bridge.js"
    rs = rb.read_text()
    rs = once(
        rs,
        """  bridge.submitSelfFund=(signed,expected,expectedSigner)=>{
    const signerAddr=expectedSigner||connected;
    const wire=unhex(signed.wire),user=wire.subarray(1,65),sent=unhex(signed.message);
    if(hex(sent)!==hex(unhex(expected))||signed.provider_signatures!==1||!crypto.verify(signerAddr,sent,user)||signed.wire!==hex(concat([1],user,sent))||signed.signature!==base58(user))throw Error('self-submit fund signature mismatch');""",
        """  bridge.submitSelfFund=(signed,expected,expectedSigner)=>{
    const signerAddr=expectedSigner||connected;
    const wire=unhex(signed.wire),sent=unhex(signed.message);
    const user=wire.subarray(sent.length);
    if(hex(sent)!==hex(unhex(expected))||signed.provider_signatures!==1||wire.length>MAX_V2_WIRE_BYTES||user.length!==ML_DSA_44_TYPED_SIG_LEN||user[0]!==0x01||!crypto.verify(signerAddr,sent,user)||signed.wire!==hex(concat(sent,user))||signed.signature!==crypto.txid(sent))throw Error('self-submit v2 ML-DSA-44 fund signature mismatch');""",
        "rpc_bridge.js submitSelfFund ML-DSA-44 v2",
    )
    rb.write_text(rs)

    # 4. web/flow-worker.js: import self_submit_build_v2_fund_msg, use v2 fund msg & maxSupportedTransactionVersion: 2
    fw = bw / "web/flow-worker.js"
    fs_t = fw.read_text()
    fs_t = once(
        fs_t,
        "kora_init,kora_build_open,kora_build_chunk,kora_build_settle,kora_build_close}",
        "kora_init,kora_build_open,kora_build_chunk,kora_build_settle,kora_build_close,self_submit_build_v2_fund_msg}",
        "flow-worker.js import self_submit_build_v2_fund_msg",
    )
    fs_t = once(
        fs_t,
        "       const fundMsg=transferMessage(fundingPayer,st.session_pk,needLamports,bhFund);\n"
        "       const fundMsgHex=hex(fundMsg);\n"
        "       const signedFund=await signature({kind:'self-submit-fund',connected:data.connected,funding_payer:fundingPayer,lamports:needLamports,session_pk:st.session_pk,message:fundMsgHex,format:'v0'});",
        "       const fundMsgHex=self_submit_build_v2_fund_msg(fundingPayer,st.session_pk,BigInt(needLamports),bhFund);\n"
        "       const signedFund=await signature({kind:'self-submit-fund',connected:data.connected,funding_payer:fundingPayer,lamports:needLamports,session_pk:st.session_pk,message:fundMsgHex,format:'v2'});",
        "flow-worker.js self-submit v2 fund msg",
    )
    fs_t = once(
        fs_t,
        "maxSupportedTransactionVersion:(data.tx_version||1)",
        "maxSupportedTransactionVersion:2",
        "flow-worker.js waitTx v2",
    )
    if wasm_integrity:
        m = re.search(r"WASM_INTEGRITY='sha256-[A-Za-z0-9+/=]+'", fs_t)
        assert m, "missing WASM_INTEGRITY in flow-worker.js"
        fs_t = fs_t[: m.start()] + f"WASM_INTEGRITY='{wasm_integrity}'" + fs_t[m.end() :]
    fw.write_text(fs_t)

    print("edgenet_browser_r17_overlay.py: applied cleanly")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("tree", type=Path)
    ap.add_argument("--wasm-integrity", default=None)
    args = ap.parse_args()
    apply(args.tree, wasm_integrity=args.wasm_integrity)


if __name__ == "__main__":
    main()
