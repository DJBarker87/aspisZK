#!/usr/bin/env python3
"""Generate parallel-staging relayer_v2.rs for Client R14 and Hardened H1-H4 (harden7)."""
from __future__ import annotations

import hashlib
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PIN22 = Path(__file__).resolve().parent

PARALLEL_CONSTS = """const UPLOAD_WRITE_CHUNK: usize = 3600;
const UPLOAD_MAX_CONCURRENCY: usize = 19;
const UPLOAD_MAX_ROUNDS: usize = 4;
const UPLOAD_ROUND_CONFIRM_TIMEOUT: Duration = Duration::from_secs(25);
const UPLOAD_POLL_INTERVAL: Duration = Duration::from_millis(200);
const UPLOAD_RETRY_BACKOFF: Duration = Duration::from_millis(300);
const UPLOAD_READBACK_RETRIES: usize = 2;
const UPLOAD_READBACK_RETRY_DELAY: Duration = Duration::from_millis(250);"""

PARALLEL_ENGINE = r"""
#[derive(Clone, Copy, Debug)]
struct ParallelUploadOptions {
    max_concurrency: usize,
    max_rounds: usize,
    confirm_timeout: Duration,
    poll_interval: Duration,
    retry_backoff: Duration,
    readback_retries: usize,
    readback_retry_delay: Duration,
}

impl Default for ParallelUploadOptions {
    fn default() -> Self {
        Self {
            max_concurrency: UPLOAD_MAX_CONCURRENCY,
            max_rounds: UPLOAD_MAX_ROUNDS,
            confirm_timeout: UPLOAD_ROUND_CONFIRM_TIMEOUT,
            poll_interval: UPLOAD_POLL_INTERVAL,
            retry_backoff: UPLOAD_RETRY_BACKOFF,
            readback_retries: UPLOAD_READBACK_RETRIES,
            readback_retry_delay: UPLOAD_READBACK_RETRY_DELAY,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ChunkReceipt {
    chunk_idx: usize,
    offset: u32,
    len: usize,
    sig: String,
    attempt: usize,
}

struct PreparedChunk {
    idx: usize,
    offset: u32,
    len: usize,
    expected_sig: String,
    encoded: String,
}

trait UploadRpc: Sync {
    fn get_blockhash(&self) -> Result<[u8; 32], String>;
    fn send_tx(&self, encoded_b64: &str) -> Result<String, String>;
    fn get_signature_statuses(&self, sigs: &[String]) -> Result<Vec<Value>, String>;
    fn get_account_info(&self, pk: &Pubkey) -> Result<Value, String>;
}

struct EndpointUploadRpc<'a> {
    endpoint: &'a str,
}

impl UploadRpc for EndpointUploadRpc<'_> {
    fn get_blockhash(&self) -> Result<[u8; 32], String> {
        get_blockhash(self.endpoint)
    }

    fn send_tx(&self, encoded_b64: &str) -> Result<String, String> {
        rpc_call(
            self.endpoint,
            "sendTransaction",
            json!([encoded_b64, {"encoding":"base64","skipPreflight":false,"preflightCommitment":"confirmed","maxRetries":5}]),
        )?
        .as_str()
        .map(str::to_owned)
        .ok_or_else(|| "sendTransaction returned non-string signature".to_string())
    }

    fn get_signature_statuses(&self, sigs: &[String]) -> Result<Vec<Value>, String> {
        let st = rpc_call(
            self.endpoint,
            "getSignatureStatuses",
            json!([sigs, {"searchTransactionHistory": true}]),
        )?;
        let rows = st["value"]
            .as_array()
            .ok_or_else(|| "getSignatureStatuses missing value array".to_string())?;
        if rows.len() != sigs.len() {
            return Err(format!(
                "getSignatureStatuses length mismatch: got {} for {} signatures",
                rows.len(),
                sigs.len()
            ));
        }
        Ok(rows.clone())
    }

    fn get_account_info(&self, pk: &Pubkey) -> Result<Value, String> {
        rpc_call(
            self.endpoint,
            "getAccountInfo",
            json!([pk.to_string(), {"encoding":"base64","commitment":"confirmed"}]),
        )
    }
}

fn record_confirmed_chunks(board: &Board, job_id: &str, batch: &[ChunkReceipt]) {
    if batch.is_empty() {
        return;
    }
    board.update(job_id, |p| {
        for r in batch {
            p.txs.push(json!({
                "stage": "upload",
                "sig": r.sig,
                "state": "confirmed",
                "cu": Value::Null,
                "chunk": r.chunk_idx,
                "offset": r.offset,
                "attempt": r.attempt,
            }));
        }
    });
}

fn verify_staged_account(
    rpc: &dyn UploadRpc,
    upload_prog: Pubkey,
    proof_pk: Pubkey,
    expected_blob: &[u8],
    opts: ParallelUploadOptions,
) -> Result<(), String> {
    let expected_owner = upload_prog.to_string();
    let mut last_err = String::new();
    for attempt in 0..=opts.readback_retries {
        match rpc.get_account_info(&proof_pk) {
            Ok(resp) => {
                let val = &resp["value"];
                if val.is_null() {
                    last_err = format!("staging read-back failed: account {proof_pk} missing");
                } else if val["owner"].as_str() != Some(expected_owner.as_str()) {
                    last_err = format!(
                        "staging read-back failed: account {proof_pk} owner {:?} != {expected_owner}",
                        val["owner"].as_str()
                    );
                } else if let Some(b64) = val["data"][0].as_str() {
                    match STANDARD.decode(b64) {
                        Ok(actual) => {
                            if actual.len() == expected_blob.len() && actual == expected_blob {
                                return Ok(());
                            }
                            let diff_off = actual
                                .iter()
                                .zip(expected_blob.iter())
                                .position(|(a, b)| a != b)
                                .unwrap_or_else(|| actual.len().min(expected_blob.len()));
                            let exp_sha = hex_encode(&Sha256::digest(expected_blob));
                            let act_sha = hex_encode(&Sha256::digest(&actual));
                            last_err = format!(
                                "staging read-back mismatch at offset {diff_off} (len {} vs {}, actual_sha256={}, expected_sha256={})",
                                actual.len(),
                                expected_blob.len(),
                                &act_sha[..16],
                                &exp_sha[..16]
                            );
                        }
                        Err(e) => {
                            last_err = format!("staging read-back base64 decode failed: {e}");
                        }
                    }
                } else {
                    last_err = "staging read-back missing base64 data field".into();
                }
            }
            Err(e) => {
                last_err = format!("staging read-back RPC failed: {e}");
            }
        }
        if attempt < opts.readback_retries {
            thread::sleep(opts.readback_retry_delay);
        }
    }
    Err(last_err)
}

/// Stage `blob` into `proof_pk` in parallel:
/// 1. Build and sign all pending upload write transactions against ONE recent blockhash.
/// 2. Send all pending transactions concurrently (bounded by `opts.max_concurrency`).
/// 3. Batch-poll `getSignatureStatuses` until all sent transactions confirm or the round times out;
///    invoke `on_confirm` for each newly confirmed chunk so durable progress entries stay exact
///    under out-of-order confirmation.
/// 4. Resend ONLY failed or unconfirmed chunks against a fresh blockhash, up to `opts.max_rounds`.
/// 5. Read back `proof_pk` via `getAccountInfo` and require byte-for-byte equality with `blob`
///    before returning `Ok`.
#[allow(clippy::too_many_arguments)]
fn stage_proof_parallel<F>(
    rpc: &dyn UploadRpc,
    upload_prog: Pubkey,
    proof_pk: Pubkey,
    base_kp: &SigningKey,
    seed_str: &str,
    blob: &[u8],
    opts: ParallelUploadOptions,
    mut on_confirm: F,
) -> Result<Vec<ChunkReceipt>, String>
where
    F: FnMut(&[ChunkReceipt]),
{
    if blob.is_empty() {
        return Err("empty upload blob".into());
    }
    let base_pk = pk_of(base_kp);
    let chunks: Vec<(u32, &[u8])> = blob
        .chunks(UPLOAD_WRITE_CHUNK)
        .enumerate()
        .map(|(i, c)| ((i * UPLOAD_WRITE_CHUNK) as u32, c))
        .collect();
    let total = chunks.len();
    let max_rounds = opts.max_rounds.max(1);
    let mut confirmed: Vec<Option<ChunkReceipt>> = vec![None; total];
    let mut last_err = String::new();

    for round in 1..=max_rounds {
        let pending_indices: Vec<usize> = (0..total).filter(|&i| confirmed[i].is_none()).collect();
        if pending_indices.is_empty() {
            break;
        }
        let bh = match rpc.get_blockhash() {
            Ok(bh) => bh,
            Err(e) => {
                last_err = format!("round {round} blockhash failed: {e}");
                if round < max_rounds {
                    thread::sleep(opts.retry_backoff);
                }
                continue;
            }
        };

        let mut prepared = Vec::with_capacity(pending_indices.len());
        for &idx in &pending_indices {
            let (offset, chunk) = chunks[idx];
            let wix = upload_write_ix(upload_prog, proof_pk, base_pk, seed_str, offset, chunk);
            let msg = aspis_wallet::transaction_v1::message(&[wix], base_pk, bh)
                .map_err(|e| format!("v1 message chunk {idx}: {e:?}"))?;
            let raw_msg = msg.serialize();
            let sig_bytes = base_kp.sign(&raw_msg).to_bytes();
            let expected_sig = encode_base58(&sig_bytes);
            let wire = aspis_wallet::transaction_v1::wire(msg, vec![sig_bytes])
                .map_err(|e| format!("v1 wire chunk {idx}: {e:?}"))?;
            let encoded = STANDARD.encode(&wire);
            prepared.push(PreparedChunk {
                idx,
                offset,
                len: chunk.len(),
                expected_sig,
                encoded,
            });
        }

        let workers = opts.max_concurrency.max(1).min(prepared.len());
        let cursor = AtomicUsize::new(0);
        let send_results: Vec<Mutex<Option<Result<(), String>>>> = (0..prepared.len())
            .map(|_| Mutex::new(None))
            .collect();
        let prepared_ref = &prepared;
        let send_results_ref = &send_results;
        let cursor_ref = &cursor;

        thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(move || loop {
                    let pos = cursor_ref.fetch_add(1, Ordering::Relaxed);
                    if pos >= prepared_ref.len() {
                        break;
                    }
                    let item = &prepared_ref[pos];
                    let res = match rpc.send_tx(&item.encoded) {
                        Ok(returned) if returned == item.expected_sig => Ok(()),
                        Ok(returned) => Err(format!(
                            "chunk {} broadcast signature mismatch: {} != {}",
                            item.idx, returned, item.expected_sig
                        )),
                        Err(e) => Err(format!("chunk {} sendTransaction failed: {e}", item.idx)),
                    };
                    if let Ok(mut slot) = send_results_ref[pos].lock() {
                        *slot = Some(res);
                    }
                });
            }
        });

        let mut in_flight = Vec::with_capacity(prepared.len());
        for (item, slot) in prepared.into_iter().zip(send_results.into_iter()) {
            match slot.into_inner().ok().flatten() {
                Some(Ok(())) => in_flight.push(item),
                Some(Err(e)) => last_err = format!("round {round} {e}"),
                None => last_err = format!("round {round} chunk {} send worker aborted", item.idx),
            }
        }

        let round_deadline = Instant::now() + opts.confirm_timeout;
        while !in_flight.is_empty() {
            let sigs: Vec<String> = in_flight.iter().map(|c| c.expected_sig.clone()).collect();
            match rpc.get_signature_statuses(&sigs) {
                Ok(rows) => {
                    let mut newly_confirmed = Vec::new();
                    let mut still_pending = Vec::with_capacity(in_flight.len());
                    for (item, row) in in_flight.into_iter().zip(rows.into_iter()) {
                        if !row.is_null() {
                            if !row["err"].is_null() {
                                last_err = format!(
                                    "round {round} chunk {} tx {} failed: {}",
                                    item.idx, item.expected_sig, row["err"]
                                );
                                continue;
                            }
                            let cs = row["confirmationStatus"].as_str().unwrap_or("");
                            if cs == "confirmed" || cs == "finalized" {
                                let receipt = ChunkReceipt {
                                    chunk_idx: item.idx,
                                    offset: item.offset,
                                    len: item.len,
                                    sig: item.expected_sig,
                                    attempt: round,
                                };
                                if confirmed[item.idx].is_none() {
                                    confirmed[item.idx] = Some(receipt.clone());
                                    newly_confirmed.push(receipt);
                                }
                                continue;
                            }
                        }
                        still_pending.push(item);
                    }
                    if !newly_confirmed.is_empty() {
                        on_confirm(&newly_confirmed);
                    }
                    in_flight = still_pending;
                }
                Err(e) => {
                    last_err = format!("round {round} getSignatureStatuses failed: {e}");
                }
            }
            if in_flight.is_empty() {
                break;
            }
            if Instant::now() >= round_deadline {
                let missing_idxs: Vec<usize> = in_flight.iter().map(|c| c.idx).collect();
                last_err = format!(
                    "round {round} timed out waiting for {} chunk(s): {:?}",
                    missing_idxs.len(),
                    missing_idxs
                );
                break;
            }
            thread::sleep(opts.poll_interval);
        }

        if confirmed.iter().all(Option::is_some) {
            break;
        }
        if round < max_rounds {
            thread::sleep(opts.retry_backoff);
        }
    }

    let missing = confirmed.iter().filter(|c| c.is_none()).count();
    if missing > 0 {
        return Err(format!(
            "parallel upload failed after {max_rounds} rounds: {missing}/{total} chunks unconfirmed ({last_err})"
        ));
    }

    verify_staged_account(rpc, upload_prog, proof_pk, blob, opts)?;
    Ok(confirmed.into_iter().map(|c| c.unwrap()).collect())
}
"""

STAGE2_OLD = """        // Stage 2: upload 66,220 B in 3,600 B chunks (19 txs)
        let chunks: Vec<(u32, &[u8])> = blob
            .chunks(UPLOAD_WRITE_CHUNK)
            .enumerate()
            .map(|(i, c)| ((i * UPLOAD_WRITE_CHUNK) as u32, c))
            .collect();
        set_plan("upload", chunks.len());
        for (idx, (offset, chunk)) in chunks.into_iter().enumerate() {
            if idx == 0 && cfg.test_upload_delay_ms > 0 {
                thread::sleep(Duration::from_millis(cfg.test_upload_delay_ms));
            }
            let wix = upload_write_ix(cfg.upload, proof_pk, base_pk, &seed_str, offset, chunk);
            let (wsig, _, _) = send_v1_tx(&cfg.rpc_url, &[wix], &[&base_kp], false)?;
            note_tx("upload", &wsig, "confirmed", None);
        }"""

STAGE2_NEW = """        // Stage 2: upload 66,220 B in 3,600 B chunks (19 txs) concurrently against one blockhash,
        // resend only failed/unconfirmed chunks with fresh blockhashes, and read back full account.
        let upload_started = Instant::now();
        let chunk_count = blob.len().div_ceil(UPLOAD_WRITE_CHUNK);
        set_plan("upload", chunk_count);
        if cfg.test_upload_delay_ms > 0 {
            thread::sleep(Duration::from_millis(cfg.test_upload_delay_ms));
        }
        let upload_rpc = EndpointUploadRpc {
            endpoint: &cfg.rpc_url,
        };
        stage_proof_parallel(
            &upload_rpc,
            cfg.upload,
            proof_pk,
            &base_kp,
            &seed_str,
            &blob,
            ParallelUploadOptions::default(),
            |batch| record_confirmed_chunks(&board, &id, batch),
        )?;
        let upload_secs = upload_started.elapsed().as_secs_f64();
        let staging_secs = stage_started.elapsed().as_secs_f64();
        board.update(&id, |p| {
            p.staging_seconds = Some(staging_secs);
            p.upload_seconds = Some(upload_secs);
        });"""

UNIT_TESTS = r"""
    mod parallel_upload_tests {
        use super::*;
        use ed25519_dalek::Verifier as _;
        use solana_transaction_v1::versioned::VersionedTransaction;
        use std::collections::{BTreeMap, BTreeSet};
        use std::sync::atomic::AtomicBool;

        struct DecodedWrite {
            sig: String,
            blockhash: [u8; 32],
            seed: String,
            offset: u32,
            bytes: Vec<u8>,
        }

        fn decode_and_verify_write(
            encoded_b64: &str,
            expected_base_pk: Pubkey,
            expected_proof_pk: Pubkey,
            expected_upload_prog: Pubkey,
        ) -> Result<DecodedWrite, String> {
            let raw = STANDARD
                .decode(encoded_b64)
                .map_err(|e| format!("b64: {e}"))?;
            let tx: VersionedTransaction =
                wincode::deserialize(&raw).map_err(|e| format!("wincode: {e}"))?;
            if tx.signatures.len() != 1 {
                return Err(format!("expected 1 signature, got {}", tx.signatures.len()));
            }
            let sig_bytes: [u8; 64] = tx.signatures[0]
                .as_ref()
                .try_into()
                .map_err(|_| "sig len")?;
            let msg_bytes = tx.message.serialize();
            let vk = ed25519_dalek::VerifyingKey::from_bytes(&expected_base_pk.to_bytes())
                .map_err(|e| format!("vk: {e}"))?;
            let ed_sig = ed25519_dalek::Signature::from_bytes(&sig_bytes);
            vk.verify(&msg_bytes, &ed_sig)
                .map_err(|e| format!("ed25519 verify: {e}"))?;

            let keys = tx.message.static_account_keys();
            let ixs = tx.message.instructions();
            if ixs.len() != 1 {
                return Err(format!("expected 1 ix, got {}", ixs.len()));
            }
            let ix = &ixs[0];
            if keys[ix.program_id_index as usize].to_bytes() != expected_upload_prog.to_bytes() {
                return Err("wrong upload program id".into());
            }
            if ix.accounts.len() != 2
                || keys[ix.accounts[0] as usize].to_bytes() != expected_proof_pk.to_bytes()
                || keys[ix.accounts[1] as usize].to_bytes() != expected_base_pk.to_bytes()
            {
                return Err("wrong upload accounts".into());
            }
            let d = &ix.data;
            if d.len() < 7 || d[0] != 1u8 {
                return Err("bad write tag".into());
            }
            let slen = d[1] as usize;
            if d.len() < 2 + slen + 4 + 1 {
                return Err("short write payload".into());
            }
            let seed = std::str::from_utf8(&d[2..2 + slen])
                .map_err(|_| "bad utf8 seed")?
                .to_string();
            let off_start = 2 + slen;
            let offset = u32::from_le_bytes(d[off_start..off_start + 4].try_into().unwrap());
            let bytes = d[off_start + 4..].to_vec();
            let blockhash = tx.message.recent_blockhash().to_bytes();
            Ok(DecodedWrite {
                sig: encode_base58(&sig_bytes),
                blockhash,
                seed,
                offset,
                bytes,
            })
        }

        struct MockUploadRpc {
            base_pk: Pubkey,
            proof_pk: Pubkey,
            upload_prog: Pubkey,
            seed_str: String,
            blockhashes: Vec<[u8; 32]>,
            bh_calls: AtomicUsize,
            send_calls: AtomicUsize,
            in_flight_sends: AtomicUsize,
            peak_concurrency: AtomicUsize,
            send_delay: Duration,
            poll_calls: AtomicUsize,
            /// For each chunk index, the poll wave (1-based) on which its status becomes confirmed.
            confirm_wave: BTreeMap<usize, usize>,
            /// Chunk index dropped silently (returns Ok(sig), never confirms, never writes) on round 1.
            drop_silent_chunk_round1: Option<usize>,
            /// Chunk index whose sendTransaction returns Err on round 1.
            fail_send_chunk_round1: Option<usize>,
            /// Chunk index dropped on EVERY round (for bounded-retry exhaustion test).
            drop_always_chunk: Option<usize>,
            /// Optional byte corruption `(offset, xor_mask)` injected into account read-back.
            corrupt_byte: Option<(usize, u8)>,
            state: Mutex<MockUploadState>,
        }

        struct MockUploadState {
            account: Vec<u8>,
            sent_by_sig: BTreeMap<String, (usize, usize, [u8; 32])>, // sig -> (chunk_idx, round_for_chunk, bh)
            chunk_attempts: BTreeMap<usize, usize>,
            written_chunks: BTreeSet<usize>,
            readback_calls: usize,
        }

        impl MockUploadRpc {
            fn new(
                base_pk: Pubkey,
                proof_pk: Pubkey,
                upload_prog: Pubkey,
                seed_str: String,
                blob_len: usize,
                blockhashes: Vec<[u8; 32]>,
            ) -> Self {
                Self {
                    base_pk,
                    proof_pk,
                    upload_prog,
                    seed_str,
                    blockhashes,
                    bh_calls: AtomicUsize::new(0),
                    send_calls: AtomicUsize::new(0),
                    in_flight_sends: AtomicUsize::new(0),
                    peak_concurrency: AtomicUsize::new(0),
                    send_delay: Duration::ZERO,
                    poll_calls: AtomicUsize::new(0),
                    confirm_wave: BTreeMap::new(),
                    drop_silent_chunk_round1: None,
                    fail_send_chunk_round1: None,
                    drop_always_chunk: None,
                    corrupt_byte: None,
                    state: Mutex::new(MockUploadState {
                        account: vec![0u8; blob_len],
                        sent_by_sig: BTreeMap::new(),
                        chunk_attempts: BTreeMap::new(),
                        written_chunks: BTreeSet::new(),
                        readback_calls: 0,
                    }),
                }
            }
        }

        impl UploadRpc for MockUploadRpc {
            fn get_blockhash(&self) -> Result<[u8; 32], String> {
                let n = self.bh_calls.fetch_add(1, Ordering::SeqCst);
                let idx = n.min(self.blockhashes.len() - 1);
                Ok(self.blockhashes[idx])
            }

            fn send_tx(&self, encoded_b64: &str) -> Result<String, String> {
                let now = self.in_flight_sends.fetch_add(1, Ordering::SeqCst) + 1;
                let mut prev = self.peak_concurrency.load(Ordering::SeqCst);
                while now > prev {
                    match self.peak_concurrency.compare_exchange(
                        prev,
                        now,
                        Ordering::SeqCst,
                        Ordering::SeqCst,
                    ) {
                        Ok(_) => break,
                        Err(actual) => prev = actual,
                    }
                }
                if !self.send_delay.is_zero() {
                    thread::sleep(self.send_delay);
                }
                self.in_flight_sends.fetch_sub(1, Ordering::SeqCst);
                self.send_calls.fetch_add(1, Ordering::SeqCst);

                let dw = decode_and_verify_write(
                    encoded_b64,
                    self.base_pk,
                    self.proof_pk,
                    self.upload_prog,
                )?;
                assert_eq!(dw.seed, self.seed_str);
                let chunk_idx = (dw.offset as usize) / UPLOAD_WRITE_CHUNK;
                assert_eq!((chunk_idx * UPLOAD_WRITE_CHUNK) as u32, dw.offset);

                let mut st = self.state.lock().unwrap();
                let attempt = {
                    let e = st.chunk_attempts.entry(chunk_idx).or_insert(0);
                    *e += 1;
                    *e
                };
                if self.fail_send_chunk_round1 == Some(chunk_idx) && attempt == 1 {
                    return Err("simulated HTTP 429 rate limit".into());
                }
                st.sent_by_sig
                    .insert(dw.sig.clone(), (chunk_idx, attempt, dw.blockhash));
                let dropped = self.drop_always_chunk == Some(chunk_idx)
                    || (self.drop_silent_chunk_round1 == Some(chunk_idx) && attempt == 1);
                if !dropped {
                    let start = dw.offset as usize;
                    let end = start + dw.bytes.len();
                    st.account[start..end].copy_from_slice(&dw.bytes);
                    st.written_chunks.insert(chunk_idx);
                }
                Ok(dw.sig)
            }

            fn get_signature_statuses(&self, sigs: &[String]) -> Result<Vec<Value>, String> {
                let wave = self.poll_calls.fetch_add(1, Ordering::SeqCst) + 1;
                let st = self.state.lock().unwrap();
                let mut out = Vec::with_capacity(sigs.len());
                for sig in sigs {
                    let Some(&(chunk_idx, attempt, _)) = st.sent_by_sig.get(sig) else {
                        out.push(Value::Null);
                        continue;
                    };
                    let dropped = self.drop_always_chunk == Some(chunk_idx)
                        || (self.drop_silent_chunk_round1 == Some(chunk_idx) && attempt == 1);
                    if dropped {
                        out.push(Value::Null);
                        continue;
                    }
                    let need_wave = self.confirm_wave.get(&chunk_idx).copied().unwrap_or(1);
                    if wave >= need_wave {
                        out.push(json!({
                            "slot": 100 + wave as u64,
                            "confirmations": null,
                            "err": null,
                            "confirmationStatus": "confirmed",
                        }));
                    } else {
                        out.push(Value::Null);
                    }
                }
                Ok(out)
            }

            fn get_account_info(&self, pk: &Pubkey) -> Result<Value, String> {
                assert_eq!(*pk, self.proof_pk);
                let mut st = self.state.lock().unwrap();
                st.readback_calls += 1;
                let mut data = st.account.clone();
                if let Some((off, mask)) = self.corrupt_byte {
                    data[off] ^= mask;
                }
                Ok(json!({
                    "context": {"slot": 200},
                    "value": {
                        "owner": self.upload_prog.to_string(),
                        "lamports": 1_000_000,
                        "data": [STANDARD.encode(&data), "base64"],
                        "executable": false,
                    }
                }))
            }
        }

        fn sample_blob() -> Vec<u8> {
            let n = TREE_STATE_24_BYTES + PROOF_BYTES; // 66,220 B -> 19 chunks
            (0..n).map(|i| ((i * 131 + 17) & 0xff) as u8).collect()
        }

        fn test_opts() -> ParallelUploadOptions {
            ParallelUploadOptions {
                max_concurrency: 19,
                max_rounds: 3,
                confirm_timeout: Duration::from_millis(80),
                poll_interval: Duration::from_millis(10),
                retry_backoff: Duration::from_millis(10),
                readback_retries: 0,
                readback_retry_delay: Duration::ZERO,
            }
        }

        #[test]
        fn parallel_upload_out_of_order_confirmation_and_journal_entries() {
            let blob = sample_blob();
            assert_eq!(blob.len().div_ceil(UPLOAD_WRITE_CHUNK), 19);
            let base_kp = SigningKey::from_bytes(&[0x33; 32]);
            let base_pk = pk_of(&base_kp);
            let upload_prog = Pubkey::new_from_array([0x44; 32]);
            let seed_str = "aabbccddeeff00112233445566778899".to_string();
            let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &upload_prog).unwrap();
            let bh1 = [0x11u8; 32];

            let mut rpc = MockUploadRpc::new(
                base_pk,
                proof_pk,
                upload_prog,
                seed_str.clone(),
                blob.len(),
                vec![bh1],
            );
            rpc.send_delay = Duration::from_millis(15);
            // Deliberately confirm chunks out of order across 3 waves:
            // wave 1: [18, 12, 5, 0, 14]
            // wave 2: [17, 11, 3, 8, 1, 15, 6]
            // wave 3: [16, 10, 4, 9, 2, 13, 7]
            for &i in &[18, 12, 5, 0, 14] {
                rpc.confirm_wave.insert(i, 1);
            }
            for &i in &[17, 11, 3, 8, 1, 15, 6] {
                rpc.confirm_wave.insert(i, 2);
            }
            for &i in &[16, 10, 4, 9, 2, 13, 7] {
                rpc.confirm_wave.insert(i, 3);
            }

            let tmp = unique_temp_dir("parupload-ooo");
            let board: Board = Arc::new(BoardStore::load(&tmp));
            board.insert("job-ooo", Progress::default());

            let receipts = stage_proof_parallel(
                &rpc,
                upload_prog,
                proof_pk,
                &base_kp,
                &seed_str,
                &blob,
                test_opts(),
                |batch| record_confirmed_chunks(&board, "job-ooo", batch),
            )
            .expect("parallel upload should succeed");

            assert_eq!(receipts.len(), 19);
            assert_eq!(rpc.bh_calls.load(Ordering::SeqCst), 1, "one recent blockhash");
            assert_eq!(rpc.send_calls.load(Ordering::SeqCst), 19, "exactly 19 sends");
            assert!(
                rpc.peak_concurrency.load(Ordering::SeqCst) >= 4,
                "expected concurrent sends, peak was {}",
                rpc.peak_concurrency.load(Ordering::SeqCst)
            );
            assert_eq!(rpc.state.lock().unwrap().readback_calls, 1);

            // Reload durable journal from disk and verify every chunk entry under out-of-order confirmation.
            let reloaded = BoardStore::load(&tmp);
            let prog = reloaded.get("job-ooo").expect("reloaded progress");
            assert_eq!(prog.txs.len(), 19);
            let st = rpc.state.lock().unwrap();
            let mut seen_chunks = BTreeSet::new();
            let mut order = Vec::new();
            for row in &prog.txs {
                assert_eq!(row["stage"].as_str(), Some("upload"));
                assert_eq!(row["state"].as_str(), Some("confirmed"));
                let chunk = row["chunk"].as_u64().unwrap() as usize;
                let offset = row["offset"].as_u64().unwrap() as u32;
                let attempt = row["attempt"].as_u64().unwrap() as usize;
                let sig = row["sig"].as_str().unwrap();
                assert_eq!(offset, (chunk * UPLOAD_WRITE_CHUNK) as u32);
                assert_eq!(attempt, 1);
                let &(recorded_chunk, recorded_attempt, recorded_bh) =
                    st.sent_by_sig.get(sig).expect("sig recorded by mock");
                assert_eq!(recorded_chunk, chunk);
                assert_eq!(recorded_attempt, 1);
                assert_eq!(recorded_bh, bh1);
                assert!(seen_chunks.insert(chunk), "duplicate chunk {chunk} in journal");
                order.push(chunk);
            }
            assert_eq!(seen_chunks.len(), 19);
            // Wave 1 chunks (e.g. 18) must appear before wave 3 chunks (e.g. 7).
            let pos_18 = order.iter().position(|&c| c == 18).unwrap();
            let pos_7 = order.iter().position(|&c| c == 7).unwrap();
            assert!(pos_18 < pos_7, "expected out-of-order confirmation recorded: {order:?}");
            let _ = fs::remove_dir_all(&tmp);
        }

        #[test]
        fn parallel_upload_resends_only_dropped_chunk_with_fresh_blockhash() {
            let blob = sample_blob();
            let base_kp = SigningKey::from_bytes(&[0x55; 32]);
            let base_pk = pk_of(&base_kp);
            let upload_prog = Pubkey::new_from_array([0x66; 32]);
            let seed_str = "0123456789abcdef0123456789abcdef".to_string();
            let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &upload_prog).unwrap();
            let bh1 = [0x21u8; 32];
            let bh2 = [0x22u8; 32];

            // Subcase A: chunk 7 silently dropped after sendTransaction in round 1.
            let mut rpc = MockUploadRpc::new(
                base_pk,
                proof_pk,
                upload_prog,
                seed_str.clone(),
                blob.len(),
                vec![bh1, bh2],
            );
            rpc.drop_silent_chunk_round1 = Some(7);

            let tmp = unique_temp_dir("parupload-drop");
            let board: Board = Arc::new(BoardStore::load(&tmp));
            board.insert("job-drop", Progress::default());

            let receipts = stage_proof_parallel(
                &rpc,
                upload_prog,
                proof_pk,
                &base_kp,
                &seed_str,
                &blob,
                test_opts(),
                |batch| record_confirmed_chunks(&board, "job-drop", batch),
            )
            .expect("resend of dropped chunk should succeed");

            assert_eq!(receipts.len(), 19);
            assert_eq!(rpc.bh_calls.load(Ordering::SeqCst), 2, "fresh blockhash on retry");
            assert_eq!(
                rpc.send_calls.load(Ordering::SeqCst),
                20,
                "19 initial sends + 1 resend of dropped chunk only"
            );
            let st = rpc.state.lock().unwrap();
            assert_eq!(st.chunk_attempts.get(&7), Some(&2));
            for i in 0..19 {
                if i != 7 {
                    assert_eq!(st.chunk_attempts.get(&i), Some(&1), "chunk {i} resent unnecessarily");
                }
            }
            // Verify durable journal contains exactly 19 entries and chunk 7 has round-2 sig/bh2.
            let reloaded = BoardStore::load(&tmp);
            let prog = reloaded.get("job-drop").unwrap();
            assert_eq!(prog.txs.len(), 19);
            let row7 = prog
                .txs
                .iter()
                .find(|r| r["chunk"].as_u64() == Some(7))
                .expect("chunk 7 in journal");
            assert_eq!(row7["attempt"].as_u64(), Some(2));
            let sig7 = row7["sig"].as_str().unwrap();
            let &(_, att7, bh_used7) = st.sent_by_sig.get(sig7).unwrap();
            assert_eq!(att7, 2);
            assert_eq!(bh_used7, bh2);
            drop(st);
            let _ = fs::remove_dir_all(&tmp);

            // Subcase B: chunk 13 fails directly on sendTransaction (e.g. HTTP 429) in round 1.
            let mut rpc_err = MockUploadRpc::new(
                base_pk,
                proof_pk,
                upload_prog,
                seed_str.clone(),
                blob.len(),
                vec![bh1, bh2],
            );
            rpc_err.fail_send_chunk_round1 = Some(13);
            let receipts_b = stage_proof_parallel(
                &rpc_err,
                upload_prog,
                proof_pk,
                &base_kp,
                &seed_str,
                &blob,
                test_opts(),
                |_| {},
            )
            .expect("send error on one chunk should retry cleanly");
            assert_eq!(receipts_b.len(), 19);
            assert_eq!(rpc_err.bh_calls.load(Ordering::SeqCst), 2);
            assert_eq!(rpc_err.send_calls.load(Ordering::SeqCst), 20);
            assert_eq!(receipts_b[13].attempt, 2);
        }

        #[test]
        fn parallel_upload_catches_corrupted_chunk_on_readback_and_aborts() {
            let blob = sample_blob();
            let base_kp = SigningKey::from_bytes(&[0x77; 32]);
            let base_pk = pk_of(&base_kp);
            let upload_prog = Pubkey::new_from_array([0x88; 32]);
            let seed_str = "fedcba9876543210fedcba9876543210".to_string();
            let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &upload_prog).unwrap();
            let bh1 = [0x31u8; 32];

            let mut rpc = MockUploadRpc::new(
                base_pk,
                proof_pk,
                upload_prog,
                seed_str.clone(),
                blob.len(),
                vec![bh1],
            );
            // Flip one byte inside chunk 11 (offset 11 * 3600 + 42 = 39,642).
            let corrupt_off = 11 * UPLOAD_WRITE_CHUNK + 42;
            rpc.corrupt_byte = Some((corrupt_off, 0x01));

            let verify_called = AtomicBool::new(false);
            let cleanup_called = AtomicBool::new(false);
            let stage_res = stage_proof_parallel(
                &rpc,
                upload_prog,
                proof_pk,
                &base_kp,
                &seed_str,
                &blob,
                test_opts(),
                |_| {},
            );
            if stage_res.is_ok() {
                verify_called.store(true, Ordering::SeqCst);
            } else {
                cleanup_called.store(true, Ordering::SeqCst);
            }
            let err = stage_res.expect_err("corrupted staging account must be rejected");
            assert!(
                err.contains("staging read-back mismatch") && err.contains(&format!("offset {corrupt_off}")),
                "unexpected read-back error: {err}"
            );
            assert!(!verify_called.load(Ordering::SeqCst), "verify must not run on mismatch");
            assert!(cleanup_called.load(Ordering::SeqCst), "cleanup must run on mismatch");
        }

        #[test]
        fn parallel_upload_bounded_retries_exhausted_fails_cleanly() {
            let blob = sample_blob();
            let base_kp = SigningKey::from_bytes(&[0x99; 32]);
            let base_pk = pk_of(&base_kp);
            let upload_prog = Pubkey::new_from_array([0xaa; 32]);
            let seed_str = "11223344556677889900aabbccddeeff".to_string();
            let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &upload_prog).unwrap();

            let mut rpc = MockUploadRpc::new(
                base_pk,
                proof_pk,
                upload_prog,
                seed_str.clone(),
                blob.len(),
                vec![[0x41u8; 32], [0x42u8; 32], [0x43u8; 32]],
            );
            rpc.drop_always_chunk = Some(3);
            let err = stage_proof_parallel(
                &rpc,
                upload_prog,
                proof_pk,
                &base_kp,
                &seed_str,
                &blob,
                test_opts(),
                |_| {},
            )
            .expect_err("persistently dropped chunk must fail after max_rounds");
            assert!(err.contains("1/19 chunks unconfirmed"), "unexpected err: {err}");
            assert_eq!(rpc.bh_calls.load(Ordering::SeqCst), 3);
            assert_eq!(rpc.send_calls.load(Ordering::SeqCst), 21); // 19 + 1 + 1
            assert_eq!(rpc.state.lock().unwrap().readback_calls, 0);
        }
    }
"""

HARDEN7_QUORUM_TEST = r"""
        #[test]
        fn parallel_upload_through_quorum_checks_agreement_and_readback() {
            let blob: Vec<u8> = (0..(TREE_STATE_24_BYTES + PROOF_BYTES))
                .map(|i| ((i * 73 + 9) & 0xff) as u8)
                .collect();
            let base_kp = SigningKey::from_bytes(&[0x5a; 32]);
            let base_pk = pk_of(&base_kp);
            let upload_prog = Pubkey::new_from_array([0x6b; 32]);
            let seed_str = "abcdef0123456789abcdef0123456789".to_string();
            let proof_pk = Pubkey::create_with_seed(&base_pk, &seed_str, &upload_prog).unwrap();
            let bh1 = solana_program::hash::Hash::new_from_array([0x19u8; 32]).to_string();

            let shared_buf = Arc::new(Mutex::new(vec![0u8; blob.len()]));
            let corrupt = Arc::new(AtomicBool::new(false));
            let mk_handler = |buf: Arc<Mutex<Vec<u8>>>, corrupt: Arc<AtomicBool>, apply_write: bool| -> Handler {
                let bh = bh1.clone();
                let up_str = upload_prog.to_string();
                Box::new(move |m: &str, p: &Value| match m {
                    "getGenesisHash" => Ok(json!("GENESIS")),
                    "getSlot" => Ok(json!(100)),
                    "getLatestBlockhash" => Ok(json!({"context":{"slot":100},"value":{"blockhash":bh,"lastValidBlockHeight":250}})),
                    "sendTransaction" => {
                        let b64 = p[0].as_str().ok_or("b64")?;
                        let raw = STANDARD.decode(b64).map_err(|e| e.to_string())?;
                        let tx: solana_transaction_v1::versioned::VersionedTransaction =
                            wincode::deserialize(&raw).map_err(|e| e.to_string())?;
                        let sig = encode_base58(tx.signatures[0].as_ref());
                        if apply_write {
                            let d = &tx.message.instructions()[0].data;
                            let slen = d[1] as usize;
                            let off = u32::from_le_bytes(d[2 + slen..6 + slen].try_into().unwrap()) as usize;
                            let chunk = &d[6 + slen..];
                            let mut g = buf.lock().unwrap();
                            g[off..off + chunk.len()].copy_from_slice(chunk);
                        }
                        Ok(json!(sig))
                    }
                    "getSignatureStatuses" => {
                        let n = p[0].as_array().map(|a| a.len()).unwrap_or(0);
                        let rows: Vec<Value> = (0..n)
                            .map(|_| json!({"slot":101,"confirmations":null,"err":null,"confirmationStatus":"confirmed"}))
                            .collect();
                        Ok(json!({"context":{"slot":101},"value":rows}))
                    }
                    "getAccountInfo" => {
                        let mut data = buf.lock().unwrap().clone();
                        if corrupt.load(Ordering::SeqCst) {
                            data[12345] ^= 0x80;
                        }
                        Ok(json!({
                            "context":{"slot":102},
                            "value":{
                                "owner": up_str,
                                "lamports": 1_000_000,
                                "data": [STANDARD.encode(&data), "base64"],
                                "executable": false
                            }
                        }))
                    }
                    other => Err(format!("unsupported {other}")),
                })
            };

            let ha = mk_handler(shared_buf.clone(), corrupt.clone(), true);
            let hb = mk_handler(shared_buf.clone(), corrupt.clone(), false);
            let (_cluster, ep, _q) = register(ha, hb, 2);
            let rpc = EndpointUploadRpc { endpoint: &ep };
            let opts = ParallelUploadOptions {
                max_concurrency: 19,
                max_rounds: 2,
                confirm_timeout: Duration::from_secs(2),
                poll_interval: Duration::from_millis(10),
                retry_backoff: Duration::from_millis(10),
                readback_retries: 0,
                readback_retry_delay: Duration::ZERO,
            };

            // 1. Clean parallel upload + quorum-agreed read-back succeeds.
            let receipts = stage_proof_parallel(&rpc, upload_prog, proof_pk, &base_kp, &seed_str, &blob, opts, |_| {})
                .expect("quorum parallel upload should succeed");
            assert_eq!(receipts.len(), 19);

            // 2. Corrupted account on read-back fails closed through quorum.
            corrupt.store(true, Ordering::SeqCst);
            let err = stage_proof_parallel(&rpc, upload_prog, proof_pk, &base_kp, &seed_str, &blob, opts, |_| {})
                .expect_err("corrupted quorum read-back must abort");
            assert!(err.contains("offset 12345"), "unexpected err: {err}");
        }
"""


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"{label}: expected 1 occurrence, got {n}")
    return text.replace(old, new, 1)


def patch_relayer(src: str, is_hardened: bool) -> str:
    # 1. Import encode_base58 in non-hardened R14
    if not is_hardened:
        src = once(
            src,
            "    durable_write, ensure_private_dir, handle_cosign_deposit, hex_decode_fixed, hex_encode,",
            "    durable_write, encode_base58, ensure_private_dir, handle_cosign_deposit, hex_decode_fixed, hex_encode,",
            "import encode_base58",
        )
    # 2. Add parallel upload constants
    src = once(
        src,
        "const UPLOAD_WRITE_CHUNK: usize = 3600;",
        PARALLEL_CONSTS,
        "upload consts",
    )
    # 3. Extend Progress with staging_seconds and upload_seconds
    src = once(
        src,
        "    closed_on_failure: bool,\n    swept_lamports: Option<u64>,\n}",
        "    closed_on_failure: bool,\n    swept_lamports: Option<u64>,\n    staging_seconds: Option<f64>,\n    upload_seconds: Option<f64>,\n}",
        "Progress fields",
    )
    src = once(
        src,
        '            "closed_on_failure": self.closed_on_failure,\n            "swept_lamports": self.swept_lamports,\n        })',
        '            "closed_on_failure": self.closed_on_failure,\n            "swept_lamports": self.swept_lamports,\n            "staging_seconds": self.staging_seconds,\n            "upload_seconds": self.upload_seconds,\n        })',
        "Progress to_json",
    )
    src = once(
        src,
        '            swept_lamports: v.get("swept_lamports").and_then(Value::as_u64),\n        })',
        '            swept_lamports: v.get("swept_lamports").and_then(Value::as_u64),\n            staging_seconds: v.get("staging_seconds").and_then(Value::as_f64),\n            upload_seconds: v.get("upload_seconds").and_then(Value::as_f64),\n        })',
        "Progress from_json",
    )
    # 4. Insert parallel upload engine right after upload_write_ix
    engine = PARALLEL_ENGINE.lstrip("\n")
    if is_hardened:
        engine = once(
            engine,
            "        get_blockhash(self.endpoint)",
            "        get_blockhash_ex(self.endpoint).map(|(bh, _)| bh)",
            "hardened get_blockhash_ex",
        )
    src = once(
        src,
        "fn upload_close_ix(upload: Pubkey, target: Pubkey, base: Pubkey, seed: &str) -> Instruction {",
        engine + "\nfn upload_close_ix(upload: Pubkey, target: Pubkey, base: Pubkey, seed: &str) -> Instruction {",
        "insert parallel engine",
    )
    # 5. Track stage_started before Stage 1 and stage3_entered before Stage 3
    src = once(
        src,
        "    let mut funded = false;\n    let stage1_to_3 = (|| -> Result<(u64, String), String> {",
        "    let mut funded = false;\n    let mut stage3_entered = false;\n    let stage1_to_3 = (|| -> Result<(u64, String), String> {",
        "stage3_entered decl",
    )
    src = once(
        src,
        "        // Stage 1: fund base + create proof_acct (66,220 B) + create vcheck (1,768 B)",
        "        let stage_started = Instant::now();\n        // Stage 1: fund base + create proof_acct (66,220 B) + create vcheck (1,768 B)",
        "stage_started",
    )
    # 6. Replace sequential Stage 2 loop with parallel staging + read-back
    src = once(src, STAGE2_OLD, STAGE2_NEW, "Stage 2 parallel")
    src = once(
        src,
        "        // Stage 3: ONE atomic [ASC8, ASQ2] verification + settlement transaction under 1,299,999 CU.\n        set_plan(\"verify\", 1);",
        "        // Stage 3: ONE atomic [ASC8, ASQ2] verification + settlement transaction under 1,299,999 CU.\n        stage3_entered = true;\n        set_plan(\"verify\", 1);",
        "stage3_entered set",
    )
    src = once(
        src,
        "            let outcome = classify_stage3_failure(&cfg, &pf, &sub, &e);",
        "            let outcome = if stage3_entered {\n                classify_stage3_failure(&cfg, &pf, &sub, &e)\n            } else {\n                \"failed\"\n            };",
        "pre-stage3 failed outcome",
    )
    # 7. Append unit tests inside mod tests
    if is_hardened:
        marker = "        #[test]\n        fn crash_between_submit_and_finality_recovers_without_double_submit()"
        src = once(src, marker, HARDEN7_QUORUM_TEST.lstrip("\n") + "\n" + marker, "harden7 quorum test")
    # Append parallel_upload_tests before closing brace of `mod tests`
    idx = src.rfind("\n}")
    assert idx != -1
    src = src[:idx] + "\n" + UNIT_TESTS.rstrip("\n") + "\n}\n"
    return src


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> None:
    # Build R13+PIN7 relayer_v2.rs from clean temporary copy
    with tempfile.TemporaryDirectory() as td:
        t = Path(td)
        ign = shutil.ignore_patterns("target", "__pycache__", "node_modules")
        shutil.copy2(ROOT / "Cargo.toml", t / "Cargo.toml")
        for sub in ("crates", "programs", "v2-browser-wallet", "v2-wallet-service",
                    "docs/v2-128/cli-wallet", "docs/v2-128/wallet/litesvm-rpc"):
            (t / sub).parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(ROOT / sub, t / sub, ignore=ign)
        subprocess.run(
            ["python3", "-B", str(ROOT / "docs/v2-128/pin18/v2_pin6.py"), str(t), "--mode", "client",
             "--wasm-integrity", "sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8="],
            check=True, stdout=subprocess.DEVNULL,
        )
        subprocess.run(["python3", "-B", str(ROOT / "docs/v2-128/pin20/v2_wallet13.py"), str(t)],
                       check=True, stdout=subprocess.DEVNULL)
        subprocess.run(["python3", "-B", str(ROOT / "docs/v2-128/vaultbump/client.py"), str(t)],
                       check=True, stdout=subprocess.DEVNULL)
        r13_bytes = (t / "v2-wallet-service/src/bin/relayer_v2.rs").read_bytes()
        assert sha(r13_bytes) == "7c72070e50a505307c0823fc1c6e0e5a39742cef55db485a3b6d312808d01739"
        r14_text = patch_relayer(r13_bytes.decode(), is_hardened=False)
        dst_r14 = PIN22 / "files/v2-wallet-service/src/bin/relayer_v2.rs"
        dst_r14.parent.mkdir(parents=True, exist_ok=True)
        dst_r14.write_text(r14_text)
        r14_sha = sha(dst_r14.read_bytes())
        (PIN22 / "pin22-client-r13-pre.sha256").write_text(
            f"{sha(r13_bytes)}  v2-wallet-service/src/bin/relayer_v2.rs\n"
        )
        (PIN22 / "pin22-client-r14.sha256").write_text(
            f"{r14_sha}  v2-wallet-service/src/bin/relayer_v2.rs\n"
        )
        print("Client R14 relayer_v2.rs:", r14_sha)

    # Build harden7 parallel-upload relayer_v2.rs
    with tempfile.TemporaryDirectory() as td:
        t = Path(td)
        ign = shutil.ignore_patterns("target", "__pycache__", "node_modules")
        for name in ("Cargo.lock", "Cargo.toml"):
            shutil.copy2(ROOT / name, t / name)
        for sub in ("programs", "crates", "v2-browser-wallet", "v2-wallet-service", "docs/v2-128/cli-wallet"):
            (t / sub).parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(ROOT / sub, t / sub, ignore=ign)
        subprocess.run(["python3", "-B", str(ROOT / "docs/v2-128/harden7/overlay.py"), str(t)],
                       check=True, stdout=subprocess.DEVNULL)
        h7_bytes = (t / "v2-wallet-service/src/bin/relayer_v2.rs").read_bytes()
        assert sha(h7_bytes) == "d81980e62927b89b4e5e556726be3d3d2594ad10baba2e8793cb738af6b697a0"
        h7_par_text = patch_relayer(h7_bytes.decode(), is_hardened=True)
        dst_h7 = PIN22 / "files-harden7/v2-wallet-service/src/bin/relayer_v2.rs"
        dst_h7.parent.mkdir(parents=True, exist_ok=True)
        dst_h7.write_text(h7_par_text)
        h7_par_sha = sha(dst_h7.read_bytes())

        h7_hardened_bytes = (t / "v2-wallet-service/src/hardened.rs").read_bytes()
        h7_hardened_text = once(
            h7_hardened_bytes.decode(),
            '            "getSignatureStatuses" => value.as_array().is_some_and(|rows| rows.len() == 1 &&\n'
            '                (rows[0].is_null() || (rows[0]["slot"].is_u64() && rows[0].get("err").is_some()))),',
            '            "getSignatureStatuses" => value.as_array().is_some_and(|rows| !rows.is_empty() && rows.len() <= 256 &&\n'
            '                rows.iter().all(|r| r.is_null() || (r["slot"].is_u64() && r.get("err").is_some()))),',
            "harden7 batch getSignatureStatuses",
        )
        dst_h7_hard = PIN22 / "files-harden7/v2-wallet-service/src/hardened.rs"
        dst_h7_hard.parent.mkdir(parents=True, exist_ok=True)
        dst_h7_hard.write_text(h7_hardened_text)
        h7_hard_sha = sha(dst_h7_hard.read_bytes())

        (PIN22 / "pin22-harden7-pre.sha256").write_text(
            f"{sha(h7_bytes)}  v2-wallet-service/src/bin/relayer_v2.rs\n"
            f"{sha(h7_hardened_bytes)}  v2-wallet-service/src/hardened.rs\n"
        )
        (PIN22 / "pin22-harden7-post.sha256").write_text(
            f"{h7_par_sha}  v2-wallet-service/src/bin/relayer_v2.rs\n"
            f"{h7_hard_sha}  v2-wallet-service/src/hardened.rs\n"
        )
        print("Hardened H1-H4 relayer_v2.rs:", h7_par_sha)
        print("Hardened H1-H4 hardened.rs:", h7_hard_sha)


if __name__ == "__main__":
    main()
