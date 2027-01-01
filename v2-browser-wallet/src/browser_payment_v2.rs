//! Browser-side V2 Circle STARK prover and relayer request builder (`BrowserPayment`).
//!
//! 1. Reconstructs the width-24 forest and seals fresh X-Wing + symmetric `ASC8` v2
//!    envelopes (`prepare_24`).
//! 2. Reserves `(statement_sha256, master_seed)` in the browser worker's durable OPFS
//!    `nonces.bin` BEFORE every prover attempt (including retries).
//! 3. Runs the pinned V2-PIN-5 prover (`f5w24_prover::prove_f5w24_with_nonce_store`, with
//!    CSPRNG seeding, uniform rejection sampling, private rank guard, and SIMD128).
//! 4. Host-verifies the 65,372-byte proof before returning the binary `POST /submit/async`
//!    payload for `relayer_v2`.
//! 5. After the relayer reports `settled`, `settle()` verifies the deterministic B1
//!    `ASNF24V1` nullifier marker, lane root, and withdrawal destination delta on chain.

use crate::local_payment_v2::{
    format_prepare_error_24, hex, parse_payment_24, prepare_payment_core_24_with_digest,
    verify_settlement_24, CanonicalTraceBuilderCore24, HostPrepareHost24, HostRawTraceBuilder24,
    PrepareCoreError24, PrepareHost24, PrepareInput24, PreparedCore24, RawTraceBuilder24,
    ReadRpcTransportAdapter24, RpcBridgeTransport24,
};
use crate::note_format_v2::HostDigest24;
use crate::rpc_bridge::{reserve_nonce, Bridge24};
use aspis_core::digest::Digest32;
use aspis_r1_cost_probe::f5w24_format::PROOF_BYTES;
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::f5w24_prover::{
    c1_subtrees_range_24, c2_subtrees_range_24, folded_subtrees_range_24,
    prove_f5w24_with_nonce_store, WorkerScratch24,
};
use aspis_r1_cost_probe::transport::Variant;
use aspis_r1_cost_probe::verifier::Error as VerifierError;
use aspis_statement::pool_v1::f5w24_trace::Trace24;
use aspis_statement::pool_v1::f5w24_types::{
    PairForestTerminalRequest24, PairForestTerminalStatement24, PairLeafWitness24,
    TERMINAL_REQUEST_24_BYTES,
};
use serde_json::{json, Value};
use std::cell::RefCell;
use wasm_bindgen::prelude::*;

thread_local! {
    static WORKER_SCRATCH: RefCell<Option<WorkerScratch24>> = const { RefCell::new(None) };
}

fn with_worker_scratch<R>(f: impl FnOnce(&mut WorkerScratch24) -> Result<R, JsValue>) -> Result<R, JsValue> {
    WORKER_SCRATCH.with(|cell| {
        let mut opt = cell.borrow_mut();
        if opt.is_none() {
            *opt = Some(WorkerScratch24::new().map_err(js)?);
        }
        f(opt.as_mut().unwrap())
    })
}

fn parse_salt32(salt: &[u8]) -> Result<[u8; 32], JsValue> {
    salt.try_into().map_err(|_| js("expected 32-byte salt seed"))
}

#[wasm_bindgen]
pub fn c1_subtrees_range(packed: &[u8], salt: &[u8], start_blk: usize, end_blk: usize) -> Result<Vec<u8>, JsValue> {
    let salt32 = parse_salt32(salt)?;
    with_worker_scratch(|ws| c1_subtrees_range_24(ws, packed, &salt32, start_blk, end_blk).map_err(js))
}

#[wasm_bindgen]
pub fn c2_subtrees_range(packed: &[u8], salt: &[u8], start_blk: usize, end_blk: usize) -> Result<Vec<u8>, JsValue> {
    let salt32 = parse_salt32(salt)?;
    with_worker_scratch(|ws| c2_subtrees_range_24(ws, packed, &salt32, start_blk, end_blk).map_err(js))
}

#[wasm_bindgen]
pub fn folded_subtrees_range(packed: &[u8], salt: &[u8], start_sid: usize, end_sid: usize) -> Result<Vec<u8>, JsValue> {
    let salt32 = parse_salt32(salt)?;
    with_worker_scratch(|ws| folded_subtrees_range_24(ws, packed, &salt32, start_sid, end_sid).map_err(js))
}

/// Binary framing magic for V2 relayer `POST /submit/async` payload.
const V2_RELAY_MAGIC: &[u8; 8] = b"AS2REL01";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PublicationError24 {
    Prover(VerifierError),
    ProofLength,
    Verify(VerifierError),
    EncodeRequest,
    CarrierLength,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Publication24 {
    pub body: Vec<u8>,
    pub proof_bytes: usize,
    pub attempt: u8,
}

pub trait Prover24 {
    fn prove(
        &mut self,
        statement: &PairForestTerminalStatement24,
        trace: &Trace24,
        variant: Variant,
    ) -> Result<(Vec<u8>, [usize; 4], u8), VerifierError>;
}

fn push_slice(out: &mut Vec<u8>, src: &[u8]) {
    let mut i = 0usize;
    while i < src.len() {
        out.push(src[i]);
        i += 1;
    }
}

/// Pure, `Digest32`-generic browser publication wrapper (V2 counterpart to V1
/// `browser_prover::prove_payment_for_publication_with_digest`). Runs the prover,
/// checks `PROOF_BYTES`, verifies the proof via `verify_unobserved`, encodes the
/// request and candidate afterstate, and frames the `AS2REL01` relayer payload.
pub fn prove_payment_for_publication_24_with_digest<P: Prover24, D: Digest32>(
    request: &PairForestTerminalRequest24,
    statement: &PairForestTerminalStatement24,
    trace: &Trace24,
    bump_hints: &[u8; 4],
    carrier: &[u8],
    prover: &mut P,
    digest: D,
) -> Result<Publication24, PublicationError24> {
    let (proof, _ranks, attempt) = match prover.prove(statement, trace, Variant::S2) {
        Ok(v) => v,
        Err(e) => return Err(PublicationError24::Prover(e)),
    };
    let proof_bytes = proof.len();
    if proof_bytes != PROOF_BYTES {
        return Err(PublicationError24::ProofLength);
    }
    if let Err(e) = f5w24_one_tx::verify_unobserved(statement, &proof, digest) {
        return Err(PublicationError24::Verify(e));
    }
    let req_bytes = match request.encode() {
        Ok(b) => b,
        Err(_) => return Err(PublicationError24::EncodeRequest),
    };
    let afterstate_bytes = statement.transition.candidate_afterstate.encode();
    if carrier.len() > 65535 {
        return Err(PublicationError24::CarrierLength);
    }
    let carrier_len = carrier.len() as u16;
    let carrier_len_le = [carrier_len as u8, (carrier_len >> 8u32) as u8];

    // Framing: MAGIC(8) || request(429) || afterstate(848) || proof(65372) || hints(4) || carrier_len(2) || carrier
    let mut body = Vec::with_capacity(
        8 + req_bytes.len() + afterstate_bytes.len() + proof_bytes + 4 + 2 + carrier.len(),
    );
    push_slice(&mut body, V2_RELAY_MAGIC);
    push_slice(&mut body, &req_bytes);
    push_slice(&mut body, &afterstate_bytes);
    push_slice(&mut body, &proof);
    push_slice(&mut body, bump_hints);
    push_slice(&mut body, &carrier_len_le);
    push_slice(&mut body, carrier);

    Ok(Publication24 {
        body,
        proof_bytes,
        attempt,
    })
}

/// Pure parallel/sequential dispatch mode selected by `BrowserPayment::new(_, parallel)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SweepMode24 {
    Sequential,
    Parallel,
}

/// Pure selector mapping `parallel: bool` to `SweepMode24`.
pub fn select_sweep_mode_24(parallel: bool) -> SweepMode24 {
    if parallel {
        SweepMode24::Parallel
    } else {
        SweepMode24::Sequential
    }
}

/// Pure trait abstracting the WebAssembly JS `aspisSweep` host callback.
pub trait SweepHost24 {
    fn run_sweep(&mut self, phase: u8, packed: &[u8], salt: &[u8]) -> Result<Vec<u8>, ()>;
}

/// Pure fail-closed error adapter for the parallel sweep callback: maps any host error
/// to `VerifierError::Semantic` (identical to `sweep`).
pub fn sweep_with_host_24<S: SweepHost24>(
    host: &mut S,
    phase: u8,
    packed: &[u8],
    salt: &[u8],
) -> Result<Vec<u8>, VerifierError> {
    match host.run_sweep(phase, packed, salt) {
        Ok(v) => Ok(v),
        Err(_) => Err(VerifierError::Semantic),
    }
}

/// Pure fail-closed phase dispatcher for the parallel sweep callback: rejects any phase
/// outside `{1, 2, 3}` with `VerifierError::Semantic` before invoking `SweepHost24`.
pub fn sweep_phase_dispatch_24<S: SweepHost24>(
    host: &mut S,
    phase: u8,
    packed: &[u8],
    salt: &[u8],
) -> Result<Vec<u8>, VerifierError> {
    if phase < 1 || phase > 3 {
        return Err(VerifierError::Semantic);
    }
    sweep_with_host_24(host, phase, packed, salt)
}

/// Pure trait abstracting the nonce-store prover execution (`prove_f5w24_with_nonce_store`)
/// parameterised by a sweep host callback for parallel mode.
pub trait NonceStoreDriver24 {
    fn prove_sequential(
        &mut self,
        statement: &PairForestTerminalStatement24,
        trace: &Trace24,
        variant: Variant,
    ) -> Result<(Vec<u8>, [usize; 4], u8), VerifierError>;

    fn prove_parallel<S: SweepHost24>(
        &mut self,
        statement: &PairForestTerminalStatement24,
        trace: &Trace24,
        variant: Variant,
        sweep_host: &mut S,
    ) -> Result<(Vec<u8>, [usize; 4], u8), VerifierError>;
}

/// Pure Aeneas-translatable core of `WasmNonceProverBackend`: dispatches `SweepMode24`
/// to sequential or parallel `NonceStoreDriver24` execution with an explicit `SweepHost24`.
pub struct NonceProverBackendCore24<N, S> {
    pub driver: N,
    pub sweep_host: S,
}

impl<N: NonceStoreDriver24, S: SweepHost24> NonceProverBackend24
    for NonceProverBackendCore24<N, S>
{
    fn prove_with_mode(
        &mut self,
        statement: &PairForestTerminalStatement24,
        trace: &Trace24,
        variant: Variant,
        mode: SweepMode24,
    ) -> Result<(Vec<u8>, [usize; 4], u8), VerifierError> {
        match mode {
            SweepMode24::Sequential => self.driver.prove_sequential(statement, trace, variant),
            SweepMode24::Parallel => {
                self.driver
                    .prove_parallel(statement, trace, variant, &mut self.sweep_host)
            }
        }
    }
}

/// Pure trait abstracting the nonce-store prover backend parameterised by `SweepMode24`.
pub trait NonceProverBackend24 {
    fn prove_with_mode(
        &mut self,
        statement: &PairForestTerminalStatement24,
        trace: &Trace24,
        variant: Variant,
        mode: SweepMode24,
    ) -> Result<(Vec<u8>, [usize; 4], u8), VerifierError>;
}

/// Pure Aeneas-translatable adapter mirroring `BrowserNonceProver`: dispatches `parallel`
/// through `select_sweep_mode_24` into the nonce-store prover backend.
pub struct BrowserProverAdapter24<B> {
    pub parallel: bool,
    pub backend: B,
}

impl<B: NonceProverBackend24> Prover24 for BrowserProverAdapter24<B> {
    fn prove(
        &mut self,
        statement: &PairForestTerminalStatement24,
        trace: &Trace24,
        variant: Variant,
    ) -> Result<(Vec<u8>, [usize; 4], u8), VerifierError> {
        let mode = select_sweep_mode_24(self.parallel);
        self.backend.prove_with_mode(statement, trace, variant, mode)
    }
}

/// Pure trait abstracting payment preparation (`prepare_24`) at the `BrowserPayment::new` boundary.
pub trait PaymentPreparer24 {
    fn prepare(&mut self) -> Result<PreparedCore24, PrepareCoreError24>;
}

/// Pure error type of the `BrowserPayment::new` core pipeline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BrowserPaymentError24 {
    Prepare(PrepareCoreError24),
    Publish(PublicationError24),
}

/// Pure output of the `BrowserPayment::new` core pipeline (excluding JS `config` and `rpc` handles).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BrowserPaymentCore24 {
    pub request: PairForestTerminalRequest24,
    pub body: Vec<u8>,
    pub proof_bytes: usize,
    pub attempt: u8,
}

/// Pure, `Digest32`-generic core of `BrowserPayment::new`: runs `preparer.prepare()`,
/// invokes `prove_payment_for_publication_24_with_digest` on the prepared request, statement,
/// trace, bump hints, and carrier, and returns `BrowserPaymentCore24` (dropping private `_ranks`).
pub fn browser_payment_new_24_with_digest<Prep: PaymentPreparer24, P: Prover24, D: Digest32>(
    preparer: &mut Prep,
    prover: &mut P,
    digest: D,
) -> Result<BrowserPaymentCore24, BrowserPaymentError24> {
    let prepared = match preparer.prepare() {
        Ok(p) => p,
        Err(e) => return Err(BrowserPaymentError24::Prepare(e)),
    };
    let publication = match prove_payment_for_publication_24_with_digest(
        &prepared.request,
        &prepared.statement,
        &prepared.trace,
        &prepared.bump_hints,
        &prepared.carrier,
        prover,
        digest,
    ) {
        Ok(pub_) => pub_,
        Err(e) => return Err(BrowserPaymentError24::Publish(e)),
    };
    Ok(BrowserPaymentCore24 {
        request: prepared.request,
        body: publication.body,
        proof_bytes: publication.proof_bytes,
        attempt: publication.attempt,
    })
}

/// Host `Digest32` instantiation (`HostDigest24`, calling `aspis_prover::host_hashv` directly)
/// of `browser_payment_new_24_with_digest`.
pub fn browser_payment_new_24_host<Prep: PaymentPreparer24, P: Prover24>(
    preparer: &mut Prep,
    prover: &mut P,
) -> Result<BrowserPaymentCore24, BrowserPaymentError24> {
    browser_payment_new_24_with_digest(preparer, prover, HostDigest24)
}

/// Full pure entry core of `BrowserPayment::new(_, parallel)` taking the `parallel: bool`
/// dispatch flag, `NonceProverBackend24`, and generic `Digest32` provider.
pub fn browser_payment_new_24_with_mode<
    Prep: PaymentPreparer24,
    B: NonceProverBackend24,
    D: Digest32,
>(
    preparer: &mut Prep,
    parallel: bool,
    backend: B,
    digest: D,
) -> Result<BrowserPaymentCore24, BrowserPaymentError24> {
    let mut prover = BrowserProverAdapter24 { parallel, backend };
    browser_payment_new_24_with_digest(preparer, &mut prover, digest)
}

/// Host `Digest32` instantiation of `browser_payment_new_24_with_mode`, called directly by
/// `BrowserPayment::new`.
pub fn browser_payment_new_24_host_with_mode<Prep: PaymentPreparer24, B: NonceProverBackend24>(
    preparer: &mut Prep,
    parallel: bool,
    backend: B,
) -> Result<BrowserPaymentCore24, BrowserPaymentError24> {
    browser_payment_new_24_with_mode(preparer, parallel, backend, HostDigest24)
}

/// Pure `PaymentPreparer24` holder wrapping a completed `prepare_payment_core_24_with_digest`
/// result with zero struct lifetimes (Aeneas-clean).
pub struct ReadyPreparer24 {
    pub prepared: Option<Result<PreparedCore24, PrepareCoreError24>>,
}

impl PaymentPreparer24 for ReadyPreparer24 {
    fn prepare(&mut self) -> Result<PreparedCore24, PrepareCoreError24> {
        match self.prepared.take() {
            Some(r) => r,
            None => Err(PrepareCoreError24::ExternalIo),
        }
    }
}

/// Outermost translated pure browser payment entry point: runs `prepare_payment_core_24_with_digest`
/// (including `Bridge24` fixed-8-lane reads, `PairForestLaneState24`/`PairForestCheckpoint24`
/// decoding, `client_wallet::prepare_24`, `CanonicalTraceBuilderCore24`, and `prepare_finalize_*`)
/// and chains directly into `browser_payment_new_24_with_mode` with `NonceProverBackendCore24`.
#[allow(clippy::too_many_arguments)]
pub fn browser_payment_execute_24_with_mode<
    T: RpcBridgeTransport24,
    H: PrepareHost24,
    R: RawTraceBuilder24,
    N: NonceStoreDriver24,
    S: SweepHost24,
    D: Digest32,
>(
    input: &PrepareInput24,
    live_leaves: &[Vec<PairLeafWitness24>; 8],
    anchor_leaves: &[Vec<PairLeafWitness24>; 8],
    transport: &mut T,
    host: &mut H,
    trace_builder: &mut CanonicalTraceBuilderCore24<R>,
    parallel: bool,
    driver: N,
    sweep_host: S,
    digest: D,
) -> Result<BrowserPaymentCore24, BrowserPaymentError24> {
    let prep = prepare_payment_core_24_with_digest(
        input,
        live_leaves,
        anchor_leaves,
        transport,
        host,
        trace_builder,
        digest,
    );
    let mut preparer = ReadyPreparer24 {
        prepared: Some(prep),
    };
    let backend = NonceProverBackendCore24 { driver, sweep_host };
    browser_payment_new_24_with_mode(&mut preparer, parallel, backend, digest)
}

/// Host `Digest32` instantiation (`HostDigest24`) of `browser_payment_execute_24_with_mode`.
#[allow(clippy::too_many_arguments)]
pub fn browser_payment_execute_24_host_with_mode<
    T: RpcBridgeTransport24,
    H: PrepareHost24,
    R: RawTraceBuilder24,
    N: NonceStoreDriver24,
    S: SweepHost24,
>(
    input: &PrepareInput24,
    live_leaves: &[Vec<PairLeafWitness24>; 8],
    anchor_leaves: &[Vec<PairLeafWitness24>; 8],
    transport: &mut T,
    host: &mut H,
    trace_builder: &mut CanonicalTraceBuilderCore24<R>,
    parallel: bool,
    driver: N,
    sweep_host: S,
) -> Result<BrowserPaymentCore24, BrowserPaymentError24> {
    browser_payment_execute_24_with_mode(
        input,
        live_leaves,
        anchor_leaves,
        transport,
        host,
        trace_builder,
        parallel,
        driver,
        sweep_host,
        HostDigest24,
    )
}

impl BrowserPaymentCore24 {
    pub fn body_len_24(&self) -> usize {
        self.body.len()
    }

    pub fn proof_len_24(&self) -> usize {
        self.proof_bytes
    }

    pub fn attempt_24(&self) -> u8 {
        self.attempt
    }

    pub fn encode_request_24(&self) -> Result<[u8; TERMINAL_REQUEST_24_BYTES], ()> {
        self.request.encode()
    }
}

struct WasmNonceStoreDriver;

impl NonceStoreDriver24 for WasmNonceStoreDriver {
    fn prove_sequential(
        &mut self,
        statement: &PairForestTerminalStatement24,
        trace: &Trace24,
        variant: Variant,
    ) -> Result<(Vec<u8>, [usize; 4], u8), VerifierError> {
        prove_f5w24_with_nonce_store(statement, trace, variant, reserve_nonce, None)
    }

    fn prove_parallel<S: SweepHost24>(
        &mut self,
        statement: &PairForestTerminalStatement24,
        trace: &Trace24,
        variant: Variant,
        _sweep_host: &mut S,
    ) -> Result<(Vec<u8>, [usize; 4], u8), VerifierError> {
        prove_f5w24_with_nonce_store(statement, trace, variant, reserve_nonce, Some(sweep))
    }
}

fn js(e: impl std::fmt::Debug) -> JsValue {
    JsValue::from_str(&format!("{e:?}"))
}

#[wasm_bindgen]
pub struct BrowserPayment {
    config: Value,
    request: PairForestTerminalRequest24,
    body: Vec<u8>,
    proof_bytes: usize,
    attempt: u8,
    rpc: Bridge24,
}

#[wasm_bindgen]
impl BrowserPayment {
    #[wasm_bindgen(constructor)]
    pub fn new(config: &str, parallel: bool) -> Result<BrowserPayment, JsValue> {
        let config: Value = serde_json::from_str(config).map_err(js)?;
        let parsed = parse_payment_24(&config).map_err(js)?;
        let mut rpc = Bridge24::new();
        let mut transport = ReadRpcTransportAdapter24 {
            rpc: &mut rpc,
            d: &parsed.deployment,
            master: parsed.master,
            ckpt_seq: parsed.input.ckpt_seq,
            lane_pks: [solana_program::pubkey::Pubkey::default(); 8],
            err_msg: None,
        };
        let mut host = HostPrepareHost24 {
            d: &parsed.deployment,
            master: parsed.master,
            change_opening: parsed.change_opening,
            change_key: parsed.change_key,
            rec_opening: parsed.rec_opening,
            recipient_xwing: parsed.recipient_xwing,
            spent_tag: parsed.spent_tag,
            err_msg: None,
        };
        let mut trace_builder = CanonicalTraceBuilderCore24::new(HostRawTraceBuilder24);
        let core = match browser_payment_execute_24_host_with_mode(
            &parsed.input,
            &parsed.live_leaves,
            &parsed.anchor_leaves,
            &mut transport,
            &mut host,
            &mut trace_builder,
            parallel,
            WasmNonceStoreDriver,
            WasmSweepHost,
        ) {
            Ok(c) => c,
            Err(BrowserPaymentError24::Prepare(e)) => {
                return Err(js(format_prepare_error_24(
                    e,
                    parsed.withdrawal,
                    parsed.deployment.is_native_sol(),
                    transport.err_msg,
                    host.err_msg,
                    trace_builder.last_error,
                )));
            }
            Err(BrowserPaymentError24::Publish(e)) => return Err(js(e)),
        };

        Ok(Self {
            config,
            request: core.request,
            body: core.body,
            proof_bytes: core.proof_bytes,
            attempt: core.attempt,
            rpc,
        })
    }

    pub fn body(&self) -> Vec<u8> {
        self.body.clone()
    }

    pub fn proof_len(&self) -> usize {
        self.proof_bytes
    }

    pub fn attempt(&self) -> u8 {
        self.attempt
    }

    pub fn request_hex(&self) -> Result<String, JsValue> {
        Ok(hex(&self.request.encode().map_err(js)?))
    }

    pub fn set_destination_pays_exact_cost(&mut self, cost: u64) {
        self.config["destination_pays_exact_cost"] = json!(cost);
    }

    pub fn settle(&mut self) -> Result<String, JsValue> {
        let settlement = verify_settlement_24(&self.config, &self.request, &mut self.rpc).map_err(js)?;
        Ok(json!({
            "request": self.request_hex()?,
            "settlement": settlement,
            "proof_bytes": self.proof_bytes,
            "attempt": self.attempt,
            "closed": true,
        })
        .to_string())
    }
}

#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(catch, js_name = aspisSweep)]
    fn run_sweep(phase: u8, packed: &[u8], salt: &[u8]) -> Result<Vec<u8>, JsValue>;
}
struct WasmSweepHost;

impl SweepHost24 for WasmSweepHost {
    fn run_sweep(&mut self, phase: u8, packed: &[u8], salt: &[u8]) -> Result<Vec<u8>, ()> {
        run_sweep(phase, packed, salt).map_err(|_| ())
    }
}

fn sweep(phase: u8, packed: &[u8], salt: &[u8])
    -> Result<Vec<u8>, aspis_r1_cost_probe::verifier::Error> {
    sweep_phase_dispatch_24(&mut WasmSweepHost, phase, packed, salt)
}


#[cfg(feature = "bench-split")]
#[wasm_bindgen]
pub fn bench_split_prove(data: &[u8], parallel: bool) -> Result<Vec<u8>, JsValue> {
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::f5w24_types::{
        IncrementalMerkleTree24, PairLatePublicStatement24, PairLiveSnapshot24,
        PairVerifiedAfterstate24, PaymentPublic24,
    };
    if data.len() != 2037 + 27 * 1024 * 4 {
        return Err(js("bad bench input length"));
    }
    let (b, raw) = data.split_at(2037);
    let payment = PaymentPublic24::decode(&b[8..324]).map_err(|_| js("payment decode"))?;
    let live = IncrementalMerkleTree24::decode(&b[341..1189]).map_err(|_| js("live decode"))?;
    let stmt = PairForestTerminalStatement24 {
        payment,
        transition: PairLatePublicStatement24 {
            output_lane: b[324],
            checkpoint_sequence: u64::from_le_bytes(b[325..333].try_into().unwrap()),
            live_snapshot: PairLiveSnapshot24 {
                pool: payment.pool(),
                deployment_domain: payment.deployment_domain(),
                sequence: u64::from_le_bytes(b[333..341].try_into().unwrap()),
                next_pair_index: live.next_leaf_index,
                current_root: live.root,
                frontier: live.frontier,
            },
            candidate_afterstate: PairVerifiedAfterstate24::decode(&b[1189..])
                .map_err(|_| js("afterstate decode"))?,
        },
    };
    if stmt.encode_public_bytes().map_err(|_| js("stmt encode"))? != b {
        return Err(js("statement public bytes mismatch"));
    }
    let mut trace = Trace24::zero();
    let mut words = raw.chunks_exact(4);
    for col in trace.state.iter_mut().chain(trace.aux.iter_mut()) {
        for x in col {
            *x = M31(u32::from_le_bytes(words.next().unwrap().try_into().unwrap()));
        }
    }
    thread_local! {
        static BENCH_USED: RefCell<std::collections::BTreeSet<([u8; 32], [u8; 32])>> =
            const { RefCell::new(std::collections::BTreeSet::new()) };
    }
    let (mut proof, _, attempt) = prove_f5w24_with_nonce_store(
        &stmt,
        &trace,
        Variant::S2,
        |a, b| BENCH_USED.with(|set| set.borrow_mut().insert((*a, *b))),
        if parallel { Some(sweep) } else { None },
    )
    .map_err(js)?;
    if proof.len() != PROOF_BYTES {
        return Err(js("unexpected proof length"));
    }
    proof.push(attempt);
    Ok(proof)
}
