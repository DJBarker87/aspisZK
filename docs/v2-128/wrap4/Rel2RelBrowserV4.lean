import Wrap4Predicate
import Wrap4Step4
import SubmittedBound15

/-!
# Rel2RelBrowserV4 — Unified Live-Oracle, Full-`AS2REL01` Browser Privacy from `BrowserPayment::new`

Closes Findings 2 and 3 of `docs/v2-128/REFEREE-WRAP2.md` in a single combined theorem over the
`V2-PIN-5R8` client extraction `AspisV2Wrap4` (zero new axioms, wired directly to pinned
`V2-PIN-5` `AspisV2` `323ccaad`, `AspisV2Prover` `6dd16b61`, and `AspisV2Client` `dd53cea7`):

1. **Single combined headline theorem (`privacy_browser_payment_new_v2_ro_framed`)**:
   - Starts from the emitted pure core of `BrowserPayment::new`
     (`AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_mode`, supporting both
     `parallel = false` and `parallel = true` via `BrowserProverAdapter24` and `NonceProverBackend24`),
   - Feeds the **live random oracle** `H x z` directly into pinned `V2-PIN-5` `AspisV2`
     `verify_unobserved` via `roDigest32At (H x z)`,
   - Exposes the **complete `AS2REL01` framed relayer payload** `BrowserPaymentCore24.body`
     (dropping private prover `_ranks`),
   - Ties the verified statement directly to the prover's `st x j = Construction.published (args x j) (ok x j)`
     via `wrap4StmtOfClient`,
   - Needs only the single minimal verification premise `Wrap4ProofVerified` (proved non-vacuously
     satisfiable by an actual 65,372-byte `V2-PIN-5` withdrawal proof `ae8c6915...` in
     `Wrap4Witness.lean`), because request encoding, candidate-afterstate encoding, and carrier
     length guards (`≤ 65535`) are executed identically by both sides (`publicFrame24`),
   - Establishes `Close (real) (simulation e keys pay client) (620901 / 10^45 + (1 / 2^211 + discrepancy ...))`
     with `620901 / 10^45 + 1 / 2^211 < 1 / 2^130`.
2. **Host-path headline corollary (`privacy_browser_payment_new_host_v2_ro_framed`)**:
   - States the same combined theorem directly on `AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_host_with_mode`
     (using the `HostDigest24` ZST adapter forwarding `aspis_prover::host_hashv` to pinned
     `AspisV2Prover.aspis_prover.host_hashv`) under `HostOracle (H x z)`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

noncomputable section
namespace V2.Wrap4

open Aeneas Aeneas.Std Result ControlFlow
open V2.Coupling V2.Coupling.Fifteen
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Twelve Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof
open scoped Classical V2.Sound.Concrete

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual

/-! ## 1. Byte bijection, client-statement conversion, and `HostDigest24` bridge -/

def u8OfByte (b : UInt8) : Std.U8 :=
  UScalar.ofNatCore b.toNat (by have := b.toNat_lt; change b.toNat < 2 ^ 8; omega)

theorem u8OfByte_byte (x : Std.U8) : u8OfByte (ProverRefine2.byte x) = x := by
  apply UScalar.eq_of_val_eq
  rw [u8OfByte, UScalar.ofNatCore_val_eq, ProverRefine2.byte_val]

def ofBytes (bs : Bytes) : List Std.U8 := bs.map u8OfByte

theorem ofBytes_bytes (l : List Std.U8) : ofBytes (ProverRefine2.bytes l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change u8OfByte (ProverRefine2.byte x) :: ofBytes (ProverRefine2.bytes xs) = x :: xs
    rw [u8OfByte_byte, ih]

theorem ofBytes_length (bs : Bytes) : (ofBytes bs).length = bs.length := by
  simp [ofBytes]

/-- Structural conversion from `AspisV2Client.PaymentPublic24` (produced by `Construction.published`)
    into `AspisV2Wrap4.PaymentPublic24`. -/
def wrap4PaymentOfClient
    (p : AspisV2Client.aspis_statement.pool_v1.f5w24_types.PaymentPublic24) :
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PaymentPublic24 :=
  match p with
  | .PrivateTransfer t =>
    .PrivateTransfer
      { pool := t.pool
        deployment_domain := t.deployment_domain
        anchor_sequence := t.anchor_sequence
        anchor_root := t.anchor_root
        nullifier := t.nullifier
        asset_id := t.asset_id
        recipient_commitment := t.recipient_commitment
        change_commitment := t.change_commitment
        fee_amount := t.fee_amount
        fee_payout_token_account := t.fee_payout_token_account
        delivery_digest := t.delivery_digest }
  | .Withdrawal w =>
    .Withdrawal
      { pool := w.pool
        deployment_domain := w.deployment_domain
        anchor_sequence := w.anchor_sequence
        anchor_root := w.anchor_root
        nullifier := w.nullifier
        asset_id := w.asset_id
        amount := w.amount
        destination_token_account := w.destination_token_account
        change_commitment := w.change_commitment
        fee_amount := w.fee_amount
        fee_payout_token_account := w.fee_payout_token_account
        delivery_digest := w.delivery_digest }

/-- Structural conversion from `AspisV2Client.PairForestTerminalStatement24`
    (`st x j = Construction.published (args x j) (ok x j)`) into `AspisV2Wrap4`. -/
def wrap4StmtOfClient
    (s : AspisV2Client.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24) :
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24 :=
  { payment := wrap4PaymentOfClient s.payment
    transition :=
      { live_snapshot :=
          { pool := s.transition.live_snapshot.pool
            deployment_domain := s.transition.live_snapshot.deployment_domain
            sequence := s.transition.live_snapshot.sequence
            next_pair_index := s.transition.live_snapshot.next_pair_index
            current_root := s.transition.live_snapshot.current_root
            frontier := s.transition.live_snapshot.frontier }
        candidate_afterstate :=
          { next_pair_index := s.transition.candidate_afterstate.next_pair_index
            next_root := s.transition.candidate_afterstate.next_root
            next_frontier := s.transition.candidate_afterstate.next_frontier }
        output_lane := s.transition.output_lane
        checkpoint_sequence := s.transition.checkpoint_sequence } }

/-- Under `HostOracle H`, the emitted `HostDigest24` ZST `Digest32` instance used by
    `browser_payment_new_24_host_with_mode` equals `roDigest32At H`. -/
theorem hostDigest24_eq_roDigest32At {H : ROFunction} (hHost : HostOracle H) :
    AspisV2Wrap4.note_format_v2.HostDigest24.Insts.Aspis_coreDigestDigest32 = roDigest32At H := by
  have hcopy :
      AspisV2Wrap4.note_format_v2.HostDigest24.Insts.CoreMarkerCopy =
      AspisV2.SolanaDigest.Insts.CoreMarkerCopy := rfl
  have hdig :
      AspisV2Wrap4.note_format_v2.HostDigest24.Insts.Aspis_coreDigestDigest32.digest =
      (roDigest32At H).digest := by
    funext _ parts
    exact hHost parts
  have hdigInto :
      AspisV2Wrap4.aspis_core.digest.Digest32.digest_into.default
        AspisV2Wrap4.note_format_v2.HostDigest24.Insts.Aspis_coreDigestDigest32 =
      (roDigest32At H).digest_into := by
    funext _ parts _
    exact hHost parts
  unfold AspisV2Wrap4.note_format_v2.HostDigest24.Insts.Aspis_coreDigestDigest32 roDigest32At
  congr 1

/-! ## 2. Connecting `Retry5.Output` into emitted `BrowserPayment::new` (`browser_payment_new_24_with_mode`) -/

/-- Structural conversion from `AspisV2Prover.verifier.Error` to `AspisV2Wrap4.verifier.Error`. -/
def toWrap4Error (e : AspisV2Prover.verifier.Error) :
    AspisV2Wrap4.aspis_r1_cost_probe.verifier.Error :=
  match e with
  | .Parse => .Parse
  | .Semantic => .Semantic
  | .Transcript => .Transcript
  | .Relation => .Relation
  | .Merkle => .Merkle
  | .Query => .Query
  | .Checkpoint => .Checkpoint
  | .Allocation => .Allocation
  | .Rejected => .Rejected
  | .AttemptsExhausted => .AttemptsExhausted
  | .Entropy => .Entropy

/-- A `NonceProverBackend24` adapter backed by the exact `Retry5.Output` returned by the
    multi-attempt `AspisV2Client` / `AspisV2Prover` durable-storage execution (for both
    single-thread `parallel = false` and parallel `parallel = true` sweep modes). -/
def backendOfRetry5 (o : Retry5.Output) :
    AspisV2Wrap4.browser_payment_v2.NonceProverBackend24 Unit where
  prove_with_mode := fun _ _ _ _ _ =>
    Std.bind o fun r =>
      match r with
      | .Ok (proof, ranks, attempt) => .ok (.Ok (proof, ranks, attempt), ())
      | .Err e => .ok (.Err (toWrap4Error e), ())

/-- A `PaymentPreparer24` adapter delivering a prepared payment core `PreparedCore24`. -/
def preparerOfCore (p : AspisV2Wrap4.local_payment_v2.PreparedCore24) :
    AspisV2Wrap4.browser_payment_v2.PaymentPreparer24 Unit where
  prepare := fun _ => .ok (.Ok p, ())

/-- Build a `PreparedCore24` from public request, statement, witness trace, bump hints, and carrier. -/
def mkPreparedCore
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8) :
    AspisV2Wrap4.local_payment_v2.PreparedCore24 :=
  { request := req, statement := stmt, trace := tr, bump_hints := hints, carrier := carrier }

/-- Execute the unmodified emitted Rust `BrowserPayment::new` pure core
    `AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_mode`
    on a prepared payment, parallel flag, digest provider, and multi-attempt prover receipt `o`. -/
def emittedBrowserNewCall {HD : Type}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8)
    (parallel : Bool) (o : Retry5.Output) :
    Result ((core.result.Result AspisV2Wrap4.browser_payment_v2.BrowserPaymentCore24
      AspisV2Wrap4.browser_payment_v2.BrowserPaymentError24) × Unit) :=
  AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_mode
    (preparerOfCore (mkPreparedCore req stmt tr hints carrier))
    (backendOfRetry5 o) dInst () parallel () digest

/-- Execute the unmodified emitted Rust `BrowserPayment::new` host entry point
    `AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_host_with_mode`
    (wired through `HostDigest24` and pinned `AspisV2Prover.aspis_prover.host_hashv`). -/
def emittedBrowserNewHostCall
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8)
    (parallel : Bool) (o : Retry5.Output) :
    Result ((core.result.Result AspisV2Wrap4.browser_payment_v2.BrowserPaymentCore24
      AspisV2Wrap4.browser_payment_v2.BrowserPaymentError24) × Unit) :=
  AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_host_with_mode
    (preparerOfCore (mkPreparedCore req stmt tr hints carrier))
    (backendOfRetry5 o) () parallel ()

theorem emittedBrowserNewHostCall_eq_ro {H : ROFunction} (hHost : HostOracle H)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8)
    (parallel : Bool) (o : Retry5.Output) :
    emittedBrowserNewHostCall req stmt tr hints carrier parallel o =
      emittedBrowserNewCall (roDigest32At H) () req stmt tr hints carrier parallel o := by
  unfold emittedBrowserNewHostCall emittedBrowserNewCall
    AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_host_with_mode
  rw [hostDigest24_eq_roDigest32At hHost]

/-- Full `AS2REL01` browser publication observation (complete `BrowserPaymentCore24.body` bytes
    and attempt index `< 8`, or the non-published failure class). -/
inductive BrowserObs where
  | failedSeed
  | failedScan
  | exhausted
  | published (attempt : Fin 8) (body : Bytes)

/-- Project the unmodified emitted `browser_payment_new_24_with_mode` output directly to the
    complete `AS2REL01` framed relayer payload `BrowserObs`. -/
def observeBrowserNewFramed {HD : Type}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8)
    (parallel : Bool) (o : Retry5.Output) : BrowserObs :=
  match (emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel o).match with
  | .ok (.Ok core, ()) =>
    if h : core.attempt.val < 8 then
      .published ⟨core.attempt.val, h⟩ (ProverRefine2.bytes core.body.val)
    else .failedSeed
  | .ok (.Err (.Publish (.Prover .Transcript)), ()) => .failedScan
  | .ok (.Err (.Publish (.Prover .AttemptsExhausted)), ()) => .exhausted
  | _ => .failedSeed

/-- Project the unmodified emitted `browser_payment_new_24_host_with_mode` output directly to
    the complete `AS2REL01` framed relayer payload `BrowserObs`. -/
def observeBrowserNewHostFramed
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8)
    (parallel : Bool) (o : Retry5.Output) : BrowserObs :=
  match (emittedBrowserNewHostCall req stmt tr hints carrier parallel o).match with
  | .ok (.Ok core, ()) =>
    if h : core.attempt.val < 8 then
      .published ⟨core.attempt.val, h⟩ (ProverRefine2.bytes core.body.val)
    else .failedSeed
  | .ok (.Err (.Publish (.Prover .Transcript)), ()) => .failedScan
  | .ok (.Err (.Publish (.Prover .AttemptsExhausted)), ()) => .exhausted
  | _ => .failedSeed

/-- Pure, oracle-independent `AS2REL01` public framing post-processor:
    checks proof length (`65372`), encodes `req` and `stmt.transition.candidate_afterstate`,
    checks `carrier.val.length ≤ 65535`, and builds `expectedRelayBody`. Uses ZERO oracle
    queries, so `compileFramedBrowserClient` is completely independent of the live oracle `H`. -/
def publicFrame24
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8)
    (r : Wire.Result) : BrowserObs :=
  match r with
  | .failedSeed => .failedSeed
  | .failedScan => .failedScan
  | .exhausted => .exhausted
  | .proof a b =>
    if b.length = 65372 then
      match (AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req).match with
      | .ok (.Ok req_b) =>
        match (AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
            stmt.transition.candidate_afterstate).match with
        | .ok after_b =>
          if carrier.val.length ≤ 65535 then
            .published a
              (ProverRefine2.bytes (expectedRelayBody req_b after_b (ofBytes b) hints (alloc.vec.Vec.deref carrier)))
          else .failedSeed
        | _ => .failedSeed
      | _ => .failedSeed
    else .failedSeed

/-! ## 3. Exact step-by-step reduction of `emittedBrowserNewCall` -/

private theorem browserProverAdapter_prove_eq (o : Retry5.Output) (parallel : Bool)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (v : AspisV2Wrap4.aspis_r1_cost_probe.transport.Variant) :
    (AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24
      (backendOfRetry5 o)).prove { parallel := parallel, backend := () } stmt tr v =
      (Std.bind o fun r =>
        match r with
        | .Ok (proof, ranks, attempt) =>
          .ok (.Ok (proof, ranks, attempt), { parallel := parallel, backend := () })
        | .Err e =>
          .ok (.Err (toWrap4Error e), { parallel := parallel, backend := () })) := by
  change AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24.prove
    (backendOfRetry5 o) { parallel := parallel, backend := () } stmt tr v = _
  unfold AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24.prove
  rw [select_sweep_mode_24_spec, bind_ok]
  have hba : ∀ {α β γ : Type _} (x : Result α) (f : α → Result β) (g : β → Result γ),
      Std.bind (Std.bind x f) g = Std.bind x (fun a => Std.bind (f a) g) :=
    fun x f g => bind_assoc x f g
  cases parallel <;> simp only [Bool.false_eq_true, ite_false, ite_true, backendOfRetry5]
  all_goals
    rw [hba]
    congr 1; funext r
    cases r with
    | Ok p =>
      rcases p with ⟨proof, ranks, attempt⟩
      simp [bind_ok]
    | Err e => simp [bind_ok]

private theorem emittedBrowserNewCall_unfold {HD : Type}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8)
    (parallel : Bool) (o : Retry5.Output) :
    emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel o =
      (do
        let (r1, _) ←
          AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
            (AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24
              (backendOfRetry5 o))
            dInst req stmt tr hints (alloc.vec.Vec.deref carrier)
            { parallel := parallel, backend := () } digest
        match r1 with
        | .Ok pub_ =>
          ok (.Ok { request := req, body := pub_.body, proof_bytes := pub_.proof_bytes,
                    attempt := pub_.attempt }, ())
        | .Err e => ok (.Err (.Publish e), ())) := by
  unfold emittedBrowserNewCall
    AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_mode
  have hprep := browser_payment_new_24_prep_ok
    (preparerOfCore (mkPreparedCore req stmt tr hints carrier))
    (AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24
      (backendOfRetry5 o))
    dInst () () { parallel := parallel, backend := () } digest
    (mkPreparedCore req stmt tr hints carrier) rfl
  rw [hprep]
  have hba : ∀ {α β γ : Type _} (x : Result α) (f : α → Result β) (g : β → Result γ),
      Std.bind (Std.bind x f) g = Std.bind x (fun a => Std.bind (f a) g) :=
    fun x f g => bind_assoc x f g
  rw [hba]
  congr 1; funext x
  rcases x with ⟨r1, p1⟩
  cases r1 <;> simp [bind_ok, mkPreparedCore]

private theorem emittedBrowserNewCall_div {HD : Type}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8) (parallel : Bool) :
    emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel .div = .div := by
  rw [emittedBrowserNewCall_unfold]
  unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
  rw [browserProverAdapter_prove_eq]
  simp only [bind_div]

private theorem emittedBrowserNewCall_vis {HD : Type}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8) (parallel : Bool)
    (e : RustEffect.Input) (k : RustEffect.Output e → Retry5.Output) :
    ∃ k', emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel (.vis e k) = .vis e k' := by
  rw [emittedBrowserNewCall_unfold]
  unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
  rw [browserProverAdapter_prove_eq]
  simp only [bind_vis]
  exact ⟨_, rfl⟩

private theorem emittedBrowserNewCall_err {HD : Type}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8) (parallel : Bool)
    (e : AspisV2Prover.verifier.Error) :
    emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel (.ok (.Err e)) =
      .ok (.Err (.Publish (.Prover (toWrap4Error e))), ()) := by
  rw [emittedBrowserNewCall_unfold]
  have hprove :
      (AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24
        (backendOfRetry5 (.ok (.Err e)))).prove { parallel := parallel, backend := () } stmt tr .S2 =
      .ok (.Err (toWrap4Error e), { parallel := parallel, backend := () }) := by
    rw [browserProverAdapter_prove_eq, bind_ok]
  rw [prove_payment_for_publication_24_prover_err _ dInst req stmt tr hints
    (alloc.vec.Vec.deref carrier) _ _ digest (toWrap4Error e) hprove, bind_ok]
  rfl

private theorem emittedBrowserNewCall_ok_not_prover_err {HD : Type}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8) (parallel : Bool)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (e : AspisV2Wrap4.aspis_r1_cost_probe.verifier.Error) :
    emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel (.ok (.Ok (proof, ranks, attempt))) ≠
      .ok (.Err (.Publish (.Prover e)), ()) := by
  intro hcall
  rw [emittedBrowserNewCall_unfold] at hcall
  obtain ⟨⟨r1, p1⟩, hpub, hres⟩ := result_bind_eq_ok hcall
  cases r1 with
  | Ok pub_ =>
    have h' := Result.ok_injective hres
    cases (Prod.mk.inj h').1
  | Err pe =>
    have h' := Result.ok_injective hres
    have hpe : pe = .Prover e :=
      AspisV2Wrap4.browser_payment_v2.BrowserPaymentError24.Publish.inj
        (core.result.Result.Err.inj (Prod.mk.inj h').1)
    subst hpe
    have hprove :
        (AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24
          (backendOfRetry5 (.ok (.Ok (proof, ranks, attempt))))).prove
          { parallel := parallel, backend := () } stmt tr .S2 =
        .ok (.Ok (proof, ranks, attempt), { parallel := parallel, backend := () }) := by
      rw [browserProverAdapter_prove_eq, bind_ok]
    by_cases hlen : proof.val.length = 65372
    · unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest at hpub
      rw [hprove, bind_ok] at hpub
      change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = _ at hpub
      rw [wrap4_proof_bytes_eq, bind_ok] at hpub
      have hlen_eq : alloc.vec.Vec.len proof = 65372#usize := UScalar.eq_of_val_eq hlen
      simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false] at hpub
      obtain ⟨r2, _, hpub⟩ := result_bind_eq_ok hpub
      cases r2 with
      | Err _ =>
        have h'' := Result.ok_injective hpub
        cases (core.result.Result.Err.inj (Prod.mk.inj h'').1)
      | Ok _ =>
        obtain ⟨r3, _, hpub⟩ := result_bind_eq_ok hpub
        cases r3 with
        | Err _ =>
          have h'' := Result.ok_injective hpub
          cases (core.result.Result.Err.inj (Prod.mk.inj h'').1)
        | Ok req_b =>
          obtain ⟨after_b, _, hpub⟩ := result_bind_eq_ok hpub
          by_cases hcar : (alloc.vec.Vec.deref carrier).len > 65535#usize
          · simp only [hcar, ite_true] at hpub
            have h'' := Result.ok_injective hpub
            cases (core.result.Result.Err.inj (Prod.mk.inj h'').1)
          · simp only [hcar, ite_false] at hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            have h'' := Result.ok_injective hpub
            cases (Prod.mk.inj h'').1
    · have hbad := prove_payment_for_publication_24_bad_len _ dInst req stmt tr hints
        (alloc.vec.Vec.deref carrier) _ _ digest proof ranks attempt hprove hlen
      rw [hbad] at hpub
      have h'' := Result.ok_injective hpub
      cases (core.result.Result.Err.inj (Prod.mk.inj h'').1)

private theorem emittedBrowserNewCall_ok_attempt_eq {HD : Type}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8) (parallel : Bool)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (bp : AspisV2Wrap4.browser_payment_v2.BrowserPaymentCore24)
    (hcall : emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel
      (.ok (.Ok (proof, ranks, attempt))) = .ok (.Ok bp, ())) :
    bp.attempt = attempt := by
  rw [emittedBrowserNewCall_unfold] at hcall
  obtain ⟨⟨r1, p1⟩, hpub, hres⟩ := result_bind_eq_ok hcall
  cases r1 with
  | Err _ =>
    have h' := Result.ok_injective hres
    cases (Prod.mk.inj h').1
  | Ok pub_ =>
    have h' := Result.ok_injective hres
    have hcore := core.result.Result.Ok.inj (Prod.mk.inj h').1
    rw [← hcore]
    change pub_.attempt = attempt
    have hprove :
        (AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24
          (backendOfRetry5 (.ok (.Ok (proof, ranks, attempt))))).prove
          { parallel := parallel, backend := () } stmt tr .S2 =
        .ok (.Ok (proof, ranks, attempt), { parallel := parallel, backend := () }) := by
      rw [browserProverAdapter_prove_eq, bind_ok]
    by_cases hlen : proof.val.length = 65372
    · unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest at hpub
      rw [hprove, bind_ok] at hpub
      change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = _ at hpub
      rw [wrap4_proof_bytes_eq, bind_ok] at hpub
      have hlen_eq : alloc.vec.Vec.len proof = 65372#usize := UScalar.eq_of_val_eq hlen
      simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false] at hpub
      obtain ⟨r2, _, hpub⟩ := result_bind_eq_ok hpub
      cases r2 with
      | Err _ =>
        have h'' := Result.ok_injective hpub
        cases (Prod.mk.inj h'').1
      | Ok _ =>
        obtain ⟨r3, _, hpub⟩ := result_bind_eq_ok hpub
        cases r3 with
        | Err _ =>
          have h'' := Result.ok_injective hpub
          cases (Prod.mk.inj h'').1
        | Ok req_b =>
          obtain ⟨after_b, _, hpub⟩ := result_bind_eq_ok hpub
          by_cases hcar : (alloc.vec.Vec.deref carrier).len > 65535#usize
          · simp only [hcar, ite_true] at hpub
            have h'' := Result.ok_injective hpub
            cases (Prod.mk.inj h'').1
          · simp only [hcar, ite_false] at hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            have hpub := lift_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            obtain ⟨_, _, hpub⟩ := result_bind_eq_ok hpub
            have h'' := Result.ok_injective hpub
            have hp := core.result.Result.Ok.inj (Prod.mk.inj h'').1
            rw [← hp]
    · have hbad := prove_payment_for_publication_24_bad_len _ dInst req stmt tr hints
        (alloc.vec.Vec.deref carrier) _ _ digest proof ranks attempt hprove hlen
      rw [hbad] at hpub
      have h'' := Result.ok_injective hpub
      cases (Prod.mk.inj h'').1

/-! ## 4. Exact pointwise equivalence: live-oracle `observeBrowserNewFramed` = oracle-free `publicFrame24` -/

/-- **Pointwise bridge**: for ANY digest provider `(dInst, digest)` (including the live random
    oracle `roDigest32At (H x z)`), ANY `parallel : Bool`, and ANY prover receipt `o` satisfying
    only `Wrap4ProofVerified dInst digest stmt o`, observing the complete `AS2REL01` body of
    emitted `browser_payment_new_24_with_mode` equals applying the pure, oracle-free `publicFrame24`
    post-processor to `Coupling.observe (fun _ => .failedSeed) o`. -/
theorem observeBrowserNewFramed_eq_publicFrame24 {HD : Type}
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8) (parallel : Bool)
    (o : Retry5.Output)
    (hver : Wrap4ProofVerified dInst digest stmt o) :
    observeBrowserNewFramed dInst digest req stmt tr hints carrier parallel o =
      publicFrame24 req stmt hints carrier (Coupling.observe (fun _ => .failedSeed) o) := by
  cases o using Result.cases with
  | div =>
    simp only [observeBrowserNewFramed, emittedBrowserNewCall_div, Result.match.div,
      Coupling.observe, publicFrame24]
  | vis e k =>
    obtain ⟨k', hk'⟩ := emittedBrowserNewCall_vis dInst digest req stmt tr hints carrier parallel e k
    simp only [observeBrowserNewFramed, hk', Result.match.vis, Coupling.observe, publicFrame24]
  | ret r =>
    cases r with
    | Err e =>
      have herr := emittedBrowserNewCall_err dInst digest req stmt tr hints carrier parallel e
      cases e <;>
        simp [observeBrowserNewFramed, herr, Result.match.ok, toWrap4Error,
          Coupling.observe, publicFrame24]
    | Ok p =>
      rcases p with ⟨proof, ranks, attempt⟩
      by_cases hatt : attempt.val < 8
      · obtain ⟨hlen, hok⟩ := hver proof ranks attempt rfl hatt
        have hobs_rhs : Coupling.observe (fun _ => .failedSeed) (.ok (.Ok (proof, ranks, attempt))) =
            .proof ⟨attempt.val, hatt⟩ (ProverRefine2.bytes proof.val) := by
          simp [Coupling.observe, hatt]
        rw [hobs_rhs]
        have hblen : (ProverRefine2.bytes proof.val).length = 65372 := by
          rw [ProverRefine2.bytes, List.length_map, hlen]
        have hprove :
            (AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24
              (backendOfRetry5 (.ok (.Ok (proof, ranks, attempt))))).prove
              { parallel := parallel, backend := () } stmt tr .S2 =
            .ok (.Ok (proof, ranks, attempt), { parallel := parallel, backend := () }) := by
          rw [browserProverAdapter_prove_eq, bind_ok]
        have hlen_eq : alloc.vec.Vec.len proof = 65372#usize := UScalar.eq_of_val_eq hlen
        -- Inspect `req.encode`
        cases hreq : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req using Result.cases with
        | div =>
          have hcall : emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel
              (.ok (.Ok (proof, ranks, attempt))) = .div := by
            rw [emittedBrowserNewCall_unfold]
            unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
            rw [hprove, bind_ok]
            change Std.bind (Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _) _ = _
            rw [wrap4_proof_bytes_eq, bind_ok]
            simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hok, bind_ok, hreq, bind_div]
          simp [observeBrowserNewFramed, hcall, Result.match.div, publicFrame24, hblen, hreq]
        | vis e k =>
          have hcall : ∃ k', emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel
              (.ok (.Ok (proof, ranks, attempt))) = .vis e k' := by
            rw [emittedBrowserNewCall_unfold]
            unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
            rw [hprove, bind_ok]
            change ∃ k', Std.bind (Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _) _ = .vis e k'
            rw [wrap4_proof_bytes_eq, bind_ok]
            simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hok, bind_ok, hreq, bind_vis]
            exact ⟨_, rfl⟩
          obtain ⟨k', hk'⟩ := hcall
          simp [observeBrowserNewFramed, hk', Result.match.vis, publicFrame24, hblen, hreq]
        | ret rreq =>
          cases rreq with
          | Err _ =>
            have hcall : emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel
                (.ok (.Ok (proof, ranks, attempt))) = .ok (.Err (.Publish .EncodeRequest), ()) := by
              rw [emittedBrowserNewCall_unfold]
              unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
              rw [hprove, bind_ok]
              change Std.bind (Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _) _ = _
              rw [wrap4_proof_bytes_eq, bind_ok]
              simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hok, bind_ok, hreq]
              rfl
            simp [observeBrowserNewFramed, hcall, Result.match.ok, publicFrame24, hblen, hreq]
          | Ok req_b =>
            -- Inspect `afterstate.encode`
            cases hafter : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
                stmt.transition.candidate_afterstate using Result.cases with
            | div =>
              have hcall : emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel
                  (.ok (.Ok (proof, ranks, attempt))) = .div := by
                rw [emittedBrowserNewCall_unfold]
                unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                rw [hprove, bind_ok]
                change Std.bind (Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _) _ = _
                rw [wrap4_proof_bytes_eq, bind_ok]
                simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hok, bind_ok, hreq, hafter, bind_div]
              simp [observeBrowserNewFramed, hcall, Result.match.div, publicFrame24, hblen, hreq, hafter]
            | vis e k =>
              have hcall : ∃ k', emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel
                  (.ok (.Ok (proof, ranks, attempt))) = .vis e k' := by
                rw [emittedBrowserNewCall_unfold]
                unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                rw [hprove, bind_ok]
                change ∃ k', Std.bind (Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _) _ = .vis e k'
                rw [wrap4_proof_bytes_eq, bind_ok]
                simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hok, bind_ok, hreq, hafter, bind_vis]
                exact ⟨_, rfl⟩
              obtain ⟨k', hk'⟩ := hcall
              simp [observeBrowserNewFramed, hk', Result.match.vis, publicFrame24, hblen, hreq, hafter]
            | ret after_b =>
              -- Inspect `carrier.val.length ≤ 65535`
              by_cases hcar : carrier.val.length ≤ 65535
              · have hcar' : (alloc.vec.Vec.deref carrier).val.length ≤ 65535 := by
                  simpa [alloc.vec.Vec.deref] using hcar
                obtain ⟨pub_, hpub_eq, _, hatt_eq, hbody_eq⟩ :=
                  prove_payment_for_publication_24_ok_spec _ dInst req stmt tr hints
                    (alloc.vec.Vec.deref carrier) _ _ digest proof ranks attempt req_b after_b
                    hprove hlen hok hreq hafter hcar'
                have hcall : emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel
                    (.ok (.Ok (proof, ranks, attempt))) =
                    .ok (.Ok { request := req, body := pub_.body, proof_bytes := pub_.proof_bytes,
                               attempt := pub_.attempt }, ()) := by
                  rw [emittedBrowserNewCall_unfold, hpub_eq, bind_ok]
                  rfl
                simp only [observeBrowserNewFramed, hcall, Result.match.ok, hatt_eq, hatt, _root_.dite_true,
                  publicFrame24, hblen, ite_true, hreq, hafter, hcar, hbody_eq, ofBytes_bytes]
              · have hcar_gt : (alloc.vec.Vec.deref carrier).len > 65535#usize := by
                  change (65535#usize).val < (alloc.vec.Vec.deref carrier).val.length
                  simp [alloc.vec.Vec.deref]; omega
                have hcall : emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel
                    (.ok (.Ok (proof, ranks, attempt))) = .ok (.Err (.Publish .CarrierLength), ()) := by
                  rw [emittedBrowserNewCall_unfold]
                  unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                  rw [hprove, bind_ok]
                  change Std.bind (Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _) _ = _
                  rw [wrap4_proof_bytes_eq, bind_ok]
                  simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hok, bind_ok,
                    hreq, hafter, hcar_gt, ite_true]
                  rfl
                simp [observeBrowserNewFramed, hcall, Result.match.ok, publicFrame24, hblen, hreq, hafter, hcar]
      · -- `¬ attempt.val < 8`: both sides return `.failedSeed`
        have hobs_rhs : Coupling.observe (fun _ => .failedSeed) (.ok (.Ok (proof, ranks, attempt))) = .failedSeed := by
          simp [Coupling.observe, hatt]
        rw [hobs_rhs, publicFrame24]
        cases hres : emittedBrowserNewCall dInst digest req stmt tr hints carrier parallel
            (.ok (.Ok (proof, ranks, attempt))) using Result.cases with
        | div => simp [observeBrowserNewFramed, hres, Result.match.div]
        | vis e k => simp [observeBrowserNewFramed, hres, Result.match.vis]
        | ret rv =>
          rcases rv with ⟨res, ⟨⟩⟩
          cases res with
          | Ok core =>
            have hatt_eq := emittedBrowserNewCall_ok_attempt_eq dInst digest req stmt tr hints
              carrier parallel proof ranks attempt core hres
            simp [observeBrowserNewFramed, hres, Result.match.ok, hatt_eq, hatt]
          | Err be =>
            cases be with
            | Prepare _ => simp [observeBrowserNewFramed, hres, Result.match.ok]
            | Publish pe =>
              cases pe with
              | Prover e =>
                exact False.elim (emittedBrowserNewCall_ok_not_prover_err dInst digest req stmt tr
                  hints carrier parallel proof ranks attempt e hres)
              | ProofLength | Verify _ | EncodeRequest | CarrierLength =>
                simp [observeBrowserNewFramed, hres, Result.match.ok]

/-! ## 5. Adaptive Campaign Drivers (Full `AS2REL01` Body from `BrowserPayment::new`) -/

/-- An adaptive observer receiving the complete `AS2REL01` framed relayer payload `BrowserObs`
    returned by `BrowserPayment::new` (`browser_payment_new_24_with_mode` / `_host_with_mode`). -/
inductive BrowserClient (I V : Type) : ℕ → ℕ → Type where
  | done : PMF V → BrowserClient I V 0 0
  | ask {n r : ℕ} : Bytes → (Digest → BrowserClient I V n r) → BrowserClient I V n (r + 1)
  | pay {n r : ℕ} : I → (BrowserObs → BrowserClient I V n r) → BrowserClient I V (n + 1) r

/-- Compile a `BrowserClient` into an oracle-independent `Wire.Client` by applying the purely
    public, oracle-free `publicFrame24` post-processor to every `Wire.Result`. -/
def compileFramedBrowserClient {I V : Type}
    (req : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → alloc.vec.Vec Std.U8) :
    {n r : ℕ} → BrowserClient I V n r → Wire.Client I V n r
  | _, _, .done v => .done v
  | _, _, .ask k f => .ask k (fun d => compileFramedBrowserClient req stmt hints carrier (f d))
  | _, _, .pay j f => .pay j (fun r =>
      compileFramedBrowserClient req stmt hints carrier
        (f (publicFrame24 (req j) (stmt j) (hints j) (carrier j) r)))

/-- Execute a `BrowserClient` directly against unmodified emitted
    `AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_mode` with live oracle
    `roDigest32At H`, returning the complete `AS2REL01` framed relayer payload `BrowserObs`. -/
def emittedBrowserNewFramedDrive {I V HD : Type}
    (H : MultiRho3.Hash) (a : Client.Hooks I)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → alloc.vec.Vec Std.U8)
    (parallel : I → Bool) :
    {n r : ℕ} → BrowserClient I V n r → (Fin n → Digest) → Client.Disk → PMF V
  | _, _, .done v, _, _ => v
  | _, _, .ask k f, s, d =>
      emittedBrowserNewFramedDrive H a dInst digest req stmt tr hints carrier parallel (f (H k)) s d
  | _, _, .pay j f, s, d => (a.plans j (s 0) d).bind fun plan =>
      let z := Client.receipt H a j (s 0) d plan
      emittedBrowserNewFramedDrive H a dInst digest req stmt tr hints carrier parallel
        (f (observeBrowserNewFramed dInst digest (req j) (stmt j) (tr j) (hints j) (carrier j)
          (parallel j) z.out))
        (Fin.tail s) z.disk

/-- Execute a `BrowserClient` directly against unmodified emitted
    `AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_host_with_mode` (`HostDigest24`),
    returning the complete `AS2REL01` framed relayer payload `BrowserObs`. -/
def emittedBrowserNewHostFramedDrive {I V : Type}
    (H : MultiRho3.Hash) (a : Client.Hooks I)
    (req : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → alloc.vec.Vec Std.U8)
    (parallel : I → Bool) :
    {n r : ℕ} → BrowserClient I V n r → (Fin n → Digest) → Client.Disk → PMF V
  | _, _, .done v, _, _ => v
  | _, _, .ask k f, s, d =>
      emittedBrowserNewHostFramedDrive H a req stmt tr hints carrier parallel (f (H k)) s d
  | _, _, .pay j f, s, d => (a.plans j (s 0) d).bind fun plan =>
      let z := Client.receipt H a j (s 0) d plan
      emittedBrowserNewHostFramedDrive H a req stmt tr hints carrier parallel
        (f (observeBrowserNewHostFramed (req j) (stmt j) (tr j) (hints j) (carrier j)
          (parallel j) z.out))
        (Fin.tail s) z.disk

theorem emittedBrowserNewFramedDrive_eq_clientDrive {I V HD : Type}
    (H : MultiRho3.Hash) (a : Client.Hooks I)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → alloc.vec.Vec Std.U8)
    (parallel : I → Bool)
    (hver : ∀ j s d plan,
      Wrap4ProofVerified dInst digest (stmt j) (Client.receipt H a j s d plan).out) :
    ∀ {n r : ℕ} (t : BrowserClient I V n r) (s : Fin n → Digest) (d : Client.Disk),
      emittedBrowserNewFramedDrive H a dInst digest req stmt tr hints carrier parallel t s d =
        Client.drive H a (fun _ => .failedSeed)
          (compileFramedBrowserClient req stmt hints carrier t) s d := by
  intro n r t
  induction t with
  | done v => intro _ _; rfl
  | ask k f ih =>
    intro s d
    exact ih (H k) s d
  | pay j f ih =>
    intro s d
    simp only [emittedBrowserNewFramedDrive, compileFramedBrowserClient, Client.drive]
    congr 1; funext plan
    rw [observeBrowserNewFramed_eq_publicFrame24 dInst digest (req j) (stmt j) (tr j)
      (hints j) (carrier j) (parallel j) (Client.receipt H a j (s 0) d plan).out
      (hver j (s 0) d plan)]
    exact ih _ _ _

theorem emittedBrowserNewHostFramedDrive_eq_ro {I V : Type}
    (H : MultiRho3.Hash) (hHost : HostOracle H) (a : Client.Hooks I)
    (req : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → alloc.vec.Vec Std.U8)
    (parallel : I → Bool) :
    ∀ {n r : ℕ} (t : BrowserClient I V n r) (s : Fin n → Digest) (d : Client.Disk),
      emittedBrowserNewHostFramedDrive H a req stmt tr hints carrier parallel t s d =
        emittedBrowserNewFramedDrive H a (roDigest32At H) () req stmt tr hints carrier parallel t s d := by
  intro n r t
  induction t with
  | done v => intro _ _; rfl
  | ask k f ih =>
    intro s d
    exact ih (H k) s d
  | pay j f ih =>
    intro s d
    simp only [emittedBrowserNewHostFramedDrive, emittedBrowserNewFramedDrive]
    congr 1; funext plan
    have hobs :
        observeBrowserNewHostFramed (req j) (stmt j) (tr j) (hints j) (carrier j) (parallel j)
          (Client.receipt H a j (s 0) d plan).out =
        observeBrowserNewFramed (roDigest32At H) () (req j) (stmt j) (tr j) (hints j) (carrier j)
          (parallel j) (Client.receipt H a j (s 0) d plan).out := by
      unfold observeBrowserNewHostFramed observeBrowserNewFramed
      rw [emittedBrowserNewHostCall_eq_ro hHost]
    rw [hobs]
    exact ih _ _ _

/-! ## 6. Outermost Translated Browser Entry (`browser_payment_execute_24_{with_mode,host_with_mode}`)

Restates the combined live-oracle + full-`AS2REL01` browser privacy theorem directly from
`AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_with_mode` and its host instantiation
`browser_payment_execute_24_host_with_mode` (invoked directly by `BrowserPayment::new` at runtime),
encompassing `prepare_payment_core_24_with_digest` (key/owner check, anchor forest locate,
nullifier/output-lane derivation, fixed-order 8-lane `Bridge24` read, checkpoint read, Option D1
salts, bump-hints assembly, `CanonicalTraceBuilderCore24` canonicality guards, `ASC8` carrier
digest binding), `ReadyPreparer24`, `NonceProverBackendCore24`, and `AS2REL01` publication. -/

/-- A `NonceStoreDriver24` adapter backed by the exact `Retry5.Output` returned by the
    multi-attempt `AspisV2Client` / `AspisV2Prover` durable-storage execution (for both
    `prove_sequential` when `parallel = false` and `prove_parallel` when `parallel = true`). -/
def driverOfRetry5 (o : Retry5.Output) :
    AspisV2Wrap4.browser_payment_v2.NonceStoreDriver24 Unit where
  prove_sequential := fun _ _ _ _ =>
    Std.bind o fun r =>
      match r with
      | .Ok (proof, ranks, attempt) => .ok (.Ok (proof, ranks, attempt), ())
      | .Err e => .ok (.Err (toWrap4Error e), ())
  prove_parallel := fun _ _ _ _ _ s =>
    Std.bind o fun r =>
      match r with
      | .Ok (proof, ranks, attempt) => .ok (.Ok (proof, ranks, attempt), (), s)
      | .Err e => .ok (.Err (toWrap4Error e), (), s)

/-- Trivial `SweepHost24` witness when parallel subworker sweeps are modelled through `Retry5.Output`. -/
def noopSweepHost : AspisV2Wrap4.browser_payment_v2.SweepHost24 Unit where
  run_sweep := fun _ _ _ _ => .ok (.Err (), ())

/-- Bundled pure inputs and host adapters for one execution of `browser_payment_execute_24_*`. -/
structure ExecuteEnv24 (T H R : Type) where
  input : AspisV2Wrap4.local_payment_v2.PrepareInput24
  live_leaves : Array (alloc.vec.Vec
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLeafWitness24) 8#usize
  anchor_leaves : Array (alloc.vec.Vec
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairLeafWitness24) 8#usize
  transport : T
  host : H
  trace_builder : AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R

/-- Execute the unmodified emitted Rust outermost browser payment entry
    `AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_with_mode`. -/
def emittedBrowserExecuteCall {T H R HD : Type}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (env : ExecuteEnv24 T H R) (parallel : Bool) (o : Retry5.Output) :
    Result ((core.result.Result AspisV2Wrap4.browser_payment_v2.BrowserPaymentCore24
      AspisV2Wrap4.browser_payment_v2.BrowserPaymentError24) × T × H ×
      (AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R)) :=
  AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_with_mode
    tInst hInst rInst (driverOfRetry5 o) noopSweepHost dInst
    env.input env.live_leaves env.anchor_leaves env.transport env.host env.trace_builder
    parallel () () digest

/-- Execute the unmodified emitted Rust outermost host entry
    `AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_host_with_mode`
    (wired through `HostDigest24` and invoked directly by `BrowserPayment::new`). -/
def emittedBrowserExecuteHostCall {T H R : Type}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (env : ExecuteEnv24 T H R) (parallel : Bool) (o : Retry5.Output) :
    Result ((core.result.Result AspisV2Wrap4.browser_payment_v2.BrowserPaymentCore24
      AspisV2Wrap4.browser_payment_v2.BrowserPaymentError24) × T × H ×
      (AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R)) :=
  AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_host_with_mode
    tInst hInst rInst (driverOfRetry5 o) noopSweepHost
    env.input env.live_leaves env.anchor_leaves env.transport env.host env.trace_builder
    parallel () ()

theorem emittedBrowserExecuteHostCall_eq_ro {T H R : Type}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    {HO : ROFunction} (hHost : HostOracle HO)
    (env : ExecuteEnv24 T H R) (parallel : Bool) (o : Retry5.Output) :
    emittedBrowserExecuteHostCall tInst hInst rInst env parallel o =
      emittedBrowserExecuteCall tInst hInst rInst (roDigest32At HO) () env parallel o := by
  unfold emittedBrowserExecuteHostCall emittedBrowserExecuteCall
    AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_host_with_mode
  rw [hostDigest24_eq_roDigest32At hHost]

/-- Project the unmodified emitted `browser_payment_execute_24_with_mode` output to `BrowserObs`. -/
def observeBrowserExecuteFramed {T H R HD : Type}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (env : ExecuteEnv24 T H R) (parallel : Bool) (o : Retry5.Output) : BrowserObs :=
  match (emittedBrowserExecuteCall tInst hInst rInst dInst digest env parallel o).match with
  | .ok (.Ok core, _, _, _) =>
    if h : core.attempt.val < 8 then
      .published ⟨core.attempt.val, h⟩ (ProverRefine2.bytes core.body.val)
    else .failedSeed
  | .ok (.Err (.Publish (.Prover .Transcript)), _, _, _) => .failedScan
  | .ok (.Err (.Publish (.Prover .AttemptsExhausted)), _, _, _) => .exhausted
  | _ => .failedSeed

/-- Project the unmodified emitted `browser_payment_execute_24_host_with_mode` output to `BrowserObs`. -/
def observeBrowserExecuteHostFramed {T H R : Type}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (env : ExecuteEnv24 T H R) (parallel : Bool) (o : Retry5.Output) : BrowserObs :=
  match (emittedBrowserExecuteHostCall tInst hInst rInst env parallel o).match with
  | .ok (.Ok core, _, _, _) =>
    if h : core.attempt.val < 8 then
      .published ⟨core.attempt.val, h⟩ (ProverRefine2.bytes core.body.val)
    else .failedSeed
  | .ok (.Err (.Publish (.Prover .Transcript)), _, _, _) => .failedScan
  | .ok (.Err (.Publish (.Prover .AttemptsExhausted)), _, _, _) => .exhausted
  | _ => .failedSeed

private theorem browserProverAdapter_core_prove_eq (o : Retry5.Output) (parallel : Bool)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr0 : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (v : AspisV2Wrap4.aspis_r1_cost_probe.transport.Variant) :
    (AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24
      (AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24.Insts.V2_browser_walletBrowser_payment_v2NonceProverBackend24
        (driverOfRetry5 o) noopSweepHost)).prove
      { parallel := parallel, backend := { driver := (), sweep_host := () } } stmt tr0 v =
      (Std.bind o fun r =>
        match r with
        | .Ok (proof, ranks, attempt) =>
          .ok (.Ok (proof, ranks, attempt),
            { parallel := parallel, backend := { driver := (), sweep_host := () } })
        | .Err e =>
          .ok (.Err (toWrap4Error e),
            { parallel := parallel, backend := { driver := (), sweep_host := () } })) := by
  change AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24.prove
    (AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24.Insts.V2_browser_walletBrowser_payment_v2NonceProverBackend24
      (driverOfRetry5 o) noopSweepHost)
    { parallel := parallel, backend := { driver := (), sweep_host := () } } stmt tr0 v = _
  unfold AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24.prove
  rw [select_sweep_mode_24_spec, bind_ok]
  have hba : ∀ {α β γ : Type _} (x : Result α) (f : α → Result β) (g : β → Result γ),
      Std.bind (Std.bind x f) g = Std.bind x (fun a => Std.bind (f a) g) :=
    fun x f g => bind_assoc x f g
  cases parallel <;>
    simp only [Bool.false_eq_true, ite_false, ite_true,
      AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24.Insts.V2_browser_walletBrowser_payment_v2NonceProverBackend24.prove_with_mode,
      driverOfRetry5]
  all_goals
    rw [hba, hba]
    congr 1; funext r
    cases r with
    | Ok p =>
      rcases p with ⟨proof, ranks, attempt⟩
      simp [bind_ok]
    | Err e => simp [bind_ok]

/-- When `prepare_payment_core_24_with_digest` succeeds with `mkPreparedCore req stmt tr0 hints carrier`,
    `observeBrowserExecuteFramed` equals `observeBrowserNewFramed` identically. -/
theorem observeBrowserExecuteFramed_eq_observeBrowserNewFramed {T H R HD : Type}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (env : ExecuteEnv24 T H R) (t1 : T) (h1 : H)
    (tb1 : AspisV2Wrap4.local_payment_v2.CanonicalTraceBuilderCore24 R)
    (req : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr0 : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : alloc.vec.Vec Std.U8)
    (parallel : Bool) (o : Retry5.Output)
    (hprep : AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
      tInst hInst rInst dInst env.input env.live_leaves env.anchor_leaves
      env.transport env.host env.trace_builder digest =
      .ok (.Ok (mkPreparedCore req stmt tr0 hints carrier), t1, h1, tb1)) :
    observeBrowserExecuteFramed tInst hInst rInst dInst digest env parallel o =
      observeBrowserNewFramed dInst digest req stmt tr0 hints carrier parallel o := by
  let pInstA := AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24
    (AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24.Insts.V2_browser_walletBrowser_payment_v2NonceProverBackend24
      (driverOfRetry5 o) noopSweepHost)
  let pInstB := AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24.Insts.V2_browser_walletBrowser_payment_v2Prover24
    (backendOfRetry5 o)
  let stA : AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24
      (AspisV2Wrap4.browser_payment_v2.NonceProverBackendCore24 Unit Unit) :=
    { parallel := parallel, backend := { driver := (), sweep_host := () } }
  let stB : AspisV2Wrap4.browser_payment_v2.BrowserProverAdapter24 Unit :=
    { parallel := parallel, backend := () }
  have hunf :
      emittedBrowserExecuteCall tInst hInst rInst dInst digest env parallel o =
        (do
          let (r1, _) ←
            AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
              pInstA dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stA digest
          match r1 with
          | .Ok pub_ =>
            ok ((core.result.Result.Ok
              { request := req, body := pub_.body, proof_bytes := pub_.proof_bytes,
                attempt := pub_.attempt } :
              core.result.Result AspisV2Wrap4.browser_payment_v2.BrowserPaymentCore24
                AspisV2Wrap4.browser_payment_v2.BrowserPaymentError24), t1, h1, tb1)
          | .Err e =>
            ok ((core.result.Result.Err (AspisV2Wrap4.browser_payment_v2.BrowserPaymentError24.Publish e) :
              core.result.Result AspisV2Wrap4.browser_payment_v2.BrowserPaymentCore24
                AspisV2Wrap4.browser_payment_v2.BrowserPaymentError24), t1, h1, tb1)) := by
    unfold emittedBrowserExecuteCall
    rw [browser_payment_execute_24_prep_ok tInst hInst rInst (driverOfRetry5 o) noopSweepHost dInst
      env.input env.live_leaves env.anchor_leaves env.transport t1 env.host h1 env.trace_builder tb1
      parallel () () digest (mkPreparedCore req stmt tr0 hints carrier) hprep]
    unfold AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_mode
    rw [browser_payment_new_24_prep_ok
      AspisV2Wrap4.browser_payment_v2.ReadyPreparer24.Insts.V2_browser_walletBrowser_payment_v2PaymentPreparer24
      _ dInst { prepared := some (.Ok (mkPreparedCore req stmt tr0 hints carrier)) }
      { prepared := none } _ digest (mkPreparedCore req stmt tr0 hints carrier) rfl]
    have hba : ∀ {α β γ : Type _} (x : Result α) (f : α → Result β) (g : β → Result γ),
        Std.bind (Std.bind x f) g = Std.bind x (fun a => Std.bind (f a) g) :=
      fun x f g => bind_assoc x f g
    rw [hba, hba]
    congr 1; funext x
    rcases x with ⟨r1, p1⟩
    cases r1 <;> simp [bind_ok, mkPreparedCore]
  cases o using Result.cases with
  | div =>
    have hL : emittedBrowserExecuteCall tInst hInst rInst dInst digest env parallel .div = .div := by
      rw [hunf]
      unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
      have hp0 := browserProverAdapter_core_prove_eq .div parallel stmt tr0 .S2
      change pInstA.prove stA stmt tr0 .S2 = _ at hp0
      rw [hp0]
      simp [bind_div]
    simp [observeBrowserExecuteFramed, observeBrowserNewFramed, hL, emittedBrowserNewCall_div,
      Result.match.div]
  | vis e k =>
    have hL : ∃ k', emittedBrowserExecuteCall tInst hInst rInst dInst digest env parallel (.vis e k) = .vis e k' := by
      rw [hunf]
      unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
      have hp0 := browserProverAdapter_core_prove_eq (.vis e k) parallel stmt tr0 .S2
      change pInstA.prove stA stmt tr0 .S2 = _ at hp0
      rw [hp0]
      simp [bind_vis]
    obtain ⟨kL, hkL⟩ := hL
    obtain ⟨kR, hkR⟩ := emittedBrowserNewCall_vis dInst digest req stmt tr0 hints carrier parallel e k
    simp [observeBrowserExecuteFramed, observeBrowserNewFramed, hkL, hkR, Result.match.vis]
  | ret r =>
    have hR := emittedBrowserNewCall_unfold dInst digest req stmt tr0 hints carrier parallel (.ok r)
    unfold observeBrowserExecuteFramed observeBrowserNewFramed
    rw [hunf, hR]
    cases r with
    | Err e =>
      have hpA : pInstA.prove stA stmt tr0 .S2 = .ok (.Err (toWrap4Error e), stA) := by
        simpa [pInstA, stA, bind_ok] using browserProverAdapter_core_prove_eq (.ok (.Err e)) parallel stmt tr0 .S2
      have hpB : pInstB.prove stB stmt tr0 .S2 = .ok (.Err (toWrap4Error e), stB) := by
        simpa [pInstB, stB, bind_ok] using browserProverAdapter_prove_eq (.ok (.Err e)) parallel stmt tr0 .S2
      rw [prove_payment_for_publication_24_prover_err pInstA dInst req stmt tr0 hints
        (alloc.vec.Vec.deref carrier) stA stA digest (toWrap4Error e) hpA,
        prove_payment_for_publication_24_prover_err pInstB dInst req stmt tr0 hints
        (alloc.vec.Vec.deref carrier) stB stB digest (toWrap4Error e) hpB]
      cases e <;> simp [bind_ok, Result.match.ok, toWrap4Error]
    | Ok p =>
      rcases p with ⟨proof, ranks, attempt⟩
      have hpA : pInstA.prove stA stmt tr0 .S2 = .ok (.Ok (proof, ranks, attempt), stA) := by
        simpa [pInstA, stA, bind_ok] using
          browserProverAdapter_core_prove_eq (.ok (.Ok (proof, ranks, attempt))) parallel stmt tr0 .S2
      have hpB : pInstB.prove stB stmt tr0 .S2 = .ok (.Ok (proof, ranks, attempt), stB) := by
        simpa [pInstB, stB, bind_ok] using
          browserProverAdapter_prove_eq (.ok (.Ok (proof, ranks, attempt))) parallel stmt tr0 .S2
      by_cases hlen : proof.val.length = 65372
      · have hlen_eq : alloc.vec.Vec.len proof = 65372#usize := UScalar.eq_of_val_eq hlen
        cases hve : AspisV2Wrap4.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
          dInst stmt (alloc.vec.Vec.deref proof) digest using Result.cases with
        | div =>
          have hL : AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
              pInstA dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stA digest = .div := by
            unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
            rw [hpA, bind_ok]
            change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .div
            rw [wrap4_proof_bytes_eq, bind_ok]
            simp [hlen_eq, hve, bind_div]
          have hR2 : AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
              pInstB dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stB digest = .div := by
            unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
            rw [hpB, bind_ok]
            change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .div
            rw [wrap4_proof_bytes_eq, bind_ok]
            simp [hlen_eq, hve, bind_div]
          rw [hL, hR2]; simp [bind_div, Result.match.div]
        | vis e k =>
          have hL : ∃ k', AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
              pInstA dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stA digest = .vis e k' := by
            unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
            rw [hpA, bind_ok]
            change ∃ k', Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .vis e k'
            rw [wrap4_proof_bytes_eq, bind_ok]
            simp [hlen_eq, hve, bind_vis]
          have hR2 : ∃ k', AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
              pInstB dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stB digest = .vis e k' := by
            unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
            rw [hpB, bind_ok]
            change ∃ k', Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .vis e k'
            rw [wrap4_proof_bytes_eq, bind_ok]
            simp [hlen_eq, hve, bind_vis]
          obtain ⟨k1, hk1⟩ := hL
          obtain ⟨k2, hk2⟩ := hR2
          rw [hk1, hk2]; simp [bind_vis, Result.match.vis]
        | ret vr =>
          cases vr with
          | Err ve =>
            rw [prove_payment_for_publication_24_verify_err pInstA dInst req stmt tr0 hints
              (alloc.vec.Vec.deref carrier) stA stA digest proof ranks attempt ve hpA hlen hve,
              prove_payment_for_publication_24_verify_err pInstB dInst req stmt tr0 hints
              (alloc.vec.Vec.deref carrier) stB stB digest proof ranks attempt ve hpB hlen hve]
            simp [bind_ok, Result.match.ok]
          | Ok _ =>
            cases hreq : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req
              using Result.cases with
            | div =>
              have hL : AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                  pInstA dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stA digest = .div := by
                unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                rw [hpA, bind_ok]
                change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .div
                rw [wrap4_proof_bytes_eq, bind_ok]
                simp [hlen_eq, hve, hreq, bind_div]
              have hR2 : AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                  pInstB dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stB digest = .div := by
                unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                rw [hpB, bind_ok]
                change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .div
                rw [wrap4_proof_bytes_eq, bind_ok]
                simp [hlen_eq, hve, hreq, bind_div]
              rw [hL, hR2]; simp [bind_div, Result.match.div]
            | vis e k =>
              have hL : ∃ k', AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                  pInstA dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stA digest = .vis e k' := by
                unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                rw [hpA, bind_ok]
                change ∃ k', Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .vis e k'
                rw [wrap4_proof_bytes_eq, bind_ok]
                simp [hlen_eq, hve, hreq, bind_vis]
              have hR2 : ∃ k', AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                  pInstB dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stB digest = .vis e k' := by
                unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                rw [hpB, bind_ok]
                change ∃ k', Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .vis e k'
                rw [wrap4_proof_bytes_eq, bind_ok]
                simp [hlen_eq, hve, hreq, bind_vis]
              obtain ⟨k1, hk1⟩ := hL
              obtain ⟨k2, hk2⟩ := hR2
              rw [hk1, hk2]; simp [bind_vis, Result.match.vis]
            | ret er =>
              cases er with
              | Err _ =>
                have hL : AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                    pInstA dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stA digest =
                    .ok (.Err .EncodeRequest, stA) := by
                  unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                  rw [hpA, bind_ok]
                  change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = _
                  rw [wrap4_proof_bytes_eq, bind_ok]
                  simp [hlen_eq, hve, hreq, bind_ok]
                have hR2 : AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                    pInstB dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stB digest =
                    .ok (.Err .EncodeRequest, stB) := by
                  unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                  rw [hpB, bind_ok]
                  change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = _
                  rw [wrap4_proof_bytes_eq, bind_ok]
                  simp [hlen_eq, hve, hreq, bind_ok]
                rw [hL, hR2]; simp [bind_ok, Result.match.ok]
              | Ok req_b =>
                cases haf : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
                  stmt.transition.candidate_afterstate using Result.cases with
                | div =>
                  have hL : AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                      pInstA dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stA digest = .div := by
                    unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                    rw [hpA, bind_ok]
                    change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .div
                    rw [wrap4_proof_bytes_eq, bind_ok]
                    simp [hlen_eq, hve, hreq, haf, bind_div]
                  have hR2 : AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                      pInstB dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stB digest = .div := by
                    unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                    rw [hpB, bind_ok]
                    change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .div
                    rw [wrap4_proof_bytes_eq, bind_ok]
                    simp [hlen_eq, hve, hreq, haf, bind_div]
                  rw [hL, hR2]; simp [bind_div, Result.match.div]
                | vis e k =>
                  have hL : ∃ k', AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                      pInstA dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stA digest = .vis e k' := by
                    unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                    rw [hpA, bind_ok]
                    change ∃ k', Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .vis e k'
                    rw [wrap4_proof_bytes_eq, bind_ok]
                    simp [hlen_eq, hve, hreq, haf, bind_vis]
                  have hR2 : ∃ k', AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                      pInstB dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stB digest = .vis e k' := by
                    unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                    rw [hpB, bind_ok]
                    change ∃ k', Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = .vis e k'
                    rw [wrap4_proof_bytes_eq, bind_ok]
                    simp [hlen_eq, hve, hreq, haf, bind_vis]
                  obtain ⟨k1, hk1⟩ := hL
                  obtain ⟨k2, hk2⟩ := hR2
                  rw [hk1, hk2]; simp [bind_vis, Result.match.vis]
                | ret after_b =>
                  by_cases hcar : carrier.val.length ≤ 65535
                  · have hcar' : (alloc.vec.Vec.deref carrier).val.length ≤ 65535 := by
                      simpa [alloc.vec.Vec.deref] using hcar
                    obtain ⟨pubA, hokA, hpbA, hattA, hbodA⟩ :=
                      prove_payment_for_publication_24_ok_spec pInstA dInst req stmt tr0 hints
                        (alloc.vec.Vec.deref carrier) stA stA digest proof ranks attempt req_b after_b
                        hpA hlen hve hreq haf hcar'
                    obtain ⟨pubB, hokB, hpbB, hattB, hbodB⟩ :=
                      prove_payment_for_publication_24_ok_spec pInstB dInst req stmt tr0 hints
                        (alloc.vec.Vec.deref carrier) stB stB digest proof ranks attempt req_b after_b
                        hpB hlen hve hreq haf hcar'
                    rw [hokA, hokB]
                    simp [bind_ok, Result.match.ok, hattA, hattB, hbodA, hbodB]
                  · have hcar_gt : (alloc.vec.Vec.deref carrier).len > 65535#usize := by
                      change 65535 < (alloc.vec.Vec.deref carrier).val.length
                      simp [alloc.vec.Vec.deref]; omega
                    have hL : AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                        pInstA dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stA digest =
                        .ok (.Err .CarrierLength, stA) := by
                      unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                      rw [hpA, bind_ok]
                      change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = _
                      rw [wrap4_proof_bytes_eq, bind_ok]
                      simp [hlen_eq, hve, hreq, haf, hcar_gt, bind_ok]
                    have hR2 : AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                        pInstB dInst req stmt tr0 hints (alloc.vec.Vec.deref carrier) stB digest =
                        .ok (.Err .CarrierLength, stB) := by
                      unfold AspisV2Wrap4.browser_payment_v2.prove_payment_for_publication_24_with_digest
                      rw [hpB, bind_ok]
                      change Std.bind AspisV2Wrap4.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = _
                      rw [wrap4_proof_bytes_eq, bind_ok]
                      simp [hlen_eq, hve, hreq, haf, hcar_gt, bind_ok]
                    rw [hL, hR2]; simp [bind_ok, Result.match.ok]
      · rw [prove_payment_for_publication_24_bad_len pInstA dInst req stmt tr0 hints
          (alloc.vec.Vec.deref carrier) stA stA digest proof ranks attempt hpA hlen,
          prove_payment_for_publication_24_bad_len pInstB dInst req stmt tr0 hints
          (alloc.vec.Vec.deref carrier) stB stB digest proof ranks attempt hpB hlen]
        simp [bind_ok, Result.match.ok]

/-- Execute a `BrowserClient` directly against the outermost unmodified emitted Rust entry
    `AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_with_mode`. -/
def emittedBrowserExecuteFramedDrive {I V T H R HD : Type}
    (HO : MultiRho3.Hash) (a : Client.Hooks I)
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (env : I → ExecuteEnv24 T H R) (parallel : I → Bool) :
    {n r : ℕ} → BrowserClient I V n r → (Fin n → Digest) → Client.Disk → PMF V
  | _, _, .done v, _, _ => v
  | _, _, .ask k f, s, d =>
      emittedBrowserExecuteFramedDrive HO a tInst hInst rInst dInst digest env parallel (f (HO k)) s d
  | _, _, .pay j f, s, d => (a.plans j (s 0) d).bind fun plan =>
      let z := Client.receipt HO a j (s 0) d plan
      emittedBrowserExecuteFramedDrive HO a tInst hInst rInst dInst digest env parallel
        (f (observeBrowserExecuteFramed tInst hInst rInst dInst digest (env j) (parallel j) z.out))
        (Fin.tail s) z.disk

/-- Execute a `BrowserClient` directly against the outermost unmodified emitted Rust host entry
    `AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_host_with_mode` (`HostDigest24`,
    the exact translated core invoked by `BrowserPayment::new`). -/
def emittedBrowserExecuteHostFramedDrive {I V T H R : Type}
    (HO : MultiRho3.Hash) (a : Client.Hooks I)
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (env : I → ExecuteEnv24 T H R) (parallel : I → Bool) :
    {n r : ℕ} → BrowserClient I V n r → (Fin n → Digest) → Client.Disk → PMF V
  | _, _, .done v, _, _ => v
  | _, _, .ask k f, s, d =>
      emittedBrowserExecuteHostFramedDrive HO a tInst hInst rInst env parallel (f (HO k)) s d
  | _, _, .pay j f, s, d => (a.plans j (s 0) d).bind fun plan =>
      let z := Client.receipt HO a j (s 0) d plan
      emittedBrowserExecuteHostFramedDrive HO a tInst hInst rInst env parallel
        (f (observeBrowserExecuteHostFramed tInst hInst rInst (env j) (parallel j) z.out))
        (Fin.tail s) z.disk

theorem emittedBrowserExecuteFramedDrive_eq_new {I V T H R HD : Type}
    (HO : MultiRho3.Hash) (a : Client.Hooks I)
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (dInst : AspisV2Wrap4.aspis_core.digest.Digest32 HD) (digest : HD)
    (env : I → ExecuteEnv24 T H R)
    (req : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr0 : I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → alloc.vec.Vec Std.U8)
    (parallel : I → Bool)
    (hprep : ∀ j, ∃ t1 h1 tb1,
      AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
        tInst hInst rInst dInst (env j).input (env j).live_leaves (env j).anchor_leaves
        (env j).transport (env j).host (env j).trace_builder digest =
        .ok (.Ok (mkPreparedCore (req j) (stmt j) (tr0 j) (hints j) (carrier j)), t1, h1, tb1)) :
    ∀ {n r : ℕ} (t : BrowserClient I V n r) (s : Fin n → Digest) (d : Client.Disk),
      emittedBrowserExecuteFramedDrive HO a tInst hInst rInst dInst digest env parallel t s d =
        emittedBrowserNewFramedDrive HO a dInst digest req stmt tr0 hints carrier parallel t s d := by
  intro n r t
  induction t with
  | done v => intro _ _; rfl
  | ask k f ih => intro s d; exact ih (HO k) s d
  | pay j f ih =>
    intro s d
    simp only [emittedBrowserExecuteFramedDrive, emittedBrowserNewFramedDrive]
    congr 1; funext plan
    rcases hprep j with ⟨t1, h1, tb1, hp⟩
    rw [observeBrowserExecuteFramed_eq_observeBrowserNewFramed tInst hInst rInst dInst digest
      (env j) t1 h1 tb1 (req j) (stmt j) (tr0 j) (hints j) (carrier j) (parallel j) _ hp]
    exact ih _ _ _

theorem emittedBrowserExecuteHostFramedDrive_eq_ro {I V T H R : Type}
    (HO : MultiRho3.Hash) (hHost : HostOracle HO) (a : Client.Hooks I)
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (env : I → ExecuteEnv24 T H R) (parallel : I → Bool) :
    ∀ {n r : ℕ} (t : BrowserClient I V n r) (s : Fin n → Digest) (d : Client.Disk),
      emittedBrowserExecuteHostFramedDrive HO a tInst hInst rInst env parallel t s d =
        emittedBrowserExecuteFramedDrive HO a tInst hInst rInst (roDigest32At HO) () env parallel t s d := by
  intro n r t
  induction t with
  | done v => intro _ _; rfl
  | ask k f ih => intro s d; exact ih (HO k) s d
  | pay j f ih =>
    intro s d
    simp only [emittedBrowserExecuteHostFramedDrive, emittedBrowserExecuteFramedDrive]
    congr 1; funext plan
    have hobs :
        observeBrowserExecuteHostFramed tInst hInst rInst (env j) (parallel j)
          (Client.receipt HO a j (s 0) d plan).out =
        observeBrowserExecuteFramed tInst hInst rInst (roDigest32At HO) () (env j) (parallel j)
          (Client.receipt HO a j (s 0) d plan).out := by
      unfold observeBrowserExecuteHostFramed observeBrowserExecuteFramed
      rw [emittedBrowserExecuteHostCall_eq_ro tInst hInst rInst hHost]
    rw [hobs]
    exact ih _ _ _

/-! ## 7. Single Combined Headline Theorems (`BrowserPayment::new` and Outermost `browser_payment_execute_24`) (Live Oracle + Full `AS2REL01` Body + `BrowserPayment::new`) -/

section Headlines

variable {K I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (args : K → I → Args)
    (ok : ∀ x j, Construction.ValidInput (args x j))

local notation "tr" => (fun x j => Construction.made (args x j) (ok x j))
local notation "st" => (fun x j => Construction.published (args x j) (ok x j))

variable (fields : ∀ x j, Construction.Request.fields (args x j) = Construction.Request.inputs (pay x j))
    (families : ∀ x j, Construction.Families (Wire.statement (pay x j)).statement D (Construction.made (args x j) (ok x j)))
    (links : ∀ x j, Construction.OtherCopies (Wire.statement (pay x j)).statement (Construction.made (args x j) (ok x j)))
    (extra : K → Finset Bytes)
    (lo hi : SharedLoPoints)
    (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)

local notation "lanes" => (fun x j => Construction.allFamilies _ (ok x j) _ (fields x j) D (families x j))
local notation "pairs" => (fun x j => Construction.includeBalance (paymentStatement (pay x j)) _ (ok x j) (links x j))
local notation "relation" => (fun x j => Construction.validTrace (paymentStatement (pay x j))
  D (args x j) (ok x j) (lanes x j) (pairs x j))
local notation "valid" => (fun x => Runtime.witness (tr x) D (pay x) (relation x))
local notation "rust" => (fun x => Runtime.input (st x) (tr x))
local notation "supply" => (fun (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) => Workspace.fresh w)

/-- **SINGLE COMBINED V2 BROWSER PRIVACY HEADLINE (`BrowserPayment::new`, live random oracle,
    complete `AS2REL01` framed body)**:
    Combines both halves of `WRAP2` into one theorem:
    - Executes the unmodified emitted `V2-PIN-5R8` `BrowserPayment::new` pure core
      `AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_with_mode` (for arbitrary
      `parallel : K → I → Bool`),
    - Evaluates pinned `V2-PIN-5` `AspisV2` `verify_unobserved` (`323ccaad`) against the **live
      random oracle** `H x z` via `roDigest32At (H x z)`,
    - Ties the verified statement directly to `wrap4StmtOfClient (st x j)` (where `st x j` is
      `Construction.published (args x j) (ok x j)`),
    - Delivers the **complete `AS2REL01` framed relayer payload** `BrowserPaymentCore24.body`
      (dropping private prover `_ranks`) to the adaptive distinguisher `bClient`,
    - Requires only `Wrap4ProofVerified` on the actual receipts (proved non-vacuously satisfiable
      with a real 65,372-byte `V2-PIN-5` withdrawal proof `ae8c6915...` in `Wrap4Witness.lean`),
    - Bounds distinguishing advantage against the `publicFrame24`-framed simulator by
      `620901 / 10^45 + (1 / 2^211 + discrepancy ...)`, where `620901 / 10^45 + 1 / 2^211 < 1 / 2^130`. -/
theorem privacy_browser_payment_new_v2_ro_framed
    (bClient : K → BrowserClient I V nMax r)
    (wrapReq : K → I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (wrapHints : K → I → Array Std.U8 4#usize)
    (wrapCarrier : K → I → alloc.vec.Vec Std.U8)
    (parallel : K → I → Bool)
    (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
        (Construction.includeBalance _ _ (ok y j) (links y j))))
      (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
        (wrapHints y) (wrapCarrier y) (bClient y)) extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
      (fun y => Runtime.witness
        (fun j => Construction.made (args y j) (ok y j)) D (pay y)
        (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
          (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
          (Construction.includeBalance _ _ (ok y j) (links y j))))
      (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
        (wrapHints y) (wrapCarrier y) (bClient y)) extra x) nMax →
      Runtime.Callbacks I)
    (hver : ∀ x z j s d plan,
      let client := fun y => compileFramedBrowserClient (wrapReq y)
        (fun k => wrap4StmtOfClient (st y k)) (wrapHints y) (wrapCarrier y) (bClient y)
      let Hx := Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z
      let Bx := Runtime.execution Hx io mode (args x) (st x) (tr x) supply (plans x z) (cb x z)
      Wrap4ProofVerified (roDigest32At Hx) () (wrap4StmtOfClient (st x j))
        (Client.receipt Hx Bx j s d plan).out)
    (new : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (published : ∀ x z, Runtime.publication
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      mode supply (cb x z))
    (after : ∀ x j, Construction.Request.correctTree (pay x j))
    (jobs : ∀ x z j s i, Workspace.tasks
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      w (st x j) (tr x j)
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
          (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
            (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z) s i)))
    (suffix : ∀ x z j s i, ClientProof.Seeded.suffix
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      w (st x j) (tr x j) lo hi
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
          (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
            (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z) s i)))
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (budget : r ≤ rMax) :
    let client := fun y => compileFramedBrowserClient (wrapReq y)
      (fun j => wrap4StmtOfClient (st y j)) (wrapHints y) (wrapCarrier y) (bClient y)
    let S := table e traceOrder D pay valid client extra
    let H := Fourteen.Adaptive.oracle S (n := nMax)
    let B := fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
      supply (plans x z) (cb x z)
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (emittedBrowserNewFramedDrive (H x z) (B x z) (roDigest32At (H x z)) ()
        (wrapReq x) (fun j => wrap4StmtOfClient (st x j)) (fun j => ClientProof.trace (tr x j))
        (wrapHints x) (wrapCarrier x) (parallel x) (bClient x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) := by
  intro client S H B
  have hbase := submittedComparison e keys D pay args ok fields families links client extra lo hi
    (fun _ => .failedSeed) io mode w plans cb new published after jobs suffix large small budget
  have heq :
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (emittedBrowserNewFramedDrive (H x z) (B x z) (roDigest32At (H x z)) ()
          (wrapReq x) (fun j => wrap4StmtOfClient (st x j)) (fun j => ClientProof.trace (tr x j))
          (wrapHints x) (wrapCarrier x) (parallel x) (bClient x) z.2 []).map fun v => (x, v)) =
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (Client.drive (H x z) (B x z) (fun _ => .failedSeed) (client x) z.2 []).map fun v => (x, v)) := by
    congr 1; funext x
    congr 1; funext z
    rw [emittedBrowserNewFramedDrive_eq_clientDrive (H x z) (B x z) (roDigest32At (H x z)) ()
      (wrapReq x) (fun j => wrap4StmtOfClient (st x j)) (fun j => ClientProof.trace (tr x j))
      (wrapHints x) (wrapCarrier x) (parallel x) (hver x z)]
  rw [heq]
  exact hbase

/-- **HOST-ADAPTER COROLLARY (`BrowserPayment::new` via `HostDigest24` / `aspis_prover::host_hashv`)**:
    Instantiates the combined live-oracle + full-`AS2REL01` headline directly on
    `AspisV2Wrap4.browser_payment_v2.browser_payment_new_24_host_with_mode` when
    `AspisV2Prover.aspis_prover.host_hashv` implements the live random oracle `H x z`. -/
theorem privacy_browser_payment_new_host_v2_ro_framed
    (bClient : K → BrowserClient I V nMax r)
    (wrapReq : K → I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (wrapHints : K → I → Array Std.U8 4#usize)
    (wrapCarrier : K → I → alloc.vec.Vec Std.U8)
    (parallel : K → I → Bool)
    (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
        (Construction.includeBalance _ _ (ok y j) (links y j))))
      (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
        (wrapHints y) (wrapCarrier y) (bClient y)) extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
      (fun y => Runtime.witness
        (fun j => Construction.made (args y j) (ok y j)) D (pay y)
        (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
          (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
          (Construction.includeBalance _ _ (ok y j) (links y j))))
      (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
        (wrapHints y) (wrapCarrier y) (bClient y)) extra x) nMax →
      Runtime.Callbacks I)
    (hHost : ∀ x z,
      let client := fun y => compileFramedBrowserClient (wrapReq y)
        (fun k => wrap4StmtOfClient (st y k)) (wrapHints y) (wrapCarrier y) (bClient y)
      HostOracle (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z))
    (hver : ∀ x z j s d plan,
      let client := fun y => compileFramedBrowserClient (wrapReq y)
        (fun k => wrap4StmtOfClient (st y k)) (wrapHints y) (wrapCarrier y) (bClient y)
      let Hx := Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z
      let Bx := Runtime.execution Hx io mode (args x) (st x) (tr x) supply (plans x z) (cb x z)
      Wrap4ProofVerified (roDigest32At Hx) () (wrap4StmtOfClient (st x j))
        (Client.receipt Hx Bx j s d plan).out)
    (new : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (published : ∀ x z, Runtime.publication
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      mode supply (cb x z))
    (after : ∀ x j, Construction.Request.correctTree (pay x j))
    (jobs : ∀ x z j s i, Workspace.tasks
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      w (st x j) (tr x j)
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
          (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
            (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z) s i)))
    (suffix : ∀ x z j s i, ClientProof.Seeded.suffix
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      w (st x j) (tr x j) lo hi
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
          (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
            (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z) s i)))
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (budget : r ≤ rMax) :
    let client := fun y => compileFramedBrowserClient (wrapReq y)
      (fun j => wrap4StmtOfClient (st y j)) (wrapHints y) (wrapCarrier y) (bClient y)
    let S := table e traceOrder D pay valid client extra
    let H := Fourteen.Adaptive.oracle S (n := nMax)
    let B := fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
      supply (plans x z) (cb x z)
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (emittedBrowserNewHostFramedDrive (H x z) (B x z)
        (wrapReq x) (fun j => wrap4StmtOfClient (st x j)) (fun j => ClientProof.trace (tr x j))
        (wrapHints x) (wrapCarrier x) (parallel x) (bClient x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) := by
  intro client S H B
  have heq :
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (emittedBrowserNewHostFramedDrive (H x z) (B x z)
          (wrapReq x) (fun j => wrap4StmtOfClient (st x j)) (fun j => ClientProof.trace (tr x j))
          (wrapHints x) (wrapCarrier x) (parallel x) (bClient x) z.2 []).map fun v => (x, v)) =
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (emittedBrowserNewFramedDrive (H x z) (B x z) (roDigest32At (H x z)) ()
          (wrapReq x) (fun j => wrap4StmtOfClient (st x j)) (fun j => ClientProof.trace (tr x j))
          (wrapHints x) (wrapCarrier x) (parallel x) (bClient x) z.2 []).map fun v => (x, v)) := by
    congr 1; funext x
    congr 1; funext z
    rw [emittedBrowserNewHostFramedDrive_eq_ro (H x z) (hHost x z) (B x z)]
  rw [heq]
  exact privacy_browser_payment_new_v2_ro_framed e keys D pay args ok fields families links extra
    lo hi io mode w bClient wrapReq wrapHints wrapCarrier parallel plans cb hver
    new published after jobs suffix large small budget

/-- **OUTERMOST HEADLINE THEOREM (`browser_payment_execute_24_with_mode`, LIVE ORACLE + FULL `AS2REL01`)**:
    Restates the unified browser privacy theorem directly from the outermost translated Rust entry
    `AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_with_mode` (covering
    `prepare_payment_core_24_with_digest`, `Bridge24` 8-lane bulk reads, `CanonicalTraceBuilderCore24`,
    `ReadyPreparer24`, `NonceProverBackendCore24` single- and multi-thread modes, pinned
    `verify_unobserved` under live oracle `H x z`, and full `AS2REL01` body framing). -/
theorem privacy_browser_payment_execute_v2_ro_framed {T H R : Type}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (bClient : K → BrowserClient I V nMax r)
    (env : K → I → ExecuteEnv24 T H R)
    (wrapReq : K → I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (wrapHints : K → I → Array Std.U8 4#usize)
    (wrapCarrier : K → I → alloc.vec.Vec Std.U8)
    (parallel : K → I → Bool)
    (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
        (Construction.includeBalance _ _ (ok y j) (links y j))))
      (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
        (wrapHints y) (wrapCarrier y) (bClient y)) extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
      (fun y => Runtime.witness
        (fun j => Construction.made (args y j) (ok y j)) D (pay y)
        (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
          (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
          (Construction.includeBalance _ _ (ok y j) (links y j))))
      (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
        (wrapHints y) (wrapCarrier y) (bClient y)) extra x) nMax →
      Runtime.Callbacks I)
    (hprep : ∀ x z j,
      let client := fun y => compileFramedBrowserClient (wrapReq y)
        (fun k => wrap4StmtOfClient (st y k)) (wrapHints y) (wrapCarrier y) (bClient y)
      let Hx := Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z
      ∃ t1 h1 tb1,
        AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
          tInst hInst rInst (roDigest32At Hx)
          (env x j).input (env x j).live_leaves (env x j).anchor_leaves
          (env x j).transport (env x j).host (env x j).trace_builder () =
          .ok (.Ok (mkPreparedCore (wrapReq x j) (wrap4StmtOfClient (st x j))
            (ClientProof.trace (tr x j)) (wrapHints x j) (wrapCarrier x j)), t1, h1, tb1))
    (hver : ∀ x z j s d plan,
      let client := fun y => compileFramedBrowserClient (wrapReq y)
        (fun k => wrap4StmtOfClient (st y k)) (wrapHints y) (wrapCarrier y) (bClient y)
      let Hx := Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z
      let Bx := Runtime.execution Hx io mode (args x) (st x) (tr x) supply (plans x z) (cb x z)
      Wrap4ProofVerified (roDigest32At Hx) () (wrap4StmtOfClient (st x j))
        (Client.receipt Hx Bx j s d plan).out)
    (new : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (published : ∀ x z, Runtime.publication
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      mode supply (cb x z))
    (after : ∀ x j, Construction.Request.correctTree (pay x j))
    (jobs : ∀ x z j s i, Workspace.tasks
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      w (st x j) (tr x j)
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
          (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
            (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z) s i)))
    (suffix : ∀ x z j s i, ClientProof.Seeded.suffix
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      w (st x j) (tr x j) lo hi
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
          (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
            (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z) s i)))
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (budget : r ≤ rMax) :
    let client := fun y => compileFramedBrowserClient (wrapReq y)
      (fun j => wrap4StmtOfClient (st y j)) (wrapHints y) (wrapCarrier y) (bClient y)
    let S := table e traceOrder D pay valid client extra
    let H := Fourteen.Adaptive.oracle S (n := nMax)
    let B := fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
      supply (plans x z) (cb x z)
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (emittedBrowserExecuteFramedDrive (H x z) (B x z) tInst hInst rInst (roDigest32At (H x z)) ()
        (env x) (parallel x) (bClient x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) := by
  intro client S H B
  have heq :
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (emittedBrowserExecuteFramedDrive (H x z) (B x z) tInst hInst rInst (roDigest32At (H x z)) ()
          (env x) (parallel x) (bClient x) z.2 []).map fun v => (x, v)) =
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (emittedBrowserNewFramedDrive (H x z) (B x z) (roDigest32At (H x z)) ()
          (wrapReq x) (fun j => wrap4StmtOfClient (st x j)) (fun j => ClientProof.trace (tr x j))
          (wrapHints x) (wrapCarrier x) (parallel x) (bClient x) z.2 []).map fun v => (x, v)) := by
    congr 1; funext x
    congr 1; funext z
    rw [emittedBrowserExecuteFramedDrive_eq_new (H x z) (B x z) tInst hInst rInst
      (roDigest32At (H x z)) () (env x) (wrapReq x) (fun j => wrap4StmtOfClient (st x j))
      (fun j => ClientProof.trace (tr x j)) (wrapHints x) (wrapCarrier x) (parallel x) (hprep x z)]
  rw [heq]
  exact privacy_browser_payment_new_v2_ro_framed e keys D pay args ok fields families links extra
    lo hi io mode w bClient wrapReq wrapHints wrapCarrier parallel plans cb hver
    new published after jobs suffix large small budget

/-- **OUTERMOST HOST-ADAPTER COROLLARY (`browser_payment_execute_24_host_with_mode`, `BrowserPayment::new`)**:
    Instantiates the outermost browser privacy theorem directly on
    `AspisV2Wrap4.browser_payment_v2.browser_payment_execute_24_host_with_mode` (the exact translated
    entry point invoked by `BrowserPayment::new` at runtime) when `aspis_prover::host_hashv`
    implements the live random oracle `H x z`. -/
theorem privacy_browser_payment_execute_host_v2_ro_framed {T H R : Type}
    (tInst : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (hInst : AspisV2Wrap4.local_payment_v2.PrepareHost24 H)
    (rInst : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (bClient : K → BrowserClient I V nMax r)
    (env : K → I → ExecuteEnv24 T H R)
    (wrapReq : K → I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (wrapHints : K → I → Array Std.U8 4#usize)
    (wrapCarrier : K → I → alloc.vec.Vec Std.U8)
    (parallel : K → I → Bool)
    (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
        (Construction.includeBalance _ _ (ok y j) (links y j))))
      (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
        (wrapHints y) (wrapCarrier y) (bClient y)) extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
      (fun y => Runtime.witness
        (fun j => Construction.made (args y j) (ok y j)) D (pay y)
        (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
          (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
          (Construction.includeBalance _ _ (ok y j) (links y j))))
      (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
        (wrapHints y) (wrapCarrier y) (bClient y)) extra x) nMax →
      Runtime.Callbacks I)
    (hHost : ∀ x z,
      let client := fun y => compileFramedBrowserClient (wrapReq y)
        (fun k => wrap4StmtOfClient (st y k)) (wrapHints y) (wrapCarrier y) (bClient y)
      HostOracle (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z))
    (hprep : ∀ x z j,
      let client := fun y => compileFramedBrowserClient (wrapReq y)
        (fun k => wrap4StmtOfClient (st y k)) (wrapHints y) (wrapCarrier y) (bClient y)
      let Hx := Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z
      ∃ t1 h1 tb1,
        AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
          tInst hInst rInst (roDigest32At Hx)
          (env x j).input (env x j).live_leaves (env x j).anchor_leaves
          (env x j).transport (env x j).host (env x j).trace_builder () =
          .ok (.Ok (mkPreparedCore (wrapReq x j) (wrap4StmtOfClient (st x j))
            (ClientProof.trace (tr x j)) (wrapHints x j) (wrapCarrier x j)), t1, h1, tb1))
    (hver : ∀ x z j s d plan,
      let client := fun y => compileFramedBrowserClient (wrapReq y)
        (fun k => wrap4StmtOfClient (st y k)) (wrapHints y) (wrapCarrier y) (bClient y)
      let Hx := Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z
      let Bx := Runtime.execution Hx io mode (args x) (st x) (tr x) supply (plans x z) (cb x z)
      Wrap4ProofVerified (roDigest32At Hx) () (wrap4StmtOfClient (st x j))
        (Client.receipt Hx Bx j s d plan).out)
    (new : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (published : ∀ x z, Runtime.publication
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      mode supply (cb x z))
    (after : ∀ x j, Construction.Request.correctTree (pay x j))
    (jobs : ∀ x z j s i, Workspace.tasks
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      w (st x j) (tr x j)
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
          (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
            (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z) s i)))
    (suffix : ∀ x z j s i, ClientProof.Seeded.suffix
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      w (st x j) (tr x j) lo hi
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
          (fun y => compileFramedBrowserClient (wrapReq y) (fun j => wrap4StmtOfClient (st y j))
            (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z) s i)))
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (budget : r ≤ rMax) :
    let client := fun y => compileFramedBrowserClient (wrapReq y)
      (fun j => wrap4StmtOfClient (st y j)) (wrapHints y) (wrapCarrier y) (bClient y)
    let S := table e traceOrder D pay valid client extra
    let H := Fourteen.Adaptive.oracle S (n := nMax)
    let B := fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
      supply (plans x z) (cb x z)
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (emittedBrowserExecuteHostFramedDrive (H x z) (B x z) tInst hInst rInst
        (env x) (parallel x) (bClient x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) := by
  intro client S H B
  have heq :
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (emittedBrowserExecuteHostFramedDrive (H x z) (B x z) tInst hInst rInst
          (env x) (parallel x) (bClient x) z.2 []).map fun v => (x, v)) =
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (emittedBrowserExecuteFramedDrive (H x z) (B x z) tInst hInst rInst (roDigest32At (H x z)) ()
          (env x) (parallel x) (bClient x) z.2 []).map fun v => (x, v)) := by
    congr 1; funext x
    congr 1; funext z
    rw [emittedBrowserExecuteHostFramedDrive_eq_ro (H x z) (hHost x z) (B x z)]
  rw [heq]
  exact privacy_browser_payment_execute_v2_ro_framed e keys D pay args ok fields families links extra
    lo hi io mode w tInst hInst rInst bClient env wrapReq wrapHints wrapCarrier parallel plans cb
    hprep hver new published after jobs suffix large small budget

end Headlines

/-- Numeric bound confirming the simulator+storage term lies strictly below `2^-130` (`> 130.24` bits). -/
theorem privacy_browser_v4_bound_lt_2_neg_130 :
    (620901 : ℝ) / 10^45 + 1 / 2^211 < 1 / 2^130 := by
  norm_num

end V2.Wrap4
