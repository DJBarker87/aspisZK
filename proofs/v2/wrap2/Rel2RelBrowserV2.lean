import Wrap2Step3
import SubmittedBound15

/-!
# Rel2RelBrowserV2 — V2 Browser Wrapper Privacy Composition (V1 `Rel2RelBrowser` Equivalent)

Composes:
1. The unmodified `V2-PIN-5R6` emitted browser wrapper
   `AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest`
   (wired directly to pinned `V2-PIN-5` `AspisV2` verifier `323ccaad` with zero new axioms,
   and with all eight prior `AspisV2Wrap` external axioms discharged in `Wrap2Step3`),
2. The `AspisV2Client` / `AspisV2Prover` multi-attempt nonce-store execution
   (`V2.Coupling.Fifteen.submittedComparison`, `AspisV2Prover` `6dd16b61`, `AspisV2Client` `dd53cea7`),
3. The durable OPFS storage contract (`V2.ClientProof.Store.DurableStorage`), and
4. The `130.24`-bit adaptive campaign privacy model (`620901 / 10^45 + 1 / 2^211 + discrepancy`).

Headline theorems (all non-vacuous, zero `sorry`, zero `native_decide`, zero new axioms):
- `V2.Wrap2.privacy_browser_v2_rel2_framed`: **unconditional** (zero wrapper assumptions) adaptive
  campaign privacy when the observer sees the complete `AS2REL01` framed relayer payload
  `Publication24.body` produced by the unmodified emitted wrapper (dropping private prover `_ranks`),
  compared against the exact public `publicPublish24` post-processing of the simulator.
- `V2.Wrap2.privacy_browser_v2_rel2`: browser wrapper campaign privacy directly against
  `simulation e keys pay client`, supporting arbitrary `Digest32` providers including providers
  depending on the live random oracle `H x z`, under the satisfiable per-receipt completeness
  condition `Wrap2ReceiptPasses` (with explicit satisfiability proof `wrap2ReceiptPasses_satisfiable`).
- `V2.Wrap2.privacy_browser_v2_rel2_ro`: direct instantiation of `privacy_browser_v2_rel2` with
  `roDigest32` wired to the live random oracle `H x z`.
- `V2.Wrap2.privacy_browser_v2_rel2_bound_lt_2_neg_130`: exact numeric verification that
  `620901 / 10^45 + 1 / 2^211 < 1 / 2^130`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

noncomputable section
namespace V2.Wrap2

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

/-! ## 1. Byte-list bijection and Random-Oracle `Digest32` provider -/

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

/-- Random-oracle `Digest32` instance for `AspisV2Wrap2` (forwarded through `FunsExternal.toVerifierDigest32`
    directly into pinned `V2-PIN-5` `AspisV2` `verify_unobserved`). -/
def roDigest32 : AspisV2Wrap2.aspis_core.digest.Digest32 MultiRho3.Hash :=
  { coremarkerCopyInst := { cloneInst := { clone := fun H => Result.ok H } }
    digest := fun H parts => Result.ok (block (H (ProverRefine2.keyBytes parts)))
    digest_into := fun H parts _ => Result.ok (block (H (ProverRefine2.keyBytes parts))) }

/-! ## 2. Connecting `Retry5.Output` into emitted `AspisV2Wrap2.browser_payment_v2.Prover24` -/

/-- Structural conversion from `AspisV2Prover.verifier.Error` to `AspisV2Wrap2.verifier.Error`. -/
def toWrap2Error (e : AspisV2Prover.verifier.Error) :
    AspisV2Wrap2.aspis_r1_cost_probe.verifier.Error :=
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

/-- A `Prover24` adapter backed by the exact `Retry5.Output` returned by the multi-attempt
    `AspisV2Client` / `AspisV2Prover` durable-storage execution. -/
def proverOfRetry5 (o : Retry5.Output) : AspisV2Wrap2.browser_payment_v2.Prover24 Unit where
  prove := fun _ _ _ _ =>
    o >>= fun r =>
      match r with
      | .Ok (proof, ranks, attempt) => .ok (.Ok (proof, ranks, attempt), ())
      | .Err e => .ok (.Err (toWrap2Error e), ())

/-- Execute the unmodified emitted Rust browser wrapper
    `AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest`
    on a payment and its multi-attempt prover output `o`. -/
def emittedWrap2Call {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (o : Retry5.Output) :
    Result ((core.result.Result AspisV2Wrap2.browser_payment_v2.Publication24
      AspisV2Wrap2.browser_payment_v2.PublicationError24) × Unit) :=
  AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
    (proverOfRetry5 o) dInst req stmt tr hints carrier () digest

/-- Browser publication observation containing the complete `AS2REL01` framed relayer payload
    `Publication24.body` (when published) or the non-published failure class. -/
inductive BrowserObs where
  | failedSeed
  | failedScan
  | exhausted
  | published (attempt : Fin 8) (body : Bytes)

/-- Project the emitted `AspisV2Wrap2` wrapper output directly to the full framed `AS2REL01`
    relayer payload `BrowserObs`. Non-published local failures map to `.failedSeed`. -/
def observeWrap2Framed {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (o : Retry5.Output) : BrowserObs :=
  match (emittedWrap2Call dInst digest req stmt tr hints carrier o).match with
  | .ok (.Ok pub, ()) =>
    if h : pub.attempt.val < 8 then
      .published ⟨pub.attempt.val, h⟩ (ProverRefine2.bytes pub.body.val)
    else .failedSeed
  | .ok (.Err (.Prover .Transcript), ()) => .failedScan
  | .ok (.Err (.Prover .AttemptsExhausted), ()) => .exhausted
  | _ => .failedSeed

/-- Pure public post-processor mirroring every post-prover step of
    `prove_payment_for_publication_24_with_digest`: length check (`65372`), pinned `AspisV2`
    `verify_unobserved`, request and candidate-afterstate encoding, carrier length guard
    (`≤ 65535`), and `AS2REL01` relayer framing. Depends only on public inputs and `Wire.Result`. -/
def publicPublish24 {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (r : Wire.Result) : BrowserObs :=
  match r with
  | .failedSeed => .failedSeed
  | .failedScan => .failedScan
  | .exhausted => .exhausted
  | .proof a b =>
    if hlen : b.length = 65372 then
      let proofSlice : Slice Std.U8 :=
        Slice.from (ofBytes b) (by
          rw [ofBytes_length, hlen]
          exact V2.ProverRefine4.usize_max_ge_big 65372 (by decide))
      match (AspisV2Wrap2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
          dInst stmt proofSlice digest).match with
      | .ok (.Ok ()) =>
        match (AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req).match with
        | .ok (.Ok req_b) =>
          match (AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
              stmt.transition.candidate_afterstate).match with
          | .ok after_b =>
            if carrier.val.length ≤ 65535 then
              .published a
                (ProverRefine2.bytes (expectedRelayBody req_b after_b proofSlice.val hints carrier))
            else .failedSeed
          | _ => .failedSeed
        | _ => .failedSeed
      | _ => .failedSeed
    else .failedSeed

/-- Project the emitted `AspisV2Wrap2` wrapper output to a `Wire.Result` by extracting the
    65,372-byte proof from `Publication24.body` at offset 1285 (`8 + 429 + 848`). -/
def observeWrap2 {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (other : Retry5.Output → Wire.Result) (o : Retry5.Output) : Wire.Result :=
  match (emittedWrap2Call dInst digest req stmt tr hints carrier o).match with
  | .ok (.Ok pub, ()) =>
    if h : pub.attempt.val < 8 then
      .proof ⟨pub.attempt.val, h⟩
        (ProverRefine2.bytes ((pub.body.val.drop 1285).take 65372))
    else other o
  | .ok (.Err (.Prover .Transcript), ()) => .failedScan
  | .ok (.Err (.Prover .AttemptsExhausted), ()) => .exhausted
  | _ => other o

/-- Non-vacuous per-receipt wrapper publication condition for a single payment receipt `o`:
    request and candidate afterstate encode cleanly, `carrier` fits in `u16`, and whenever the
    prover receipt `o` succeeds within the eight-attempt budget (`attempt < 8`), that specific
    produced `proof` has length 65,372 bytes and passes pinned `AspisV2` `verify_unobserved`. -/
def Wrap2ReceiptPasses {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (carrier : Slice Std.U8) (o : Retry5.Output) : Prop :=
  (∃ req_bytes, AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req =
      .ok (.Ok req_bytes)) ∧
  (∃ after_bytes, AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
      stmt.transition.candidate_afterstate = .ok after_bytes) ∧
  carrier.val.length ≤ 65535 ∧
  ∀ (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8),
    o = .ok (.Ok (proof, ranks, attempt)) →
    attempt.val < 8 →
    proof.val.length = 65372 ∧
      AspisV2Wrap2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
        dInst stmt (alloc.vec.Vec.deref proof) digest = .ok (.Ok ())

/-- Explicit satisfiability witness for `Wrap2ReceiptPasses` (confirming it is not vacuous). -/
theorem wrap2ReceiptPasses_satisfiable {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (req_bytes : Array Std.U8 429#usize) (after_bytes : Array Std.U8 848#usize)
    (henc : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req =
      .ok (.Ok req_bytes))
    (hafter : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
      stmt.transition.candidate_afterstate = .ok after_bytes) :
    Wrap2ReceiptPasses dInst digest req stmt (Slice.from [] (by simp)) (.ok (.Err .AttemptsExhausted)) := by
  refine ⟨⟨req_bytes, henc⟩, ⟨after_bytes, hafter⟩, by simp [Slice.from_val], ?_⟩
  intro proof ranks attempt h _
  have h' := Result.ok_injective h
  cases h'

/-! ## 3. Exact step-by-step lemmas for every path of `emittedWrap2Call` -/

private theorem emittedWrap2Call_div {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8) :
    emittedWrap2Call dInst digest req stmt tr hints carrier .div = .div := by
  unfold emittedWrap2Call
    AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
    proverOfRetry5
  change Std.bind (Std.bind .div _) _ = .div
  rw [bind_div, bind_div]

private theorem emittedWrap2Call_vis {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (e : RustEffect.Input) (k : RustEffect.Output e → Retry5.Output) :
    ∃ k', emittedWrap2Call dInst digest req stmt tr hints carrier (.vis e k) = .vis e k' := by
  have h1 : (proverOfRetry5 (.vis e k)).prove () stmt tr .S2 =
      Result.vis e (fun x => Std.bind (k x) fun r =>
        match r with
        | core.result.Result.Ok (proof, ranks, attempt) =>
          ok (core.result.Result.Ok (proof, ranks, attempt), ())
        | core.result.Result.Err err => ok (core.result.Result.Err (toWrap2Error err), ())) :=
    bind_vis e k _
  unfold emittedWrap2Call
    AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
  rw [h1, bind_vis]
  exact ⟨_, rfl⟩

/-- Uniform post-`PROOF_BYTES` unfolding when `proof.val.length = 65372`. -/
private theorem emittedWrap2Call_len65372 {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (hlen : proof.val.length = 65372) :
    emittedWrap2Call dInst digest req stmt tr hints carrier (.ok (.Ok (proof, ranks, attempt))) =
      (Std.bind (AspisV2Wrap2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
          dInst stmt (alloc.vec.Vec.deref proof) digest) fun r1 =>
        match r1 with
        | core.result.Result.Ok _ =>
          Std.bind (AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req) fun r2 =>
          match r2 with
          | core.result.Result.Ok req_b =>
            Std.bind (AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
              stmt.transition.candidate_afterstate) fun after_b =>
            if carrier.len > 65535#usize then
              ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.CarrierLength, ())
            else
              do
                let carrier_len ← lift (UScalar.cast .U16 carrier.len)
                let i3 ← lift (UScalar.cast .U8 carrier_len)
                let i4 ← lift (Std.U16.wrapping_shr carrier_len 8#u32)
                let i5 ← lift (UScalar.cast .U8 i4)
                let s1 ← lift (Array.to_slice req_b)
                let i7 ← lift (Std.Usize.wrapping_add 8#usize s1.len)
                let s2 ← lift (Array.to_slice after_b)
                let i9 ← lift (Std.Usize.wrapping_add i7 s2.len)
                let i10 ← lift (Std.Usize.wrapping_add i9 65372#usize)
                let i11 ← lift (Std.Usize.wrapping_add i10 4#usize)
                let i12 ← lift (Std.Usize.wrapping_add i11 2#usize)
                let i14 ← lift (Std.Usize.wrapping_add i12 carrier.len)
                let s3 ← lift (Array.to_slice AspisV2Wrap2.browser_payment_v2.V2_RELAY_MAGIC)
                let body1 ← AspisV2Wrap2.browser_payment_v2.push_slice (alloc.vec.Vec.with_capacity Std.U8 i14) s3
                let s4 ← lift (Array.to_slice req_b)
                let body2 ← AspisV2Wrap2.browser_payment_v2.push_slice body1 s4
                let s5 ← lift (Array.to_slice after_b)
                let body3 ← AspisV2Wrap2.browser_payment_v2.push_slice body2 s5
                let body4 ← AspisV2Wrap2.browser_payment_v2.push_slice body3 (alloc.vec.Vec.deref proof)
                let s7 ← lift (Array.to_slice hints)
                let body5 ← AspisV2Wrap2.browser_payment_v2.push_slice body4 s7
                let s8 ← lift (Array.to_slice (Array.make 2#usize [i3, i5]))
                let body6 ← AspisV2Wrap2.browser_payment_v2.push_slice body5 s8
                let body7 ← AspisV2Wrap2.browser_payment_v2.push_slice body6 carrier
                ok (core.result.Result.Ok
                  ({ body := body7, proof_bytes := 65372#usize, attempt := attempt } :
                    AspisV2Wrap2.browser_payment_v2.Publication24), ())
          | core.result.Result.Err _ =>
            ok (core.result.Result.Err AspisV2Wrap2.browser_payment_v2.PublicationError24.EncodeRequest, ())
        | core.result.Result.Err e =>
          ok (core.result.Result.Err (AspisV2Wrap2.browser_payment_v2.PublicationError24.Verify e), ())) := by
  have hlen_eq : alloc.vec.Vec.len proof = 65372#usize := UScalar.eq_of_val_eq hlen
  have hprove : (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt)))).prove () stmt tr .S2 =
      .ok (.Ok (proof, ranks, attempt), ()) := by
    change Std.bind (Result.ok (core.result.Result.Ok (proof, ranks, attempt))) _ = _; rw [bind_ok]
  unfold emittedWrap2Call
    AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest
  rw [hprove, bind_ok]
  change Std.bind AspisV2Wrap2.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES _ = _
  rw [wrap2_proof_bytes_eq, bind_ok]
  simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rfl

/-- Helper: whenever `emittedWrap2Call` on `Ok (proof, ranks, attempt)` finishes in `Ok pub`,
    its attempt index equals `attempt` (and if `attempt ≥ 8`, `observeWrap2` falls back to `other`). -/
private theorem emittedWrap2Call_ok_attempt_eq {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (pub : AspisV2Wrap2.browser_payment_v2.Publication24)
    (hcall : emittedWrap2Call dInst digest req stmt tr hints carrier (.ok (.Ok (proof, ranks, attempt))) =
      .ok (.Ok pub, ())) :
    pub.attempt = attempt := by
  by_cases hlen : proof.val.length = 65372
  · rw [emittedWrap2Call_len65372 dInst digest req stmt tr hints carrier proof ranks attempt hlen] at hcall
    obtain ⟨r1, _, hcall⟩ := result_bind_eq_ok hcall
    cases r1 with
    | Err _ =>
      have h' := Result.ok_injective hcall
      exact False.elim (by cases (Prod.mk.inj h').1)
    | Ok _ =>
      obtain ⟨r2, _, hcall⟩ := result_bind_eq_ok hcall
      cases r2 with
      | Err _ =>
        have h' := Result.ok_injective hcall
        exact False.elim (by cases (Prod.mk.inj h').1)
      | Ok req_b =>
        obtain ⟨after_b, _, hcall⟩ := result_bind_eq_ok hcall
        by_cases hcar : carrier.len > 65535#usize
        · simp only [hcar, ite_true] at hcall
          have h' := Result.ok_injective hcall
          exact False.elim (by cases (Prod.mk.inj h').1)
        · simp only [hcar, ite_false] at hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          have h' := Result.ok_injective hcall
          have hpub := core.result.Result.Ok.inj (Prod.mk.inj h').1
          rw [← hpub]
  · have hprove : (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt)))).prove () stmt tr .S2 =
        .ok (.Ok (proof, ranks, attempt), ()) := by
      change Std.bind (Result.ok (core.result.Result.Ok (proof, ranks, attempt))) _ = _; rw [bind_ok]
    have hbad := prove_payment_for_publication_24_bad_len
      (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt))))
      dInst req stmt tr hints carrier () () digest proof ranks attempt hprove hlen
    change emittedWrap2Call dInst digest req stmt tr hints carrier (.ok (.Ok (proof, ranks, attempt))) = _ at hbad
    rw [hbad] at hcall
    have h' := Result.ok_injective hcall
    exact False.elim (by cases (Prod.mk.inj h').1)

/-- Helper: `emittedWrap2Call` on `Ok (proof, ranks, attempt)` never returns `Err (Prover _)`. -/
private theorem emittedWrap2Call_ok_not_prover_err {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (proof : alloc.vec.Vec Std.U8) (ranks : Array Std.Usize 4#usize) (attempt : Std.U8)
    (e : AspisV2Wrap2.aspis_r1_cost_probe.verifier.Error) :
    emittedWrap2Call dInst digest req stmt tr hints carrier (.ok (.Ok (proof, ranks, attempt))) ≠
      .ok (.Err (.Prover e), ()) := by
  intro hcall
  by_cases hlen : proof.val.length = 65372
  · rw [emittedWrap2Call_len65372 dInst digest req stmt tr hints carrier proof ranks attempt hlen] at hcall
    obtain ⟨r1, _, hcall⟩ := result_bind_eq_ok hcall
    cases r1 with
    | Err _ =>
      have h' := Result.ok_injective hcall
      cases (core.result.Result.Err.inj (Prod.mk.inj h').1)
    | Ok _ =>
      obtain ⟨r2, _, hcall⟩ := result_bind_eq_ok hcall
      cases r2 with
      | Err _ =>
        have h' := Result.ok_injective hcall
        cases (core.result.Result.Err.inj (Prod.mk.inj h').1)
      | Ok req_b =>
        obtain ⟨after_b, _, hcall⟩ := result_bind_eq_ok hcall
        by_cases hcar : carrier.len > 65535#usize
        · simp only [hcar, ite_true] at hcall
          have h' := Result.ok_injective hcall
          cases (core.result.Result.Err.inj (Prod.mk.inj h').1)
        · simp only [hcar, ite_false] at hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          have hcall := lift_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          obtain ⟨_, _, hcall⟩ := result_bind_eq_ok hcall
          have h' := Result.ok_injective hcall
          cases (Prod.mk.inj h').1
  · have hprove : (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt)))).prove () stmt tr .S2 =
        .ok (.Ok (proof, ranks, attempt), ()) := by
      change Std.bind (Result.ok (core.result.Result.Ok (proof, ranks, attempt))) _ = _; rw [bind_ok]
    have hbad := prove_payment_for_publication_24_bad_len
      (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt))))
      dInst req stmt tr hints carrier () () digest proof ranks attempt hprove hlen
    change emittedWrap2Call dInst digest req stmt tr hints carrier (.ok (.Ok (proof, ranks, attempt))) = _ at hbad
    rw [hbad] at hcall
    have h' := Result.ok_injective hcall
    cases (core.result.Result.Err.inj (Prod.mk.inj h').1)

/-! ## 4. Unconditional Framed Equivalence (Zero Wrapper Assumptions) -/

/-- **Unconditional exact framed equivalence**: for EVERY `Retry5.Output`, `Digest32` provider,
    request, statement, trace, hints, and carrier (with ZERO wrapper assumptions), running the
    unmodified emitted `AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest`
    agrees pointwise with applying the pure public post-processor `publicPublish24` to
    `Coupling.observe (fun _ => .failedSeed) o`. -/
theorem observeWrap2Framed_eq_publicPublish24 {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (o : Retry5.Output) :
    observeWrap2Framed dInst digest req stmt tr hints carrier o =
      publicPublish24 dInst digest req stmt hints carrier (Coupling.observe (fun _ => .failedSeed) o) := by
  cases o using Result.cases with
  | div =>
    have hcall := emittedWrap2Call_div dInst digest req stmt tr hints carrier
    change observeWrap2Framed dInst digest req stmt tr hints carrier .div = _
    simp only [observeWrap2Framed, Coupling.observe, hcall, Result.match.div, publicPublish24]
  | vis e k =>
    obtain ⟨k', hcall⟩ := emittedWrap2Call_vis dInst digest req stmt tr hints carrier e k
    change observeWrap2Framed dInst digest req stmt tr hints carrier (.vis e k) = _
    simp only [observeWrap2Framed, Coupling.observe, hcall, Result.match.vis, publicPublish24]
  | ret r =>
    change observeWrap2Framed dInst digest req stmt tr hints carrier (.ok r) =
      publicPublish24 dInst digest req stmt hints carrier (Coupling.observe (fun _ => .failedSeed) (.ok r))
    cases r with
    | Err e =>
      have hprove : (proverOfRetry5 (.ok (.Err e))).prove () stmt tr .S2 =
          .ok (.Err (toWrap2Error e), ()) := by
        change Std.bind (Result.ok (core.result.Result.Err e)) _ = _; rw [bind_ok]
      have hcall : emittedWrap2Call dInst digest req stmt tr hints carrier (.ok (.Err e)) =
          .ok (.Err (.Prover (toWrap2Error e)), ()) :=
        prove_payment_for_publication_24_prover_err
          (proverOfRetry5 (.ok (.Err e))) dInst req stmt tr hints carrier () () digest
          (toWrap2Error e) hprove
      cases e <;>
        simp only [observeWrap2Framed, Coupling.observe, hcall, toWrap2Error,
          Result.match.ok, publicPublish24]
    | Ok tup =>
      rcases tup with ⟨proof, ranks, attempt⟩
      have hprove : (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt)))).prove () stmt tr .S2 =
          .ok (.Ok (proof, ranks, attempt), ()) := by
        change Std.bind (Result.ok (core.result.Result.Ok (proof, ranks, attempt))) _ = _; rw [bind_ok]
      by_cases hatt : attempt.val < 8
      · simp only [Coupling.observe, Result.match.ok, hatt, _root_.dite_true, publicPublish24]
        by_cases hlen : proof.val.length = 65372
        · have hblen : (ProverRefine2.bytes proof.val).length = 65372 := by
            rw [ProverRefine2.bytes_length]; exact hlen
          simp only [hblen, _root_.dite_true]
          have hslice :
              Slice.from (ofBytes (ProverRefine2.bytes proof.val)) (by
                rw [ofBytes_length, hblen]
                exact V2.ProverRefine4.usize_max_ge_big 65372 (by decide)) =
              alloc.vec.Vec.deref proof := by
            apply Slice.ext
            simp [alloc.vec.Vec.deref, Slice.from_val, ofBytes_bytes]
          have hcall_eq := emittedWrap2Call_len65372 dInst digest req stmt tr hints carrier
            proof ranks attempt hlen
          rw [hslice]
          cases hver : AspisV2Wrap2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
              dInst stmt (alloc.vec.Vec.deref proof) digest using Result.cases with
          | div =>
            rw [hver, bind_div] at hcall_eq
            simp only [observeWrap2Framed, hcall_eq, Result.match.div]
          | vis e k =>
            rw [hver, bind_vis] at hcall_eq
            simp only [observeWrap2Framed, hcall_eq, Result.match.vis]
          | ret vr =>
            cases vr with
            | Err ve =>
              have hcall : emittedWrap2Call dInst digest req stmt tr hints carrier
                  (.ok (.Ok (proof, ranks, attempt))) = .ok (.Err (.Verify ve), ()) :=
                prove_payment_for_publication_24_verify_err
                  (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt))))
                  dInst req stmt tr hints carrier () () digest proof ranks attempt ve
                  hprove hlen hver
              simp only [observeWrap2Framed, hcall, Result.match.ok]
            | Ok u =>
              rw [hver, bind_ok] at hcall_eq
              dsimp only at hcall_eq
              cases henc : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode req
                  using Result.cases with
              | div =>
                rw [henc, bind_div] at hcall_eq
                simp only [observeWrap2Framed, hcall_eq, Result.match.div, Result.match.ok]
              | vis e k =>
                rw [henc, bind_vis] at hcall_eq
                simp only [observeWrap2Framed, hcall_eq, Result.match.vis, Result.match.ok]
              | ret er =>
                cases er with
                | Err _ =>
                  rw [henc, bind_ok] at hcall_eq
                  dsimp only at hcall_eq
                  simp only [observeWrap2Framed, hcall_eq, Result.match.ok]
                | Ok req_b =>
                  rw [henc, bind_ok] at hcall_eq
                  dsimp only at hcall_eq
                  cases hafter : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
                      stmt.transition.candidate_afterstate using Result.cases with
                  | div =>
                    rw [hafter, bind_div] at hcall_eq
                    simp only [observeWrap2Framed, hcall_eq, Result.match.div, Result.match.ok]
                  | vis e k =>
                    rw [hafter, bind_vis] at hcall_eq
                    simp only [observeWrap2Framed, hcall_eq, Result.match.vis, Result.match.ok]
                  | ret after_b =>
                    rw [hafter, bind_ok] at hcall_eq
                    by_cases hcar : carrier.val.length ≤ 65535
                    · obtain ⟨pub, hcall, _, hpub_att, hpub_body⟩ :=
                        prove_payment_for_publication_24_ok_spec
                          (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt))))
                          dInst req stmt tr hints carrier () () digest
                          proof ranks attempt req_b after_b
                          hprove hlen hver henc hafter hcar
                      simp only [observeWrap2Framed, emittedWrap2Call, hcall, Result.match.ok,
                        hpub_att, hatt, _root_.dite_true, hpub_body, hcar, ite_true,
                        alloc.vec.Vec.deref, Slice.from_val]
                    · have hgt : carrier.len > 65535#usize := by
                        change 65535 < carrier.val.length; omega
                      simp only [hgt, ite_true] at hcall_eq
                      simp only [observeWrap2Framed, hcall_eq, Result.match.ok, hcar, ite_false]
        · have hblen : (ProverRefine2.bytes proof.val).length ≠ 65372 := by
            rw [ProverRefine2.bytes_length]; exact hlen
          have hcall : emittedWrap2Call dInst digest req stmt tr hints carrier
              (.ok (.Ok (proof, ranks, attempt))) = .ok (.Err .ProofLength, ()) :=
            prove_payment_for_publication_24_bad_len
              (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt))))
              dInst req stmt tr hints carrier () () digest proof ranks attempt hprove hlen
          simp only [observeWrap2Framed, hcall, Result.match.ok, hblen, _root_.dite_false]
      · simp only [Coupling.observe, Result.match.ok, hatt, _root_.dite_false, publicPublish24]
        cases hres : emittedWrap2Call dInst digest req stmt tr hints carrier
            (.ok (.Ok (proof, ranks, attempt))) using Result.cases with
        | div => simp only [observeWrap2Framed, hres, Result.match.div]
        | vis e k => simp only [observeWrap2Framed, hres, Result.match.vis]
        | ret pair =>
          rcases pair with ⟨pr, u⟩
          cases pr with
          | Ok pub =>
            have hpa := emittedWrap2Call_ok_attempt_eq dInst digest req stmt tr hints carrier
              proof ranks attempt pub hres
            simp only [observeWrap2Framed, hres, Result.match.ok, hpa, hatt, _root_.dite_false]
          | Err pe =>
            cases pe with
            | Prover e =>
              exact False.elim (emittedWrap2Call_ok_not_prover_err dInst digest req stmt tr
                hints carrier proof ranks attempt e hres)
            | ProofLength | Verify _ | EncodeRequest | CarrierLength =>
              simp only [observeWrap2Framed, hres, Result.match.ok]

/-! ## 5. Per-Receipt Pointwise Equivalence for Unframed `observeWrap2` -/

/-- For any prover receipt `o` satisfying the non-vacuous per-receipt condition `Wrap2ReceiptPasses`,
    running the emitted `AspisV2Wrap2` wrapper and extracting the proof from its `AS2REL01` body
    agrees pointwise with `V2.Coupling.observe`. -/
theorem observeWrap2_eq_observe {HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : Array Std.U8 4#usize) (carrier : Slice Std.U8)
    (other : Retry5.Output → Wire.Result) (o : Retry5.Output)
    (hready : Wrap2ReceiptPasses dInst digest req stmt carrier o) :
    observeWrap2 dInst digest req stmt tr hints carrier other o = Coupling.observe other o := by
  rcases hready with ⟨⟨req_bytes, henc⟩, ⟨after_bytes, hafter⟩, hcar, hproof_ok⟩
  cases o using Result.cases with
  | div =>
    have hcall := emittedWrap2Call_div dInst digest req stmt tr hints carrier
    change observeWrap2 dInst digest req stmt tr hints carrier other .div = Coupling.observe other .div
    simp only [observeWrap2, Coupling.observe, hcall, Result.match.div]
  | vis e k =>
    obtain ⟨k', hcall⟩ := emittedWrap2Call_vis dInst digest req stmt tr hints carrier e k
    simp only [observeWrap2, Coupling.observe, hcall, Result.match.vis]
  | ret r =>
    cases r with
    | Err e =>
      have hprove : (proverOfRetry5 (.ok (.Err e))).prove () stmt tr .S2 =
          .ok (.Err (toWrap2Error e), ()) := by
        change Std.bind (Result.ok (core.result.Result.Err e)) _ = _; rw [bind_ok]
      have hcall : emittedWrap2Call dInst digest req stmt tr hints carrier (.ok (.Err e)) =
          .ok (.Err (.Prover (toWrap2Error e)), ()) :=
        prove_payment_for_publication_24_prover_err
          (proverOfRetry5 (.ok (.Err e))) dInst req stmt tr hints carrier () () digest
          (toWrap2Error e) hprove
      cases e <;>
        simp only [observeWrap2, Coupling.observe, hcall, toWrap2Error, Result.match.ok]
    | Ok tup =>
      rcases tup with ⟨proof, ranks, attempt⟩
      have hprove : (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt)))).prove () stmt tr .S2 =
          .ok (.Ok (proof, ranks, attempt), ()) := by
        change Std.bind (Result.ok (core.result.Result.Ok (proof, ranks, attempt))) _ = _; rw [bind_ok]
      by_cases hatt : attempt.val < 8
      · obtain ⟨hlen, hver⟩ := hproof_ok proof ranks attempt rfl hatt
        obtain ⟨pub, hcall, _, hpub_att, hpub_body⟩ :=
          prove_payment_for_publication_24_ok_spec
            (proverOfRetry5 (.ok (.Ok (proof, ranks, attempt))))
            dInst req stmt tr hints carrier () () digest
            proof ranks attempt req_bytes after_bytes
            hprove hlen hver henc hafter hcar
        have hrec := proof_of_expectedRelayBody req_bytes after_bytes
          proof.val hints carrier hlen
        change observeWrap2 dInst digest req stmt tr hints carrier other (.ok (.Ok (proof, ranks, attempt))) = _
        simp only [observeWrap2, Coupling.observe, emittedWrap2Call, hcall, Result.match.ok,
          hpub_att, hatt, _root_.dite_true, hpub_body, hrec]
      · simp only [Coupling.observe, Result.match.ok, hatt, _root_.dite_false]
        cases hres : emittedWrap2Call dInst digest req stmt tr hints carrier
            (.ok (.Ok (proof, ranks, attempt))) using Result.cases with
        | div => simp only [observeWrap2, hres, Result.match.div]
        | vis e k => simp only [observeWrap2, hres, Result.match.vis]
        | ret pair =>
          rcases pair with ⟨pr, u⟩
          cases pr with
          | Ok pub =>
            have hpa := emittedWrap2Call_ok_attempt_eq dInst digest req stmt tr hints carrier
              proof ranks attempt pub hres
            simp only [observeWrap2, hres, Result.match.ok, hpa, hatt, _root_.dite_false]
          | Err pe =>
            cases pe with
            | Prover e =>
              exact False.elim (emittedWrap2Call_ok_not_prover_err dInst digest req stmt tr
                hints carrier proof ranks attempt e hres)
            | ProofLength | Verify _ | EncodeRequest | CarrierLength =>
              simp only [observeWrap2, hres, Result.match.ok]

/-! ## 6. Emitted Browser Wrapper Adaptive Campaign Drivers -/

/-- Adaptive campaign execution whose payment oracle runs the unmodified emitted
    `AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest`
    on every payment over the durable-storage multi-attempt `AspisV2Client` runtime. -/
def emittedWrap2Drive {I V HD : Type}
    (H : MultiRho3.Hash) (a : Client.Hooks I) (other : Retry5.Output → Wire.Result)
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → Slice Std.U8) :
    {n r : ℕ} → Wire.Client I V n r → (Fin n → Digest) → Client.Disk → PMF V
  | _, _, .done v, _, _ => v
  | _, _, .ask k f, s, d => emittedWrap2Drive H a other dInst digest req stmt tr hints carrier (f (H k)) s d
  | _, _, .pay j f, s, d => (a.plans j (s 0) d).bind fun plan =>
      let z := Client.receipt H a j (s 0) d plan
      emittedWrap2Drive H a other dInst digest req stmt tr hints carrier
        (f (observeWrap2 dInst digest (req j) (stmt j) (tr j) (hints j) (carrier j) other z.out))
        (Fin.tail s) z.disk

theorem emittedWrap2Drive_eq_clientDrive {I V HD : Type}
    (H : MultiRho3.Hash) (a : Client.Hooks I) (other : Retry5.Output → Wire.Result)
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → Slice Std.U8)
    (hready : ∀ j s d plan,
      Wrap2ReceiptPasses dInst digest (req j) (stmt j) (carrier j)
        (Client.receipt H a j s d plan).out) :
    ∀ {n r : ℕ} (t : Wire.Client I V n r) (s : Fin n → Digest) (d : Client.Disk),
      emittedWrap2Drive H a other dInst digest req stmt tr hints carrier t s d =
        Client.drive H a other t s d := by
  intro n r t
  induction t with
  | done v => intro _ _; rfl
  | ask k f ih =>
    intro s d
    exact ih (H k) s d
  | pay j f ih =>
    intro s d
    simp only [emittedWrap2Drive, Client.drive]
    congr 1
    funext plan
    rw [observeWrap2_eq_observe dInst digest (req j) (stmt j) (tr j) (hints j) (carrier j) other
      (Client.receipt H a j (s 0) d plan).out (hready j (s 0) d plan)]
    exact ih _ _ _

/-- An adaptive observer that receives the full `AS2REL01` framed relayer payload `BrowserObs`
    returned by `AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest`. -/
inductive BrowserClient (I V : Type) : ℕ → ℕ → Type where
  | done : PMF V → BrowserClient I V 0 0
  | ask {n r : ℕ} : Bytes → (Digest → BrowserClient I V n r) → BrowserClient I V n (r + 1)
  | pay {n r : ℕ} : I → (BrowserObs → BrowserClient I V n r) → BrowserClient I V (n + 1) r

/-- Compile a `BrowserClient` into a `Wire.Client` by applying the purely public `publicPublish24`
    post-processor (length check, pinned `AspisV2` `verify_unobserved`, encode, and `AS2REL01`
    framing) to every `Wire.Result`. -/
def compileBrowserClient {I V HD : Type}
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → Slice Std.U8) :
    {n r : ℕ} → BrowserClient I V n r → Wire.Client I V n r
  | _, _, .done v => .done v
  | _, _, .ask k f => .ask k (fun d => compileBrowserClient dInst digest req stmt hints carrier (f d))
  | _, _, .pay j f => .pay j (fun r =>
      compileBrowserClient dInst digest req stmt hints carrier
        (f (publicPublish24 dInst digest (req j) (stmt j) (hints j) (carrier j) r)))

/-- Execute a `BrowserClient` directly against the unmodified emitted `AspisV2Wrap2` wrapper
    returning the complete `AS2REL01` framed relayer payload `Publication24.body`. -/
def emittedWrap2FramedDrive {I V HD : Type}
    (H : MultiRho3.Hash) (a : Client.Hooks I)
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → Slice Std.U8) :
    {n r : ℕ} → BrowserClient I V n r → (Fin n → Digest) → Client.Disk → PMF V
  | _, _, .done v, _, _ => v
  | _, _, .ask k f, s, d => emittedWrap2FramedDrive H a dInst digest req stmt tr hints carrier (f (H k)) s d
  | _, _, .pay j f, s, d => (a.plans j (s 0) d).bind fun plan =>
      let z := Client.receipt H a j (s 0) d plan
      emittedWrap2FramedDrive H a dInst digest req stmt tr hints carrier
        (f (observeWrap2Framed dInst digest (req j) (stmt j) (tr j) (hints j) (carrier j) z.out))
        (Fin.tail s) z.disk

/-- **Unconditional driver equivalence** (ZERO wrapper assumptions): running a `BrowserClient`
    against the unmodified emitted `AspisV2Wrap2` wrapper equals `Client.drive` on the
    `publicPublish24`-compiled client. -/
theorem emittedWrap2FramedDrive_eq_clientDrive {I V HD : Type}
    (H : MultiRho3.Hash) (a : Client.Hooks I)
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : HD)
    (req : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (stmt : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (tr : I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_trace.Trace24)
    (hints : I → Array Std.U8 4#usize) (carrier : I → Slice Std.U8) :
    ∀ {n r : ℕ} (t : BrowserClient I V n r) (s : Fin n → Digest) (d : Client.Disk),
      emittedWrap2FramedDrive H a dInst digest req stmt tr hints carrier t s d =
        Client.drive H a (fun _ => .failedSeed)
          (compileBrowserClient dInst digest req stmt hints carrier t) s d := by
  intro n r t
  induction t with
  | done v => intro _ _; rfl
  | ask k f ih =>
    intro s d
    exact ih (H k) s d
  | pay j f ih =>
    intro s d
    simp only [emittedWrap2FramedDrive, compileBrowserClient, Client.drive]
    congr 1
    funext plan
    rw [observeWrap2Framed_eq_publicPublish24 dInst digest (req j) (stmt j) (tr j) (hints j) (carrier j)]
    exact ih _ _ _

/-! ## 7. Headline Browser Wrapper Privacy Theorems (V2 Equivalent of V1 `Rel2RelBrowser`) -/

section Headlines

variable {K I V HD : Type} {r : ℕ} (e : Fin orderF ≃ F)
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
    (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)

local notation "lanes" => (fun x j => Construction.allFamilies _ (ok x j) _ (fields x j) D (families x j))
local notation "pairs" => (fun x j => Construction.includeBalance (paymentStatement (pay x j)) _ (ok x j) (links x j))
local notation "relation" => (fun x j => Construction.validTrace (paymentStatement (pay x j))
  D (args x j) (ok x j) (lanes x j) (pairs x j))
local notation "valid" => (fun x => Runtime.witness (tr x) D (pay x) (relation x))
local notation "rust" => (fun x => Runtime.input (st x) (tr x))
local notation "supply" => (fun (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) => Workspace.fresh w)

/-- **V2 Unconditional Full `AS2REL01`-Framed Browser Wrapper Privacy Headline**:
    With **zero wrapper assumptions** (`Wrap2PaymentReady` completely eliminated), when the
    adaptive observer receives the complete `AS2REL01` relayer payload `Publication24.body`
    produced by the unmodified emitted `AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest`
    (wired directly to pinned `V2-PIN-5` `AspisV2` verifier `323ccaad`, dropping private prover
    `_ranks`), its distinguishing advantage against the identically `publicPublish24`-framed
    public simulator is bounded by `620901 / 10^45 + (1 / 2^211 + discrepancy ...)`. -/
theorem privacy_browser_v2_rel2_framed
    (bClient : K → BrowserClient I V nMax r)
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : K → HD)
    (wrapReq : K → I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (wrapStmt : K → I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (wrapHints : K → I → Array Std.U8 4#usize) (wrapCarrier : K → I → Slice Std.U8)
    (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
        (Construction.includeBalance _ _ (ok y j) (links y j))))
      (fun y => compileBrowserClient dInst (digest y) (wrapReq y) (wrapStmt y)
        (wrapHints y) (wrapCarrier y) (bClient y)) extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
      (fun y => Runtime.witness
        (fun j => Construction.made (args y j) (ok y j)) D (pay y)
        (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
          (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
          (Construction.includeBalance _ _ (ok y j) (links y j))))
      (fun y => compileBrowserClient dInst (digest y) (wrapReq y) (wrapStmt y)
        (wrapHints y) (wrapCarrier y) (bClient y)) extra x) nMax →
      Runtime.Callbacks I)
    (new : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (published : ∀ x z, Runtime.publication
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileBrowserClient dInst (digest y) (wrapReq y) (wrapStmt y)
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      mode supply (cb x z))
    (after : ∀ x j, Construction.Request.correctTree (pay x j))
    (jobs : ∀ x z j s i, Workspace.tasks
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileBrowserClient dInst (digest y) (wrapReq y) (wrapStmt y)
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      w (st x j) (tr x j)
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
          (fun y => compileBrowserClient dInst (digest y) (wrapReq y) (wrapStmt y)
            (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z) s i)))
    (suffix : ∀ x z j s i, ClientProof.Seeded.suffix
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
        (fun y => compileBrowserClient dInst (digest y) (wrapReq y) (wrapStmt y)
          (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z)
      w (st x j) (tr x j) lo hi
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid
          (fun y => compileBrowserClient dInst (digest y) (wrapReq y) (wrapStmt y)
            (wrapHints y) (wrapCarrier y) (bClient y)) extra) (n := nMax) x z) s i)))
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (budget : r ≤ rMax) :
    let client := fun y => compileBrowserClient dInst (digest y) (wrapReq y) (wrapStmt y)
      (wrapHints y) (wrapCarrier y) (bClient y)
    let S := table e traceOrder D pay valid client extra
    let H := Fourteen.Adaptive.oracle S (n := nMax)
    let B := fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
      supply (plans x z) (cb x z)
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (emittedWrap2FramedDrive (H x z) (B x z) dInst (digest x)
        (wrapReq x) (wrapStmt x) (fun j => ClientProof.trace (tr x j))
        (wrapHints x) (wrapCarrier x) (bClient x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) := by
  intro client S H B
  have hbase := submittedComparison e keys D pay args ok fields families links client extra lo hi
    (fun _ => .failedSeed) io mode w plans cb new published after jobs suffix large small budget
  have heq :
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (emittedWrap2FramedDrive (H x z) (B x z) dInst (digest x)
          (wrapReq x) (wrapStmt x) (fun j => ClientProof.trace (tr x j))
          (wrapHints x) (wrapCarrier x) (bClient x) z.2 []).map fun v => (x, v)) =
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (Client.drive (H x z) (B x z) (fun _ => .failedSeed) (client x) z.2 []).map fun v => (x, v)) := by
    congr 1; funext x
    congr 1; funext z
    rw [emittedWrap2FramedDrive_eq_clientDrive (H x z) (B x z) dInst (digest x)
      (wrapReq x) (wrapStmt x) (fun j => ClientProof.trace (tr x j))
      (wrapHints x) (wrapCarrier x)]
  rw [heq]
  exact hbase

/-- **V2 Browser Wrapper Privacy Headline (`Rel2RelBrowser` equivalent, arbitrary oracle-dependent
    `Digest32` provider)**: composes the unmodified `V2-PIN-5R6` emitted browser wrapper
    `AspisV2Wrap2.browser_payment_v2.prove_payment_for_publication_24_with_digest`
    (wired directly to pinned `AspisV2` verifier `323ccaad`, zero new axioms) with the
    `AspisV2Client` / `AspisV2Prover` multi-attempt execution (`6dd16b61`, `dd53cea7`),
    the durable OPFS storage contract `Store.DurableStorage`, and the `130.24`-bit
    adaptive campaign privacy model, under the satisfiable per-receipt completeness condition
    `Wrap2ReceiptPasses` on the actual receipts produced by `Client.receipt`. -/
theorem privacy_browser_v2_rel2
    (client : K → Wire.Client I V nMax r)
    (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
        (Construction.includeBalance _ _ (ok y j) (links y j)))) client extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
      (fun y => Runtime.witness
        (fun j => Construction.made (args y j) (ok y j)) D (pay y)
        (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
          (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
          (Construction.includeBalance _ _ (ok y j) (links y j)))) client extra x) nMax →
      Runtime.Callbacks I)
    (dInst : AspisV2Wrap2.aspis_core.digest.Digest32 HD) (digest : K → MultiRho3.Hash → HD)
    (wrapReq : K → I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (wrapStmt : K → I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (wrapHints : K → I → Array Std.U8 4#usize) (wrapCarrier : K → I → Slice Std.U8)
    (hwrap : ∀ x z j s d plan,
      let Hx := Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z
      let Bx := Runtime.execution Hx io mode (args x) (st x) (tr x) supply (plans x z) (cb x z)
      Wrap2ReceiptPasses dInst (digest x Hx) (wrapReq x j) (wrapStmt x j) (wrapCarrier x j)
        (Client.receipt Hx Bx j s d plan).out)
    (new : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (published : ∀ x z, Runtime.publication
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z)
      mode supply (cb x z))
    (after : ∀ x j, Construction.Request.correctTree (pay x j))
    (jobs : ∀ x z j s i, Workspace.tasks
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z)
      w (st x j) (tr x j)
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z) s i)))
    (suffix : ∀ x z j s i, ClientProof.Seeded.suffix
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z)
      w (st x j) (tr x j) lo hi
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z) s i)))
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (budget : r ≤ rMax) :
    let S := table e traceOrder D pay valid client extra
    let H := Fourteen.Adaptive.oracle S (n := nMax)
    let B := fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
      supply (plans x z) (cb x z)
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (emittedWrap2Drive (H x z) (B x z) other dInst (digest x (H x z))
        (wrapReq x) (wrapStmt x) (fun j => ClientProof.trace (tr x j))
        (wrapHints x) (wrapCarrier x) (client x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) := by
  intro S H B
  have hbase := submittedComparison e keys D pay args ok fields families links client extra lo hi
    other io mode w plans cb new published after jobs suffix large small budget
  have heq :
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (emittedWrap2Drive (H x z) (B x z) other dInst (digest x (H x z))
          (wrapReq x) (wrapStmt x) (fun j => ClientProof.trace (tr x j))
          (wrapHints x) (wrapCarrier x) (client x) z.2 []).map fun v => (x, v)) =
      (keys.bind fun x => (coins (S x) nMax).bind fun z =>
        (Client.drive (H x z) (B x z) other (client x) z.2 []).map fun v => (x, v)) := by
    congr 1; funext x
    congr 1; funext z
    rw [emittedWrap2Drive_eq_clientDrive (H x z) (B x z) other dInst (digest x (H x z))
      (wrapReq x) (wrapStmt x) (fun j => ClientProof.trace (tr x j))
      (wrapHints x) (wrapCarrier x) (hwrap x z)]
  rw [heq]
  exact hbase

/-- **V2 Random-Oracle Browser Wrapper Privacy Corollary**: instantiates `privacy_browser_v2_rel2`
    directly at `roDigest32` wired to the live random oracle `H x z`. -/
theorem privacy_browser_v2_rel2_ro
    (client : K → Wire.Client I V nMax r)
    (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
        (Construction.includeBalance _ _ (ok y j) (links y j)))) client extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
      (fun y => Runtime.witness
        (fun j => Construction.made (args y j) (ok y j)) D (pay y)
        (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
          (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (families y j))
          (Construction.includeBalance _ _ (ok y j) (links y j)))) client extra x) nMax →
      Runtime.Callbacks I)
    (wrapReq : K → I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (wrapStmt : K → I → AspisV2Wrap2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (wrapHints : K → I → Array Std.U8 4#usize) (wrapCarrier : K → I → Slice Std.U8)
    (hwrap : ∀ x z j s d plan,
      let Hx := Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z
      let Bx := Runtime.execution Hx io mode (args x) (st x) (tr x) supply (plans x z) (cb x z)
      Wrap2ReceiptPasses roDigest32 Hx (wrapReq x j) (wrapStmt x j) (wrapCarrier x j)
        (Client.receipt Hx Bx j s d plan).out)
    (new : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (published : ∀ x z, Runtime.publication
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z)
      mode supply (cb x z))
    (after : ∀ x j, Construction.Request.correctTree (pay x j))
    (jobs : ∀ x z j s i, Workspace.tasks
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z)
      w (st x j) (tr x j)
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z) s i)))
    (suffix : ∀ x z j s i, ClientProof.Seeded.suffix
      (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z)
      w (st x j) (tr x j) lo hi
      (block (attemptSeed
        (Fourteen.Adaptive.oracle (table e traceOrder D pay valid client extra) (n := nMax) x z) s i)))
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (budget : r ≤ rMax) :
    let S := table e traceOrder D pay valid client extra
    let H := Fourteen.Adaptive.oracle S (n := nMax)
    let B := fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
      supply (plans x z) (cb x z)
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (emittedWrap2Drive (H x z) (B x z) other roDigest32 (H x z)
        (wrapReq x) (wrapStmt x) (fun j => ClientProof.trace (tr x j))
        (wrapHints x) (wrapCarrier x) (client x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) :=
  privacy_browser_v2_rel2 e keys D pay args ok fields families links extra lo hi other io mode w
    client plans cb roDigest32 (fun _ H => H) wrapReq wrapStmt wrapHints wrapCarrier hwrap
    new published after jobs suffix large small budget

end Headlines

/-- Numeric bound confirming the simulator+storage term lies strictly below `2^-130` (`> 130.24` bits). -/
theorem privacy_browser_v2_rel2_bound_lt_2_neg_130 :
    (620901 : ℝ) / 10^45 + 1 / 2^211 < 1 / 2^130 := by
  norm_num

end V2.Wrap2
