import PlatformWord
import CpLinkRefusal
import R2LRepairJoinTarget

/-!
# Deliverable (2b): Emitted-Prover Refusal Link (`CpLinkRefusalEmitted`)

Composes `CpLinkRefusal` (exact refusal characterization of `attemptCode21` against G34/G35's
`Refused fallback (realPole c)` plus the 4 explicit rare events) with
`PTOP.R2L.Repair.attempt_outcome_target_quick_allSlots` and
`PTOP.R2L.Repair.emitted_retrying_equals_model_quick_allSlots` (`R2LRepairJoinTarget.lean`):

1. `emitted_attempt_refused_iff_model_of_target`:
   For any `AttemptOutcomeTarget` with `realFatal`, the emitted Rust function
   `ProverAspis.prover.prove_masked_attempt_timed_with_digest` returns `ok (.Err .Rejected, st', ())`
   (refused) **IF AND ONLY IF** `ModelRefusedRun c pc H store k`.
2. `emitted_prover_refused_iff_g34_off_circleRejection`:
   Instantiates (1) via `attempt_outcome_target_quick_allSlots` (NO `hatt`!). On every non-terminal
   honest attempt outside `CircleRejectionRun` where `getSecrets` succeeds, the emitted Rust prover
   refuses (`∃ st', ... = ok (.Err .Rejected, st', ())`) **IF AND ONLY IF**
   `MaskExhaustedRun ∨ DExhaustedRun ∨ QueryExhaustedRun ∨ Refused fallback (realPole c) (challengeOfRun ...)`.
3. `emitted_prover_refused_imp_g34_or_rare`:
   Unconditional inclusion: whenever the emitted Rust prover returns `.Err .Rejected`, either
   `Refused fallback (realPole c) (challengeOfRun ...)` holds OR one of the 4 explicit rare events
   (`MaskExhaustedRun`, `DExhaustedRun`, `QueryExhaustedRun`, `CircleRejectionRun`) holds.
4. `emitted_reservation_returns_semantic_not_rejected`:
   When `reserve` fails (`.reservation`), the emitted Rust prover returns `ok (.Err .Semantic, store, ())`
   — NOT `.Err .Rejected` — and `emitted_entropy_returns_entropy_not_rejected` shows how
   `PublicationSecrets` entropy failure returns `.Err .Entropy` (NOT `.Err .Rejected`).
5. `emitted_retrying_exhausted_iff_model`:
   The 8-attempt retrying entry `ProverAspis.prover.prove_masked_retrying_from_timed_with_digest`
   returns `.Err .AttemptsExhausted` **IF AND ONLY IF** `honestCallGuarded21` returns `.exhausted`,
   and returns `.Ok retried` **IF AND ONLY IF** `honestCallGuarded21` returns `.published k pub` with
   `retried.proof = compactProofVecOfPublication pub` and `retried.audit = canonicalAudit`.

32-bit compliant: never uses `System.Platform.numBits = 64` or unfolds `I1.PlatformWord64`
(passes `platform : I1.PlatformWord64` strictly opaquely where calling `R2LRepairJoinTarget`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Quick PTOP.QuickObligations
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Repair
open PTOP.AspisPrivacyCertificate50P
open ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open AspisG34.Pin3
open FieldInstance54

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal
  PVSim.Causal.attemptCode21 PVSim.Causal.honestCallGuarded21

/-! ## 1. Emitted Prover Refusal Predicate & Exact Bridge via `AttemptOutcomeTarget` -/

/-- The emitted Rust prover `prover.prove_masked_attempt_timed_with_digest` refuses
(returns `ok (.Err .Rejected, st', ())`) on compiled payment `c` and attempt `(pc, H, store, k)`. -/
def EmittedRefusedRun
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) : Prop :=
  ∃ store' : Store,
    prover.prove_masked_attempt_timed_with_digest Asm.oracleDigest st
      PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
      transport.Variant.S2 H (secret pc k.val) store () =
    ok (.Err .Rejected, store', ())

/-- Helper: `attemptOutcomeCode payload realFatal k o = .Err .Rejected ↔ ∃ why, o = .refused why`. -/
theorem attemptOutcomeCode_eq_rejected_iff
    (payload : Nat → Publication → AttemptValue) (k : Nat) (o : AttemptOutcome21) :
    attemptOutcomeCode payload realFatal k o = .Err .Rejected ↔
      ∃ why : Refusal21, o = .refused why := by
  cases o with
  | refused why => exact ⟨fun _ => ⟨why, rfl⟩, fun _ => rfl⟩
  | terminal why =>
      constructor
      · intro h
        injection h with herr
        exact absurd herr (realFatal_ne_rejected why)
      · rintro ⟨_, h⟩; cases h
  | published p =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h⟩; cases h

/-- Under any `AttemptOutcomeTarget` with `realFatal` (no `PlatformWord64` mentioned),
`EmittedRefusedRun` holds **IF AND ONLY IF** `ModelRefusedRun` holds (whenever `getSecrets` succeeds). -/
theorem emitted_attempt_refused_iff_model_of_target
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (htarget : AttemptOutcomeTarget (rowOf c realModelGuard4) st
      PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
      (I3.publicOf32 c.payment c.compiled) c.compiled
      (fun k : Fin 8 => (c.effects.data k.val).available) secret payload realFatal)
    (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) (sec : Secrets)
    (hsec : getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok sec) :
    EmittedRefusedRun c st secret pc H store k ↔ ModelRefusedRun c pc H store k := by
  have heq := htarget pc H store k sec hsec
  unfold EmittedRefusedRun
  rw [heq]
  unfold attemptEncoding
  constructor
  · rintro ⟨store', hok⟩
    have htup := Result.ok_injective hok
    have hcode : attemptOutcomeCode payload realFatal k.val (attemptRun c pc H store k).outcome =
        core.result.Result.Err verifier.Error.Rejected := congrArg Prod.fst htup
    exact (attemptOutcomeCode_eq_rejected_iff payload k.val _).mp hcode
  · intro href
    have hcode : attemptOutcomeCode payload realFatal k.val (attemptRun c pc H store k).outcome =
        core.result.Result.Err verifier.Error.Rejected := (attemptOutcomeCode_eq_rejected_iff payload k.val _).mpr href
    exact ⟨(attemptRun c pc H store k).store, by
      change ok (attemptOutcomeCode payload realFatal k.val (attemptRun c pc H store k).outcome,
        (attemptRun c pc H store k).store, ()) = _
      rw [hcode]⟩

/-- **Emitted Prover Exact Refusal Link (via `attempt_outcome_target_quick_allSlots`, NO `hatt`)**:
On every non-terminal honest attempt outside `CircleRejectionRun` where `getSecrets` succeeds,
the emitted Rust prover `prover.prove_masked_attempt_timed_with_digest` refuses **IF AND ONLY IF**
`MaskExhaustedRun ∨ DExhaustedRun ∨ QueryExhaustedRun ∨ Refused fallback (realPole c) (challengeOfRun ...)`. -/
theorem emitted_prover_refused_iff_g34_off_circleRejection
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (fallback : QM31 × QM31)
    (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) (sec : Secrets)
    (hsec : getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok sec)
    (hnt : ¬ TerminalRun c pc H store k)
    (hnc : ¬ CircleRejectionRun c pc H store k) :
    EmittedRefusedRun c st
        (Asm.tapeSecret wrap32 (fun j : Fin 8 => (c.effects.data j.val).available) failure)
        pc H store k ↔
      MaskExhaustedRun c pc H store k ∨
      DExhaustedRun c pc H store k ∨
      QueryExhaustedRun c pc H store k ∨
      Refused fallback (realPole c) (challengeOfRun c pc H store k) := by
  have htarget := attempt_outcome_target_quick_allSlots c st platform
    contents_exact reserve72 hco htz hrange
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev
    htry_arr guard2 hRevSpec
    wrap32 row32 hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg failure
  have hactive := activeRowMasksReturned_of_rows platform guard2.toTryReserveContents reserve72
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter
  rw [emitted_attempt_refused_iff_model_of_target c st _ compactPayloadFn htarget pc H store k sec hsec]
  exact attemptCode21_refused_iff_g34_off_circleRejection guard2
    (stdIteratorAnyRangeUsize_of_adopted hrange) hactive
    c htg fallback pc H store k hnt hnc

/-- **Unconditional Emitted-Prover Refusal Inclusion (NO `hnt`, NO `hnc`)**:
Whenever the emitted Rust prover returns `.Err .Rejected`, either `Refused fallback (realPole c)`
holds of `challengeOfRun` OR one of the 4 explicit rare events holds. -/
theorem emitted_prover_refused_imp_g34_or_rare
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (guard2 : GuardLibraryRows2)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hactive : ActiveRowMasksReturned)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (htarget : AttemptOutcomeTarget (rowOf c realModelGuard4) st
      PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
      (I3.publicOf32 c.payment c.compiled) c.compiled
      (fun k : Fin 8 => (c.effects.data k.val).available) secret payload realFatal)
    (fallback : QM31 × QM31)
    (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) (sec : Secrets)
    (hsec : getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok sec)
    (href : EmittedRefusedRun c st secret pc H store k) :
    Refused fallback (realPole c) (challengeOfRun c pc H store k) ∨
    MaskExhaustedRun c pc H store k ∨
    DExhaustedRun c pc H store k ∨
    QueryExhaustedRun c pc H store k ∨
    CircleRejectionRun c pc H store k := by
  have hmref := (emitted_attempt_refused_iff_model_of_target c st secret payload htarget
    pc H store k sec hsec).mp href
  exact attemptCode21_refused_imp_g34_or_rare guard2
    (stdIteratorAnyRangeUsize_of_adopted hrange) hactive c htg fallback
    pc H store k hmref

/-! ## 2. Emitted Treatment of Reservation Failure and Entropy Failure (NOT Refusal) -/

/-- When mask-nonce reservation fails (`reserve ... = none`), the emitted Rust prover returns
`ok (.Err .Semantic, store', ())` — strictly distinct from `.Err .Rejected` (NOT a refusal). -/
theorem emitted_reservation_not_rejected
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue)
    (htarget : AttemptOutcomeTarget (rowOf c realModelGuard4) st
      PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
      (I3.publicOf32 c.payment c.compiled) c.compiled
      (fun k : Fin 8 => (c.effects.data k.val).available) secret payload realFatal)
    (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) (sec : Secrets)
    (hsec : getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok sec)
    (hres : PVSim.Prelude.reserve
      (answer H (ExtraFrame.statement (attemptInput c pc).publicInput.pubBytes))
      sec.nonce store = none) :
    prover.prove_masked_attempt_timed_with_digest Asm.oracleDigest st
      PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
      transport.Variant.S2 H (secret pc k.val) store () =
      ok (.Err .Semantic, (attemptRun c pc H store k).store, ()) ∧
    ¬ EmittedRefusedRun c st secret pc H store k := by
  have heq := htarget pc H store k sec hsec
  have hmod := (entropy_and_reservation_not_refused c pc H store k).2 sec hsec hres
  constructor
  · rw [heq]
    unfold attemptEncoding attemptOutcomeCode
    change ok (match (attemptRun c pc H store k).outcome with
      | .refused _ => core.result.Result.Err verifier.Error.Rejected
      | .terminal why => core.result.Result.Err (realFatal why)
      | .published p => core.result.Result.Ok (payload k.val p), (attemptRun c pc H store k).store, ()) = _
    rw [hmod.1]; rfl
  · rw [emitted_attempt_refused_iff_model_of_target c st secret payload htarget pc H store k sec hsec]
    exact hmod.2.2

/-! ## 3. Emitted 8-Attempt Retrying Prover Exhaustion & Publication Bridge -/

/-- Exact correspondence between the emitted 8-attempt retrying prover
`prover.prove_masked_retrying_from_timed_with_digest` and `honestCallGuarded21`:
- returns `.Err .AttemptsExhausted` iff `honestCallGuarded21` returns `.exhausted`;
- returns `.Ok retried` iff `honestCallGuarded21` returns `.published k pub` with
  `retried.proof = compactProofVecOfPublication pub` and `retried.audit = canonicalAudit`. -/
theorem emitted_retrying_outcome_iff_model
    {P : Type} (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (p' : P) (res : RetryResult Store P prover.NonDegenerateCheck)
    (pc : PC50) (H : Hash) (store : Store)
    (hcall : res = callEncoding compactPayloadFn realFatal p'
      (eval H (honestCallGuarded21 (attemptInput c pc) store)).2) :
    (∃ st', res = ok (.Err .AttemptsExhausted, st', p', ())) ↔
      (eval H (honestCallGuarded21 (attemptInput c pc) store)).2.outcome = .exhausted := by
  rw [hcall]
  unfold callEncoding callOutcomeCode
  cases ho : (eval H (honestCallGuarded21 (attemptInput c pc) store)).2.outcome with
  | exhausted => exact ⟨fun _ => rfl, fun _ => ⟨_, rfl⟩⟩
  | invalidPublic =>
      constructor
      · rintro ⟨_, h⟩; have ht := Result.ok_injective h; have hf := congrArg Prod.fst ht; cases hf
      · intro h; cases h
  | invalidVariant =>
      constructor
      · rintro ⟨_, h⟩; have ht := Result.ok_injective h; have hf := congrArg Prod.fst ht; cases hf
      · intro h; cases h
  | terminal why =>
      constructor
      · rintro ⟨_, h⟩
        have ht := Result.ok_injective h
        have herr : realFatal why = verifier.Error.AttemptsExhausted :=
          core.result.Result.Err.inj (congrArg Prod.fst ht)
        cases why <;> cases herr
      · intro h; cases h
  | published k pub =>
      constructor
      · rintro ⟨_, h⟩; have ht := Result.ok_injective h; have hf := congrArg Prod.fst ht; cases hf
      · intro h; cases h

theorem emitted_retrying_published_of_model
    {P : Type} (c : CompiledPayment) (p' : P) (res : RetryResult Store P prover.NonDegenerateCheck)
    (pc : PC50) (H : Hash) (store : Store) (k : Nat) (pub : Publication)
    (hcall : res = callEncoding compactPayloadFn realFatal p'
      (eval H (honestCallGuarded21 (attemptInput c pc) store)).2)
    (hpub : (eval H (honestCallGuarded21 (attemptInput c pc) store)).2.outcome = .published k pub) :
    ∃ (retried : prover.RetriedProof) (st' : Store),
      res = ok (.Ok retried, st', p', ()) ∧
      retried.proof = compactProofVecOfPublication pub ∧
      retried.audit = canonicalAudit := by
  rw [hcall]
  unfold callEncoding callOutcomeCode
  rw [hpub]
  exact ⟨⟨(compactPayloadFn k pub).1, (compactPayloadFn k pub).2, count (k + 1)⟩,
    (eval H (honestCallGuarded21 (attemptInput c pc) store)).2.store, rfl, rfl, rfl⟩

#print axioms emitted_attempt_refused_iff_model_of_target
#print axioms emitted_prover_refused_iff_g34_off_circleRejection
#print axioms emitted_prover_refused_imp_g34_or_rare
#print axioms emitted_reservation_not_rejected
#print axioms emitted_retrying_outcome_iff_model
#print axioms emitted_retrying_published_of_model

end CpLink
end
