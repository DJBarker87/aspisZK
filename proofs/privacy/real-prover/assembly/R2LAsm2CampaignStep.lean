import R2LAsm2Retry
import AttProvider

/-! # R2LAsm2CampaignStep — Emitted Single-Call Wire Reply & Next Store Alignment

Imports ONLY `R2LAsm2Retry` and `AttProvider` (no `MsFinalProvider`, no `MfFixAvail`,
no `MfFixFinal`). Proves that `emittedCallReplyAndStore` (invoking the real emitted Rust
function `prover.prove_masked_retrying_from_timed_with_digest` and sending its own
`rp.proof` bytes on the wire — NO decoding) equals
`(AttProvider.nativeReply (payloadSerializer proofBytes) x pc z.2, z.2.store)`
directly from `AttemptOutcomeTarget`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Asm2

open Aeneas Aeneas.Std ProverAspis Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall V1Close
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L.Asm

private abbrev Wire := ManySpend.AttSampler.Wire

/-- Noncomputable extractor for `Aeneas.Std.Result`: applies `f` on `ok x`, `default` otherwise. -/
def extractOk {α β : Type} (r : Aeneas.Std.Result α) (f : α → β) (default : β) : β :=
  if h : ∃ x, r = Aeneas.Std.Result.ok x then f (Classical.choose h) else default

theorem extractOk_ok {α β : Type} (x : α) (f : α → β) (default : β) :
    extractOk (Aeneas.Std.Result.ok x) f default = f x := by
  unfold extractOk
  split
  · rename_i h
    have heq : x = Classical.choose h :=
      Eq.mp Aeneas.Std.Result.ok.injEq (Classical.choose_spec h)
    exact congrArg f heq.symm
  · rename_i h
    exact False.elim (h ⟨x, rfl⟩)

/-- Convert an Aeneas `Vec U8` to model `Bytes` (`List (Fin 256)`). -/
def vecToBytes (v : alloc.vec.Vec U8) : Bytes :=
  v.val.map Asm.sourceByte

/-- Model serializer induced by the attempt target's proof-byte encoder `proofBytes`
(`publish_compact` of the model publication, independent of attempt index `k` and row `j`). -/
def payloadSerializer (proofBytes : PVSim.Causal.Publication → alloc.vec.Vec U8) :
    PVSim.Causal.Serializer8 :=
  fun p => vecToBytes (proofBytes p)

/-- Real emitted prover step for row `j : Fin m`: executes
`prover.prove_masked_retrying_from_timed_with_digest` directly on oracle `H`, persistent
nonce store `store`, and `Asm.initPublicationSecrets pc`, returning the wire reply built
directly from the emitted `rp.proof` bytes (`some (⟨x, vecToBytes rp.proof, usedKey⟩, k)`
on `.Ok`, `none` on `.Err`) and the updated persistent nonce `Store`. No decoding. -/
def emittedCallReplyAndStore {m : Nat}
    (stStore : StateOnlyMaskNonceStore Store)
    (pubOf : Fin m → aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiledOf : Fin m → aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (j : Fin m) (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store) :
    Reply Wire × Store :=
  extractOk
    (prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (Asm.callEntropy available failure))
      stStore prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (pubOf j) (compiledOf j) transport.Variant.S2 H store (Asm.initPublicationSecrets pc) ())
    (fun (res, nextStore, _, _) =>
      (match res with
       | .Ok rp =>
           let k := rp.attempts.val - 1
           some (⟨x, vecToBytes rp.proof, (publicCoins pc k).1⟩, k)
       | .Err _ => none,
       nextStore))
    (none, store)

/-- Any `.published k' p` outcome of `callCode21 s fuel k store` with `k + fuel = 8`
satisfies `k' < 8`. -/
theorem callCode21_published_lt {C D : Type} (H : Hash) (s : CallInputs21 C D) :
    ∀ (fuel k : Nat) (store : Store) (k' : Nat) (p : PVSim.Causal.Publication),
      k + fuel = 8 →
      (eval H (callCode21 s fuel k store)).2.outcome = .published k' p →
      k' < 8 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k store k' p _ h
    simp [callCode21, eval] at h
  | succ fuel ih =>
    intro k store k' p hk h
    rw [callCode_eval21] at h
    simp only [callAnswers21, attemptAnswers21] at h
    cases ho : (eval H (attemptCode21 s k store)).2.outcome with
    | published p0 =>
      simp only [ho, terminalCall21, terminalOutcome21] at h
      cases h
      omega
    | terminal why =>
      simp only [ho, terminalCall21, terminalOutcome21] at h
      cases h
    | refused reason =>
      simp only [ho, prependAttempt21] at h
      rw [← callCode_eval21] at h
      exact ih (k + 1) (eval H (attemptCode21 s k store)).2.store k' p (by omega) h

/-- Any `.published k' p` outcome of `honestCallGuarded21 s store` satisfies `k' < 8`. -/
theorem honestCallGuarded21_published_lt {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (k' : Nat) (p : PVSim.Causal.Publication)
    (h : (eval H (honestCallGuarded21 s store)).2.outcome = .published k' p) :
    k' < 8 := by
  rw [honestCallGuarded_eval21] at h
  by_cases hpre : publicPrecheck21 s = true
  · simp only [hpre, ↓reduceIte] at h
    rw [← callCode_eval21] at h
    exact callCode21_published_lt H s 8 0 store k' p rfl h
  · simp only [hpre, Bool.false_eq_true, ↓reduceIte, precheckFailure21] at h
    split at h <;> cases h

/-- Single-call alignment: under `AttemptOutcomeTarget` with proof-byte encoder `proofBytes`
(independent of `j` and `k`), `emittedCallReplyAndStore` produces the EXACT wire reply
(`AttProvider.nativeReply (payloadSerializer proofBytes)`) and EXACT next persistent nonce
store of `honestCallGuarded21`. No decoding hypothesis. -/
theorem emittedCallReplyAndStore_eq_model {C D : Type} {m : Nat}
    (s : CallInputs21 C D)
    (stStore : StateOnlyMaskNonceStore Store)
    (pubOf : Fin m → aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiledOf : Fin m → aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (platform : I1.PlatformWord64)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (proofBytes : PVSim.Causal.Publication → alloc.vec.Vec U8)
    (audit : Fin m → Nat → PVSim.Causal.Publication → prover.MaskedFixtureAudit)
    (fatal : Terminal21 → verifier.Error)
    (j : Fin m) (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store)
    (hatt : AttemptOutcomeTarget s stStore
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck s.publicCheck
      (pubOf j) (compiledOf j) available (Asm.tapeSecret wrap32 available failure)
      (fun k p => (proofBytes p, audit j k p)) fatal)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hpre : ∀ pc' : PC50, publicPrecheck21 (withCoins50 s pc') = true)
    (hfatalNotRejected : ∀ why, fatal why ≠ .Rejected)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy) :
    emittedCallReplyAndStore stStore pubOf compiledOf available failure
      j x H pc store =
    let z := eval H (honestCallGuarded21 (withCoins50 s pc) store)
    (AttProvider.nativeReply (payloadSerializer proofBytes) x pc z.2, z.2.store) := by
  obtain ⟨p', hcore⟩ := emitted_retrying_equals_model_self s stStore
    prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck (pubOf j) (compiledOf j)
    platform available failure wrap32 wrap64 row32 row64
    (fun k p => (proofBytes p, audit j k p)) fatal hatt havail hpre
    hfatalNotRejected hfatalOS hfatalZero pc H store
  unfold emittedCallReplyAndStore
  rw [hcore]
  simp only [callEncoding, extractOk_ok]
  cases ho : (eval H (honestCallGuarded21 (withCoins50 s pc) store)).2.outcome with
  | published k p =>
    have hk : k < 8 := honestCallGuarded21_published_lt H (withCoins50 s pc) store k p ho
    have hcv : (Asm.count (k + 1)).val = k + 1 := count_val platform (k + 1) (by omega)
    have hsub : (Asm.count (k + 1)).val - 1 = k := by omega
    simp only [callOutcomeCode, hsub, AttProvider.nativeReply,
      ManySpend2.AspisPublication.wire, payloadSerializer, ho]
  | exhausted =>
    simp only [callOutcomeCode, AttProvider.nativeReply, ho]
  | invalidPublic =>
    simp only [callOutcomeCode, AttProvider.nativeReply, ho]
  | invalidVariant =>
    simp only [callOutcomeCode, AttProvider.nativeReply, ho]
  | terminal why =>
    simp only [callOutcomeCode, AttProvider.nativeReply, ho]

#print axioms callCode21_published_lt
#print axioms honestCallGuarded21_published_lt
#print axioms emittedCallReplyAndStore_eq_model

end PTOP.R2L.Asm2
end
