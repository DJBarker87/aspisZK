import R2LAsm2CampaignStep

/-! # R2LAsm3PerCall — Used-Key Equality and Provider-Free Per-Call Lemma

1. **Used key settled**: proves that for every attempt `k < 8`, the `mask_nonce : Array U8 32#usize`
   drawn by the emitted `PublicationSecrets::attempt_secrets` (and equal to
   `(Asm.tapeSecret wrap32 available failure pc k).mask_nonce`) equals
   `Asm.sourceState (publicCoins pc k).1`, and its `State` decoding `stateOfArray32` equals
   `(publicCoins pc k).1` — the exact key placed on the wire by `emittedCallReplyAndStore` and
   `emittedRetryReplyAndStore` and reserved in `Store`.
2. **Provider-free per-call lemma**: `emittedRetryReplyAndStore` and
   `emittedRetryReplyAndStore_eq_model` equate the wire reply and next `Store` of the emitted
   retry entry `prover.prove_masked_retrying_from_timed_with_digest` (for ANY check instance
   `chk : prover.AttemptCheck Unit` and decision `dec : PublicChallenges7 → Bool`) to the model
   call `honestCallGuarded21 (withCoins50 { s with publicCheck := dec } pc) store`, for one
   payment and every `(H, pc, store)`, naming NO provider and NO payment table.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Asm3

open Aeneas Aeneas.Std ProverAspis Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall V1Close
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L.Asm PTOP.R2L.Asm2

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## Part 1: Used-Key Equality from the Entropy Step (`tapeSecret`, `mask_nonce`) -/

/-- Decode an Aeneas `[u8; 32]` (`Array U8 32#usize`) to a 32-byte model `State`. -/
def stateOfArray32 (a : Array U8 32#usize) : State :=
  fun i => Asm.sourceByte (a.val[i.val]'(by rw [a.property]; exact i.isLt))

theorem stateOfArray32_sourceState (s : State) :
    stateOfArray32 (Asm.sourceState s) = s := by
  funext i
  apply Fin.ext
  change ((List.ofFn (fun j : Fin 32 => U8.ofNatCore (s j).val (s j).isLt))[i.val]'(by simp)).val % 256 = (s i).val
  rw [List.getElem_ofFn]
  exact Nat.mod_eq_of_lt (s i).isLt

theorem entropy_nonce_eq (nonce : State) (t : PrivateTape) (available : Fin 16 → Bool) :
    ∀ (is : List (Fin 16)) (sec : Secrets),
      entropy nonce t available is = .ok sec → sec.nonce = nonce := by
  intro is
  induction is with
  | nil =>
    intro sec h
    simp [entropy] at h
  | cons i is ih =>
    intro sec h
    simp only [entropy] at h
    split at h
    · cases h
    · split at h
      · cases h
        rfl
      · exact ih sec h

theorem getSecrets_nonce_eq (c : Coins) (available : Fin 16 → Bool) (sec : Secrets)
    (h : getSecrets c available = .ok sec) : sec.nonce = c.1 := by
  unfold getSecrets at h
  split at h
  · exact entropy_nonce_eq c.1 c.2 available (List.finRange 16) sec h
  · cases h

/-- For every attempt `k < 8`, the `mask_nonce` field of `Asm.tapeSecret` is
`Asm.sourceState (publicCoins pc k).1`. -/
theorem tapeSecret_mask_nonce
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (k : Nat) (hk : k < 8) :
    (Asm.tapeSecret wrap32 available failure pc k).mask_nonce =
      Asm.sourceState (publicCoins pc k).1 := by
  have hpc : (publicCoins pc k).1 = (coinsOf50 pc ⟨k, hk⟩).1 := by
    simp [publicCoins, Nat.mod_eq_of_lt hk]
  rw [hpc]
  unfold Asm.tapeSecret
  rw [dite_eq_left hk]
  have hdet := Asm.getSecretsDetailed_result (coinsOf50 pc ⟨k, hk⟩)
    (available ⟨k, hk⟩) (failure ⟨k, hk⟩)
  cases hd : (Asm.getSecretsDetailed (coinsOf50 pc ⟨k, hk⟩)
      (available ⟨k, hk⟩) (failure ⟨k, hk⟩)).1 with
  | ok sec =>
    rw [hd] at hdet
    simp only [Asm.eraseEntropyError] at hdet
    have hnonce : sec.nonce = (coinsOf50 pc ⟨k, hk⟩).1 :=
      getSecrets_nonce_eq (coinsOf50 pc ⟨k, hk⟩) (available ⟨k, hk⟩) sec hdet.symm
    simp only [Asm.wrappedSecrets, hnonce]
  | error err =>
    simp only [Asm.wrappedSecrets]

/-- Decoded `mask_nonce` of `Asm.tapeSecret` at attempt `k < 8` equals `(publicCoins pc k).1`. -/
theorem stateOfArray32_tapeSecret_mask_nonce
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (k : Nat) (hk : k < 8) :
    stateOfArray32 (Asm.tapeSecret wrap32 available failure pc k).mask_nonce =
      (publicCoins pc k).1 := by
  rw [tapeSecret_mask_nonce wrap32 available failure pc k hk, stateOfArray32_sourceState]

/-- On every attempt `k : Fin 8` where `getSecrets` succeeds, the `StateOnlyAttemptSecrets`
`drawn` returned by the emitted `PublicationSecrets::attempt_secrets` has
`drawn.mask_nonce = Asm.sourceState (publicCoins pc k.val).1` and
`stateOfArray32 drawn.mask_nonce = (publicCoins pc k.val).1`. -/
theorem emitted_drawn_mask_nonce_eq_publicCoins
    (platform : I1.PlatformWord64)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (pc : PC50) (k : Fin 8)
    (self : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState)
    (sec : Secrets)
    (hready : Asm.ProviderReady self pc k.val)
    (hok : getSecrets (coinsOf50 pc k) (available k) = .ok sec) :
    ∃ (drawn : StateOnlyAttemptSecrets)
      (self' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState),
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (Asm.callEntropy available failure)).attempt_secrets self (Asm.count k.val) =
        Result.ok (.Ok drawn, self') ∧
      drawn.mask_nonce = Asm.sourceState (publicCoins pc k.val).1 ∧
      stateOfArray32 drawn.mask_nonce = (publicCoins pc k.val).1 := by
  have hstep := (publication_provider_step_outcome platform available failure
    wrap32 wrap64 row32 row64).ok_step pc k self sec hready hok
  rcases hstep with ⟨self', hcall, _⟩
  exact ⟨Asm.tapeSecret wrap32 available failure pc k.val, self', hcall,
    tapeSecret_mask_nonce wrap32 available failure pc k.val k.isLt,
    stateOfArray32_tapeSecret_mask_nonce wrap32 available failure pc k.val k.isLt⟩

/-! ## Part 2: Provider-Free Per-Call Lemma (Any Check Instance `chk`, Any `dec`) -/

/-- Provider-free single-payment wire reply and next persistent nonce store for the emitted
retry entry `prover.prove_masked_retrying_from_timed_with_digest`, parameterized by check
instance `chk` (`CoreCheck` or `NonDegenerateCheck`).
On `.Ok rp` (`k = rp.attempts.val - 1 < 8`), the wire key `(publicCoins pc k).1` equals
`stateOfArray32 drawn.mask_nonce` for the nonce drawn by `PublicationSecrets::attempt_secrets`
(proved in `emitted_drawn_mask_nonce_eq_publicCoins`). -/
def emittedRetryReplyAndStore
    (stStore : StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store) :
    Reply Wire × Store :=
  extractOk
    (prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (Asm.callEntropy available failure))
      stStore chk pub compiled transport.Variant.S2 H store (Asm.initPublicationSecrets pc) ())
    (fun (res, nextStore, _, _) =>
      (match res with
       | .Ok rp =>
           let k := rp.attempts.val - 1
           some (⟨x, vecToBytes rp.proof, (publicCoins pc k).1⟩, k)
       | .Err _ => none,
       nextStore))
    (none, store)

/-- `R2LAsm2CampaignStep.emittedCallReplyAndStore` is `emittedRetryReplyAndStore`
at `CoreCheck` and `(pubOf j, compiledOf j)`. -/
theorem emittedCallReplyAndStore_eq_retry {m : Nat}
    (stStore : StateOnlyMaskNonceStore Store)
    (pubOf : Fin m → aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiledOf : Fin m → aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (j : Fin m) (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store) :
    emittedCallReplyAndStore stStore pubOf compiledOf available failure j x H pc store =
    emittedRetryReplyAndStore stStore
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (pubOf j) (compiledOf j) available failure x H pc store :=
  rfl

/-- Provider-free per-call lemma: for ONE payment (`s`, `pub`, `compiled`), any check instance
`chk` with decision function `dec`, and every `(H, pc, store)`, the wire reply and next
persistent nonce store of `emittedRetryReplyAndStore` equal those of the model call
`honestCallGuarded21 (withCoins50 { s with publicCheck := dec } pc) store`.
Names NO provider and NO payment table; usable directly by default, quick, and redirect campaigns. -/
theorem emittedRetryReplyAndStore_eq_model {C D : Type}
    (s : CallInputs21 C D)
    (stStore : StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (platform : I1.PlatformWord64)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (proofBytes : PVSim.Causal.Publication → alloc.vec.Vec U8)
    (audit : Nat → PVSim.Causal.Publication → prover.MaskedFixtureAudit)
    (fatal : Terminal21 → verifier.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store)
    (hatt : AttemptOutcomeTarget s stStore chk dec pub compiled available
      (Asm.tapeSecret wrap32 available failure) (fun k p => (proofBytes p, audit k p)) fatal)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hpre : ∀ pc' : PC50, publicPrecheck21 (withCoins50 { s with publicCheck := dec } pc') = true)
    (hfatalNotRejected : ∀ why, fatal why ≠ .Rejected)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy) :
    emittedRetryReplyAndStore stStore chk pub compiled available failure x H pc store =
    let z := eval H (honestCallGuarded21 (withCoins50 { s with publicCheck := dec } pc) store)
    (AttProvider.nativeReply (payloadSerializer proofBytes) x pc z.2, z.2.store) := by
  obtain ⟨p', hcore⟩ := emitted_retrying_equals_model s stStore chk dec pub compiled
    platform available failure wrap32 wrap64 row32 row64
    (fun k p => (proofBytes p, audit k p)) fatal hatt havail hpre
    hfatalNotRejected hfatalOS hfatalZero pc H store
  unfold emittedRetryReplyAndStore
  rw [hcore]
  simp only [callEncoding, extractOk_ok]
  cases ho : (eval H (honestCallGuarded21 (withCoins50 { s with publicCheck := dec } pc) store)).2.outcome with
  | published k p =>
    have hk : k < 8 :=
      honestCallGuarded21_published_lt H (withCoins50 { s with publicCheck := dec } pc) store k p ho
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

end PTOP.R2L.Asm3
end
