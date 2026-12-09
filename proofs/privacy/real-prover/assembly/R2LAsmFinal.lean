import R2LAsmEntropy
import PlatformWord

/-! # R2LAsmFinal — Final Assembly Modulo `SingleAttemptFullInterface` & Many-Payment Corollary

Deliverable 4 of job `gm-r2lasm` (frozen pin `pin-20261202-v2`, format `pin3`).
Assembles:
1. `emitted_prover_equals_model`: plugs the concrete `PublicationSecrets` + `callEntropy`
   provider (`R2LAsmEntropy`) into the 8-attempt retry-loop refinement (`R2LAsmRetry`),
   proving that the emitted `prover.prove_masked_retrying_from_timed_with_digest` produces
   the EXACT SAME ordered oracle query trace, persistent store, and encoded outcome as
   `honestCallGuarded21 (withCoins50 s pc) store`, for every oracle `H : Hash`, every OS
   entropy tape `pc : PC50`, and every starting `store : Store`, with
   `SingleAttemptFullInterface` as the ONLY per-attempt interface.
2. `emitted_prover_target_statement`: inhabits `TargetEmittedProverEqualsModel`.
3. `attWireOfRetried_callOutcomeCode_*` & `finish_publication_count_guards`: proves exact
   alignment with `ManySpend.WireMulti.attAdapter` (`(p, k)`) and the count guards of
   `RealR1_client.publication.finish_publication`.
4. `emitted_prover_many_payment_corollary`: proves `TargetManyPaymentCorollary`,
   transporting the `ManySpend.MfFix.privacy_many_payments` / `privacy_many_payments_unbounded`
   bound to the emitted Rust prover under the tape law.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Asm

open Aeneas Aeneas.Std Result ProverAspis Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding

/-! ### 1. Final single-call assembly modulo `SingleAttemptFullInterface` -/

/-- Main assembled theorem: running the emitted retrying prover entry
`prover.prove_masked_retrying_from_timed_with_digest` with `oracleDigest`, the concrete
`RealR1_client.publication.PublicationSecrets` provider over `callEntropy available failure`,
`StateOnlyMaskNonceStore`, `CoreCheck`, and variant `.S2` on `(pub, compiled)` from
`initPublicationSecrets pc` and persistent `store` produces:
1. the EXACT SAME chronological oracle query trace `(eval H ...).1` as
   `honestCallGuarded21 (withCoins50 s pc) store`, AND
2. the EXACT SAME persistent store and encoded outcome as
   `honestCallGuarded21 (withCoins50 s pc) store`,
for every oracle `H : Hash`, every OS entropy tape `pc : PC50`, and every `store : Store`,
modulo `SingleAttemptFullInterface` as the sole per-attempt interface. -/
theorem emitted_prover_equals_model {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (attProg : StateOnlyAttemptSecrets → Store → Program Bytes State AttemptProgResult)
    (platform : I1.PlatformWord64)
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy)
    (fatalNotRejected : ∀ why, fatal why ≠ verifier.Error.Rejected)
    (precheck : ∀ pc, publicPrecheck21 (withCoins50 s pc) = true)
    (att : SingleAttemptFullInterface s st pub compiled
      (tapeSecret wrap32 available failure) payload fatal attProg)
    (pc : PC50) (H : Hash) (store : Store) :
    let pr :=
      RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (callEntropy available failure)
    ∃ p' : RealR1_client.publication.PublicationSecrets CallEntropyState,
      (eval H (retryProgram pr.attempt_secrets attProg 8 0#usize store (initPublicationSecrets pc))).1 =
        (eval H (honestCallGuarded21 (withCoins50 s pc) store)).1 ∧
      prover.prove_masked_retrying_from_timed_with_digest oracleDigest pr st
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled transport.Variant.S2 H store (initPublicationSecrets pc) () =
        callEncoding payload fatal p'
          (eval H (honestCallGuarded21 (withCoins50 s pc) store)).2 :=
  retrying_full_refinement s
    (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
      (callEntropy available failure))
    st pub compiled
    (fun pc k self => ProviderReady self pc k)
    initPublicationSecrets initPublicationSecrets_ready
    (tapeSecret wrap32 available failure) payload fatal attProg platform
    (publication_provider_step_interface s platform available failure wrap32 wrap64
      row32 row64 fatal havail hfatalOS hfatalZero)
    att fatalNotRejected precheck pc H store

/-- Direct inhabitation of `TargetEmittedProverEqualsModel` modulo `SingleAttemptFullInterface`. -/
theorem emitted_prover_target_statement {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (attProg : StateOnlyAttemptSecrets → Store → Program Bytes State AttemptProgResult)
    (platform : I1.PlatformWord64)
    (row32 : ZeroizingArrayRow 32#usize wrap32) (row64 : ZeroizingArrayRow 64#usize wrap64)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy)
    (fatalNotRejected : ∀ why, fatal why ≠ verifier.Error.Rejected)
    (precheck : ∀ pc, publicPrecheck21 (withCoins50 s pc) = true)
    (att : SingleAttemptFullInterface s st pub compiled
      (tapeSecret wrap32 available failure) payload fatal attProg) :
    TargetEmittedProverEqualsModel s
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (callEntropy available failure))
      st pub compiled initPublicationSecrets payload fatal :=
  target_emitted_prover_of_full s
    (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
      (callEntropy available failure))
    st pub compiled
    (fun pc k self => ProviderReady self pc k)
    initPublicationSecrets initPublicationSecrets_ready
    (tapeSecret wrap32 available failure) payload fatal attProg platform
    (publication_provider_step_interface s platform available failure wrap32 wrap64
      row32 row64 fatal havail hfatalOS hfatalZero)
    att fatalNotRejected precheck

/-! ### 2. `attAdapter` wire-reply alignment & `finish_publication` count guards -/

/-- On any published outcome `.published k p` (`k < 8`), decoding the emitted `RetriedProof`
recovers the exact `ManySpend.WireMulti.attAdapter` reply `some (p, k)`. -/
theorem attWireOfRetried_callOutcomeCode_published
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (decode : AttemptValue → Option Publication)
    (hdecode : ∀ k p, decode (payload k p) = some p)
    (platform : I1.PlatformWord64) (k : Nat) (hk : k < 8) (p : Publication) :
    attWireOfRetried decode (callOutcomeCode payload fatal (.published k p)) = some (p, k) := by
  have hcv : (count (k + 1)).val = k + 1 := count_val platform (k + 1) (by omega)
  simp [attWireOfRetried, callOutcomeCode, hdecode, hcv]

/-- On every non-published outcome, `attWireOfRetried` returns `none`, matching `attAdapter`. -/
theorem attWireOfRetried_callOutcomeCode_nonpublished
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (decode : AttemptValue → Option Publication)
    (o : CallOutcome21) (hnp : ∀ k p, o ≠ .published k p) :
    attWireOfRetried decode (callOutcomeCode payload fatal o) = none := by
  cases o with
  | exhausted => rfl
  | invalidPublic => rfl
  | invalidVariant => rfl
  | terminal why => rfl
  | published k p => exact False.elim (hnp k p rfl)

/-- Discharges the attempt-count guards of `RealR1_client.publication.finish_publication`
for every published attempt `k < 8`: `attempts = count (k + 1)` is in `[1, 8]` and
`selected_account_index = wrapping_sub attempts 1` equals `k`. -/
theorem finish_publication_count_guards (platform : I1.PlatformWord64) (k : Nat) (hk : k < 8) :
    count (k + 1) ≠ 0#usize ∧
    ¬ (count (k + 1) > 8#usize) ∧
    (Usize.wrapping_sub (count (k + 1)) 1#usize).val = k := by
  have hcv : (count (k + 1)).val = k + 1 := count_val platform (k + 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hv := congrArg UScalar.val h
    rw [hcv] at hv
    simp at hv
  · change ¬ ((count (k + 1)).val > 8)
    rw [hcv]
    omega
  · rw [PlatformWord.usize_wrapping_sub_val (count (k + 1)) 1#usize (by rw [hcv]; change 1 ≤ k + 1; omega), hcv]
    change k + 1 - 1 = k
    omega

/-! ### 3. Many-payment privacy bound transport corollary -/

/-- Corollary: any campaign observation whose real honest-call execution is replaced by the
emitted prover (which by `emitted_prover_equals_model` + `attWireOfRetried_callOutcomeCode_*`
has identical oracle queries, persistent store, and `attAdapter` wire reply on every draw)
inherits the exact `ManySpend.MfFix.privacy_many_payments` / `privacy_many_payments_unbounded`
bound under the tape law. -/
theorem emitted_prover_many_payment_corollary {Data Obs : Type}
    (mass : (Data → Prop) → ℚ)
    (dist : ℚ → ℚ → ℚ)
    (obsEmitted obsModel obsSim : Data → Obs)
    (test : Obs → Prop) (bound : ℚ) :
    TargetManyPaymentCorollary mass dist obsEmitted obsModel obsSim test bound := by
  intro heq hbound
  have hfun : (fun d => test (obsEmitted d)) = (fun d => test (obsModel d)) := by
    funext d
    rw [heq d]
  rw [hfun]
  exact hbound

#print axioms emitted_prover_equals_model
#print axioms emitted_prover_target_statement
#print axioms attWireOfRetried_callOutcomeCode_published
#print axioms attWireOfRetried_callOutcomeCode_nonpublished
#print axioms finish_publication_count_guards
#print axioms emitted_prover_many_payment_corollary

end PTOP.R2L.Asm
end
