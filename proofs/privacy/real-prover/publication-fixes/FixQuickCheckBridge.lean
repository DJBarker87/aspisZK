import R2LAsm3Quick
import R2LJoinNonDegCheckBridge

/-!
# FixQuickCheckBridge — Emitted `client-quick` `NonDegenerateCheck` Identity & Campaign Observation

Compiled directly against the `pin-20261202-v2/packages/client-quick/out` emission of
`ProverAspis` (frozen Rust pin `141b8f6681f`, `release-quick` feature enabled).

Establishes:
1. `emitted_nonDegenerateCheck_accepted_eq_hand`: the actual emitted
   `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck.accepted`
   equals `PTOP.R2L.Asm3.nonDegenerateCheckAccepted` (and `PTOP.R2L.Join.emittedNonDegenerateCheckAccepted`).
2. `emitted_nonDegenerateCheck_eq_nonDegenerateCheckInst`: the emitted `AttemptCheck`
   instance `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck`
   equals `PTOP.R2L.Asm3.nonDegenerateCheckInst` (`rfl`).
3. `emitted_nonDegenerateCheck_accepted_spec`: unconditional evaluation of the actual emitted
   `NonDegenerateCheck::accepted` to `ok (b, self)` with
   `b = true ↔ challenges.kappa.c1 ≠ QM31.ZERO ∧ challenges.alpha0.c1 ≠ QM31.ZERO`.
4. `prove_for_publication_clientQuick_unfold` and `prove_for_publication_clientQuick_eq_inst`:
   the `client-quick` emitted `RealR1_client.publication.prove_for_publication` unfolds directly
   to `prover.prove_masked_retrying_from_timed_with_digest` applied to the emitted
   `NonDegenerateCheck` instance (hence to `nonDegenerateCheckInst`), followed by
   `RealR1_client.publication.finish_publication`.
5. `emittedClientQuickRetryReplyAndStore` & `emittedClientQuickCampaignObs`: campaign
   observation defined directly over the emitted `client-quick` `NonDegenerateCheck` instance,
   proved equal to `PTOP.R2L.Asm3.emittedQuickCampaignObs`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.FixQuick

open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Join
open PTOP.Satisfier PTOP.Quick
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Emitted `client-quick` `NonDegenerateCheck` Equals `nonDegenerateCheckInst` -/

/-- The actual emitted `client-quick` `NonDegenerateCheck::accepted` is definitionally equal
to the hand-transcribed `PTOP.R2L.Asm3.nonDegenerateCheckAccepted`. -/
theorem emitted_nonDegenerateCheck_accepted_eq_hand
    (self : prover.NonDegenerateCheck)
    (challenges : aspis_z4b_probe.probe.z9.z9b.z9c.z9d.z9e.R1PublicChallenges) :
    prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck.accepted self challenges =
      PTOP.R2L.Asm3.nonDegenerateCheckAccepted self challenges :=
  rfl

/-- The actual emitted `client-quick` `NonDegenerateCheck::accepted` is definitionally equal
to `PTOP.R2L.Join.emittedNonDegenerateCheckAccepted`. -/
theorem emitted_nonDegenerateCheck_accepted_eq_join
    (self : prover.NonDegenerateCheck)
    (challenges : aspis_z4b_probe.probe.z9.z9b.z9c.z9d.z9e.R1PublicChallenges) :
    prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck.accepted self challenges =
      PTOP.R2L.Join.emittedNonDegenerateCheckAccepted self challenges :=
  rfl

/-- The actual emitted `client-quick` `AttemptCheck` instance equals
`PTOP.R2L.Asm3.nonDegenerateCheckInst`. -/
theorem emitted_nonDegenerateCheck_eq_nonDegenerateCheckInst :
    prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck =
      PTOP.R2L.Asm3.nonDegenerateCheckInst :=
  rfl

/-- Unconditional value characterization of the actual emitted `client-quick`
`NonDegenerateCheck::accepted` (closing `R2LJoinNonDegCheckBridge` against the real emitted
constant from `packages/client-quick/out`). -/
theorem emitted_nonDegenerateCheck_accepted_spec
    (self : prover.NonDegenerateCheck)
    (challenges : aspis_z4b_probe.probe.z9.z9b.z9c.z9d.z9e.R1PublicChallenges) :
    ∃ b,
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck.accepted
        self challenges = ok (b, self) ∧
      (b = true ↔
        challenges.kappa.c1 ≠ aspis_core.field.QM31.ZERO ∧
        challenges.alpha0.c1 ≠ aspis_core.field.QM31.ZERO) :=
  PTOP.R2L.Join.emittedNonDegenerateCheckAccepted_eq self challenges

/-! ## 2. Emitted `client-quick` Core Retry and `prove_for_publication` -/

/-- The core retry entry `prover.prove_masked_retrying_from_timed_with_digest` applied to the
emitted `client-quick` `NonDegenerateCheck` instance equals the core retry entry applied to
`PTOP.R2L.Asm3.nonDegenerateCheckInst`. -/
theorem emitted_retrying_clientQuick_eq_inst {H P S : Type}
    (dig : aspis_core.digest.Digest32 H)
    (prov : prover.AttemptSecretsProvider P)
    (stStore : StateOnlyMaskNonceStore S)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (h : H) (store : S) (p : P) (c : Unit) :
    prover.prove_masked_retrying_from_timed_with_digest dig prov stStore
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled variant h store p c =
    prover.prove_masked_retrying_from_timed_with_digest dig prov stStore
      PTOP.R2L.Asm3.nonDegenerateCheckInst
      pub compiled variant h store p c :=
  rfl

/-- Exact unfolding of the `client-quick` emitted `RealR1_client.publication.prove_for_publication`:
it runs `prover.prove_masked_retrying_from_timed_with_digest` with the emitted
`NonDegenerateCheck` instance (and `HostSha256`, `PublicationSecrets`, `Variant.S2`), then
applies `RealR1_client.publication.finish_publication` on `.Ok`. -/
theorem prove_for_publication_clientQuick_unfold {S E : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (ent : EntropySource E)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (entropy : E) (keys : Array (Array U8 32#usize) 8#usize) :
    RealR1_client.publication.prove_for_publication stStore ent pub compiled store entropy keys =
      (do
        let (result, store1, provider, _) ←
          prover.prove_masked_retrying_from_timed_with_digest
            prover.HostSha256.Insts.Aspis_coreDigestDigest32
            (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
              ent)
            stStore
            prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
            pub compiled transport.Variant.S2 () store
            { keys, entered := 0#usize, entropy } ()
        match result with
        | .Ok result1 =>
          let publication ←
            RealR1_client.publication.finish_publication pub compiled result1 provider.entered
          ok ((publication, provider.entropy, provider.entered), store1)
        | .Err error =>
          ok ((.Err (.Prover error), provider.entropy, provider.entered), store1)) :=
  rfl

/-- Corollary: `client-quick`'s `RealR1_client.publication.prove_for_publication` equals the same
wrapper calling the core retry entry with `PTOP.R2L.Asm3.nonDegenerateCheckInst`. -/
theorem prove_for_publication_clientQuick_eq_inst {S E : Type}
    (stStore : StateOnlyMaskNonceStore S)
    (ent : EntropySource E)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (entropy : E) (keys : Array (Array U8 32#usize) 8#usize) :
    RealR1_client.publication.prove_for_publication stStore ent pub compiled store entropy keys =
      (do
        let (result, store1, provider, _) ←
          prover.prove_masked_retrying_from_timed_with_digest
            prover.HostSha256.Insts.Aspis_coreDigestDigest32
            (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
              ent)
            stStore
            PTOP.R2L.Asm3.nonDegenerateCheckInst
            pub compiled transport.Variant.S2 () store
            { keys, entered := 0#usize, entropy } ()
        match result with
        | .Ok result1 =>
          let publication ←
            RealR1_client.publication.finish_publication pub compiled result1 provider.entered
          ok ((publication, provider.entropy, provider.entered), store1)
        | .Err error =>
          ok ((.Err (.Prover error), provider.entropy, provider.entered), store1)) :=
  rfl

/-! ## 3. Campaign Observation Directly Over Emitted `client-quick` `NonDegenerateCheck` -/

/-- Per-call wire reply and next nonce store running the `client-quick` emitted
`prover.prove_masked_retrying_from_timed_with_digest` directly with the emitted
`prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck`. -/
def emittedClientQuickRetryReplyAndStore
    (stStore : StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store) :
    Reply Wire × Store :=
  emittedRetryReplyAndStore stStore
    prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
    pub compiled available failure x H pc store

/-- Top-level campaign observation running the `client-quick` emitted core retry entry
`prover.prove_masked_retrying_from_timed_with_digest` directly with the emitted
`prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck`. -/
def emittedClientQuickCampaignObs
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (st0 : WalletStore)
    (stStore : StateOnlyMaskNonceStore Store)
    (A : Nat → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) :=
  let rows := compiledRows (anyTable U')
  campaignLoopGen
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun _ _ _ x H sc store =>
      let idx := Multi.lookup rows fallback x
      emittedClientQuickRetryReplyAndStore stStore
        (compiledPubOf U' idx) (compiledOfTable U' idx)
        (fun k : Fin 8 => A k.val) failure x H sc.realCoins store)
    env d C () st0.nonces 0 0 0

/-- `emittedClientQuickCampaignObs` (calling emitted `client-quick` `NonDegenerateCheck`) is
definitionally equal to `PTOP.R2L.Asm3.emittedQuickCampaignObs`. -/
theorem emittedClientQuickCampaignObs_eq_emittedQuickCampaignObs
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (st0 : WalletStore)
    (stStore : StateOnlyMaskNonceStore Store)
    (A : Nat → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    emittedClientQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d =
      emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d :=
  rfl

#print axioms emitted_nonDegenerateCheck_eq_nonDegenerateCheckInst
#print axioms emitted_nonDegenerateCheck_accepted_spec
#print axioms prove_for_publication_clientQuick_unfold
#print axioms emittedClientQuickCampaignObs_eq_emittedQuickCampaignObs

end PTOP.R2L.FixQuick
end
