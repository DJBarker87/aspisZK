import R2LEffectsIndexedEvents
import R2LEffectsIndexedRetry
import R2LEffectsCallerKeys
import R2LEffectsOracle

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy RealR1_client.publication
open AspisV8R19.SourceDuplexStep PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
set_option autoImplicit false

/-- The statement hash under the explicit oracle interpretation is the oracle
answer at the actual emitted singleton-slice public-byte address. -/
theorem interpreted_statement_digest
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (oracle : Hash) (statement : Array U8 32#usize) :
    SourceStatementDigest oracleDigest pub oracle statement ↔
      ∃ bytes, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub = ok (.Ok bytes) ∧
        statement = sourceState (oracle (digestAddress
          (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes])))) := by
  constructor
  · rintro ⟨bytes,publicEq,digestEq⟩
    exact ⟨bytes,publicEq,(Result.ok_injective digestEq).symm⟩
  · rintro ⟨bytes,publicEq,rfl⟩
    exact ⟨bytes,publicEq,rfl⟩

/-- A ledger record under the explicit interpretation binds both its nonce coin
coordinate and its source public-byte oracle address. This is a statement about
reached reservations, not a claim that the complete oracle trace is attached. -/
def OracleReservationEvent {F Err Kind : Type}
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (pc : PC50) (oracle : Hash) (pair : Nat × LedgerModelEvent F Err Kind) : Prop :=
  ∃ k : Fin 8, k.val = pair.1 ∧ pair.2.nonce = sourceState (pc (k,.nonce)) ∧
    ∃ bytes, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub = ok (.Ok bytes) ∧
      pair.2.digest = sourceState (oracle (digestAddress
        (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes]))))

/-- Specialize the complete indexed run to actual PC50 caller keys and an oracle
table; no distribution, fresh-address or successful-reservation law is used. -/
theorem indexed_oracle_events {F File Err Kind : Type}
    (fs : NonceLedgerFs F File Err Kind)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (pc : PC50) (oracle : Hash) {index stop : Nat}
    {initial final : LedgerModelState F Err Kind}
    (run : IndexedLedgerRun fs oracleDigest pub oracle (sourceCallerKeys pc) index initial stop final)
    (bound : stop ≤ 8) :
    ∃ events : List (Nat × LedgerModelEvent F Err Kind),
      final.history = initial.history ++ events.map Prod.snd ∧
      events.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ pair ∈ events, index ≤ pair.1 ∧ pair.1 < stop ∧ OracleReservationEvent pub pc oracle pair := by
  obtain ⟨events,hist,ordered,members⟩ := indexed_run_events fs oracleDigest pub oracle
    (sourceCallerKeys pc) run
  refine ⟨events,hist,ordered,?_⟩
  intro pair member
  obtain ⟨lo,hi,ki,kiEq,keyEq,digestEq⟩ := members pair member
  have kiBound : ki.val < 8 := by omega
  have indexed := source_caller_keys_index pc ki kiBound
  rw [keyEq] at indexed
  have nonceEq := Result.ok_injective indexed
  refine ⟨lo,hi,⟨ki.val,kiBound⟩,kiEq,?_,?_⟩
  · simpa only [coinsOf50] using nonceEq
  · exact (interpreted_statement_digest pub oracle pair.2.digest).mp digestEq

/-- Entire emitted generic core, with real publication provider and arbitrary
entropy, exposes ordered source reservation coordinates under the explicit
oracle interpretation. All terminal/error branches remain in the source call. -/
theorem oracle_core_reservations {F File Err Kind C Ent : Type}
    (fs : NonceLedgerFs F File Err Kind) (checkInst : prover.AttemptCheck C)
    (entropySource : EntropySource Ent)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant)
    (platform : I1.PlatformWord64) (initial : LedgerModelState F Err Kind)
    (entropy : Ent) (check : C) (pc : PC50) (oracle : Hash) :
    EffectReturns (fun out => out.2.2.1.entered.val ≤ 8 ∧ ∃ events : List (Nat × LedgerModelEvent F Err Kind),
      out.2.1.history = initial.history ++ events.map Prod.snd ∧
      events.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ pair ∈ events, pair.1 < out.2.2.1.entered.val ∧ OracleReservationEvent pub pc oracle pair)
      (prover.prove_masked_retrying_from_timed_with_digest oracleDigest
        (PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider entropySource)
        (ledgerModelStore fs) checkInst pub compiled variant oracle initial
        { keys := sourceCallerKeys pc, entered := 0#usize, entropy := entropy } check) := by
  intro out returned
  obtain ⟨_,run⟩ := core_indexed_history fs oracleDigest checkInst entropySource pub compiled variant
    oracle platform initial { keys := sourceCallerKeys pc, entered := 0#usize, entropy := entropy }
    check rfl out returned
  obtain ⟨bound,_⟩ := core_history_counted fs oracleDigest checkInst
    (PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider entropySource)
    (fun p => p.entered.val) (publication_provider_entered entropySource platform)
    pub compiled variant oracle platform initial
    { keys := sourceCallerKeys pc, entered := 0#usize, entropy := entropy } check rfl out returned
  obtain ⟨events,hist,ordered,members⟩ := indexed_oracle_events fs pub pc oracle run bound
  exact ⟨bound,events,hist,ordered,fun pair member => (members pair member).2⟩

end PTOP.R2L
end
