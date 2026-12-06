import AspisPrivacyCertificate63_68c

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Source-entry secret operands are deterministic at a fixed attempt,
independently of the proof of reachability and threaded reservation store. -/
theorem source_entry_secrets68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (a b : SourceEntry36s H s store)
    (attempt_equal_added : a.attempt = b.attempt) : a.entry.sec = b.entry.sec := by
  have ha_added : getSecrets (s.data a.attempt).coins (s.data a.attempt).available = .ok a.entry.sec := a.entry.secrets
  have hb_added : getSecrets (s.data b.attempt).coins (s.data b.attempt).available = .ok b.entry.sec := b.entry.secrets
  have entropy_equal_added := congrArg (fun k => getSecrets (s.data k).coins (s.data k).available) attempt_equal_added
  rw [ha_added,hb_added] at entropy_equal_added
  exact Except.ok.inj entropy_equal_added

theorem source_entry_context68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (a b : SourceEntry36s H s store)
    (attempt_equal_added : a.attempt = b.attempt) :
    entryContext35 H (sourceEntryData36s H s store a) s.publicInput a.entry =
      entryContext35 H (sourceEntryData36s H s store b) s.publicInput b.entry := by
  have sec_added := source_entry_secrets68 H s store a b attempt_equal_added
  simp only [entryContext35,sourceEntryData36s,attemptData7,backbone21,sec_added]

/-- Native simulator rereads have the exact within-run earliest producer,
without any Good or freshness restriction. -/
theorem sim_reread_producer68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (a : Bytes) (b : State)
    (member_added : (a,b) ∈ (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1) :
    firstAnswer68 a (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 = some b := by
  have log_added := sim_source_log65 s0 store publish0 (sharedHash62 s0 store x) u
  rw [sharedHash_anchor64 s0 store x] at log_added
  rw [log_added] at member_added ⊢
  exact eval_reread_producer68 _ _ a b member_added

#print axioms source_entry_secrets68
#print axioms source_entry_context68
#print axioms sim_reread_producer68
end PTOP.AspisPrivacyCertificate62
