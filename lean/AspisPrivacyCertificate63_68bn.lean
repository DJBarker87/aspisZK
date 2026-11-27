import AspisPrivacyCertificate63_68bj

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

open AspisV8R19.OracleProgramOps
open PTOP.ComposeObligations26P

/-- Successful material includes both original salt tables. -/
theorem material_trace_lower68 (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (sec : Secrets) (store : Store) (ready : Ready)
    (accepted_added : (material H enc w c sec store).outcome = .Accepted ready) :
    4*2^18 ≤ (material H enc w c sec store).trace.length := by
  unfold material at accepted_added ⊢
  dsimp only at accepted_added ⊢
  split at *
  · cases accepted_added
  · split at *
    · cases accepted_added
    · simp only [List.length_append,saltTrace_length3]
      omega

/-- Successful prelude retains those salt-table reads, including its two
entry reads. No SafeBlock or exact stream-length antecedent is required. -/
theorem prelude_trace_lower68 (st : Statement) (w : Witness) (coins : Coins) (H : Hash)
    (enc : Encoder) (available : Fin 16 → Bool) (store : Store) (ready : Ready)
    (accepted_added : (prelude st w coins H enc available store).outcome = .Accepted ready) :
    4*2^18 ≤ (prelude st w coins H enc available store).trace.length := by
  unfold prelude at accepted_added ⊢
  split at *
  · cases accepted_added
  · rename_i sec secrets_added
    dsimp only at accepted_added ⊢
    split at *
    · cases accepted_added
    · rename_i ns reserved_added
      have lower_added := material_trace_lower68 H enc w _ sec ns ready accepted_added
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega

/-- The actual accepted prefix contains both material salt tables and the
full original C1 tree. This lower bound puts its later scanner past the tape
switch without computing a stream, tree or exact least read count. -/
theorem honestPrefix_lower68 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (ready : Ready)
    (accepted_added : (preludeRun26 H s d).2.outcome = .Accepted ready) :
    6*2^18 ≤ (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum)).1.length := by
  have raw_added := accepted_added
  rw [preludeRun26,preludeCode_eval] at raw_added
  obtain ⟨raw,raw_accepted_added,_⟩ := finite_accepted26 _ ready raw_added
  have lower_added := prelude_trace_lower68 ⟨s.publicInput,d.variant⟩ d.witness d.coins H
    (eraseEncoder d.encoder) d.available d.store raw raw_accepted_added
  have read_lower_added : 4*2^18 ≤ (preludeRun26 H s d).1.length := by
    simpa only [preludeRun26,preludeCode_eval,reads,List.length_map] using lower_added
  rw [honest_prefix_factor36s]
  dsimp only
  change 6*2^18 ≤ ((preludeRun26 H s d).1 ++
    (afterPrefixResult36s H d s.publicInput s.history s.helper s.padding s.encodeC2 s.maskSum
      (preludeRun26 H s d)).1).length
  rw [prefix_accepted_reads36s H d s.publicInput s.history s.helper s.padding
    s.encodeC2 s.maskSum (preludeRun26 H s d) ready accepted_added]
  simp only [List.length_append,c1_full_count36s]
  have count_added : PModel.offset 18 (18+1)+1 = 2*2^18 := height18_count36s
  rw [count_added]
  omega

#print axioms material_trace_lower68
#print axioms prelude_trace_lower68
#print axioms honestPrefix_lower68
end PTOP.AspisPrivacyCertificate62
