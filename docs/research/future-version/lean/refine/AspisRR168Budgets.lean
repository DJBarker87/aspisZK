import AspisRR168Inventory
import AspisRR163Owner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168.Fixed
open Round163 (counter trace_owner_bound)
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] campaign sample inputs readAll callCode

abbrev Q : Nat := 2*Round89.cellCount 18+1264+2*L
abbrev Q_S : Nat := 2*(L+1)

theorem numerical_Q : Q = 1574126 := by rw [Q,Round155.count18]; rfl

theorem sampleLog_length (seedTape : Nat → State) (H : Bytes → State) (a : Nat) : ((sampleLog seedTape) H a).length = L+1 := by
  simpa only [(sample_eval seedTape),(sampleLog seedTape)] using (sample_length seedTape) H a

theorem budget (seedTape : Nat → State) (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase ((campaign seedTape) input D))).1 ≤ Q := by
  have cap0 := ((call_provider seedTape).2 0 Round155.fixedPublic ((firstHistory seedTape) H) H).2.2
  have cap1 := ((call_provider seedTape).2 0 Round155.fixedPublic ((nextHistory seedTape) H) H).2.2
  rw [complete_agrees H _ ((histories_agree seedTape) H).1] at cap0
  rw [complete_agrees H _ ((histories_agree seedTape) H).2] at cap1
  have verifier := AspisR33.verifier_issued D (outcome input ((secondTrack seedTape) H).2.1 (H probe)).forgery.stored H
    (outcome input ((secondTrack seedTape) H).2.1 (H probe)).forgery.statement (outcome input ((secondTrack seedTape) H).2.1 (H probe)).forgery.proof
  change (eval H ((terminal seedTape) input D H)).1.length ≤ 1111 at verifier
  apply (VerifierCallBudget.firstReads_le_length _ _).trans
  rw [← run_projection,((actual seedTape) input D H).1]
  simp only [(firstTrack seedTape),(secondTrack seedTape),track_eval,List.length_append,List.length_cons,(sampleLog_length seedTape)]
  simp only [(firstHistory seedTape),(nextHistory seedTape)] at cap0 cap1 ⊢
  dsimp only [Q]
  omega

theorem samplerTotal (seedTape : Nat → State) (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H ((campaign seedTape) input D) = Q_S := by
  rw [(shape seedTape)]
  unfold Round75.samplerReads
  simp only [Round155.sampler_count,(sampled_eval seedTape),
    show VisitTrace.Origin.sampler = .sampler from rfl,ite_true,
    show VisitTrace.Origin.simulator ≠ .sampler from by decide,ite_false,
    Round72.cuts,List.filter_cons,
    show VisitTrace.Origin.adversary ≠ .sampler from by decide,
    decide_false,Bool.false_eq_true,ite_false,Round155.finish_sampler,
    List.length_nil,Nat.zero_add,Nat.add_zero,(sampleLog_length seedTape)]
  rfl

theorem actual_structured (seedTape : Nat → State) (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (v : Invocation SRun) (mem : v ∈ (run H ((campaign seedTape) input D)).2.2.2) :
    Round68.RunSavesStructured v.call.privateRun := by
  rw [((actual seedTape) input D H).2.2] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have old := (call_classified seedTape).1.1.2 0 Round155.fixedPublic ((firstHistory seedTape) H) H
    rw [complete_agrees H _ ((histories_agree seedTape) H).1] at old
    simpa only [(firstTrack seedTape),track_eval] using old
  · have old := (call_classified seedTape).1.1.2 0 Round155.fixedPublic ((nextHistory seedTape) H) H
    rw [complete_agrees H _ ((histories_agree seedTape) H).2] at old
    simpa only [(secondTrack seedTape),track_eval] using old

theorem ownerBound (seedTape : Nat → State) (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H ((campaign seedTape) input D) [] [])[j]? = some f)
    (_selected : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ 1 := by
  exact trace_owner_bound H ((campaign seedTape) input D) ((honest seedTape) input D H).2
    ((actual_structured seedTape) input D H) f (List.mem_of_getElem? hit) s.owner.2.1

/-- The new hash (budget seedTape) is attained on every oracle, including cache hits. -/
theorem hashBudget (seedTape : Nat → State) (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    1 ≤ (eval H (erase ((campaign seedTape) input D))).2.1.hashCalls ∧
    (eval H (erase ((campaign seedTape) input D))).2.1.hashCalls ≤ 1 := by
  rw [(hash_calls seedTape)]
  exact ⟨le_refl _,le_refl _⟩

#print axioms numerical_Q
#print axioms sampleLog_length
#print axioms budget
#print axioms samplerTotal
#print axioms actual_structured
#print axioms ownerBound
#print axioms hashBudget
end AspisRR.Round168.Fixed
end
