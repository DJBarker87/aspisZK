import AspisHonestRestoredMatching

/-! The actual byte-derived source-input reader succeeds on the constructed
run. No terminal equations or acceptance are supplied as input premises. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestInputAssembly
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortStoredDecisionDraftC4
open HonestCausalSchedule HonestCausalTranscript HonestStoredOpening HonestRestoredOpening
attribute [local instance] Classical.propDecidable

/-- Symbolic forward direction of the unchanged data-choice reader. -/
theorem input_of_fields (parsed : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (data : MatchingSupport.Data AspisWideTower.WideExact)
    (fields : ∃ i, D0InstanceAdmission.Fields tr i)
    (read : LiteralMatchingData.read (typedRows parsed q tr) = some data) :
    ∃ i, input parsed q tr = some i ∧ i.data = data ∧ D0InstanceAdmission.Fields tr i := by
  refine ⟨OraclePortDataChoiceDraft.withData (Classical.choose fields) data,?_,rfl,?_⟩
  · rw [input, dite_eq_left fields, read]
    rfl
  · exact Classical.choose_spec fields

/-- The public/late field predicate is assembled from syntax observations. -/
theorem fields_of_entries (tr : RawCutTranscriptRun.ErasedPrefix)
    (decoded : R0P.Public SemanticPublicWire.M31)
    (data : MatchingSupport.Data AspisWideTower.WideExact)
    (b31 b32 : SelectedTranscriptParams.Message) (queryBytes : List Nat)
    (state31 state32 : State) (rho : AspisWideTower.WideExact)
    (hp : SemanticPublicWire.parsePublic tr.statement.pubBytes = some decoded)
    (h31 : tr.rounds[31]? = some (.payload b31,(.queries (.ok queryBytes),state31)))
    (h32 : tr.rounds[32]? = some (.payload b32,(.ordinary rho,state32))) :
    D0InstanceAdmission.Fields tr ⟨decoded,data,.payload b31,queryBytes,state31,.payload b32,rho,state32⟩ := by
  refine ⟨hp,h31,h32,?_,?_⟩ <;> simp [LiteralTranscript.valid]

/-- Keep the query continuation symbolic while assembling the field witness. -/
theorem fields_query (tr : RawCutTranscriptRun.ErasedPrefix)
    (decoded : R0P.Public SemanticPublicWire.M31)
    (data : MatchingSupport.Data AspisWideTower.WideExact)
    (b31 b32 : SelectedTranscriptParams.Message) (queryBytes : List Nat)
    (c31 : LiteralTranscript.Challenge) (state32 : State) (rho : AspisWideTower.WideExact)
    (hp : SemanticPublicWire.parsePublic tr.statement.pubBytes = some decoded)
    (h31 : tr.rounds[31]? = some (.payload b31,c31))
    (hq : c31.1 = .queries (.ok queryBytes))
    (h32 : tr.rounds[32]? = some (.payload b32,(.ordinary rho,state32))) :
    ∃ i, D0InstanceAdmission.Fields tr i := by
  have hc : c31 = (.queries (.ok queryBytes),c31.2) := Prod.ext hq rfl
  refine ⟨⟨decoded,data,.payload b31,queryBytes,c31.2,.payload b32,rho,state32⟩,?_⟩
  apply fields_of_entries tr decoded data b31 b32 queryBytes c31.2 state32 rho hp
  · rw [← hc]; exact h31
  · exact h32

/-- Statement projection with a symbolic row count, avoiding run reduction. -/
theorem statement (pr : AspisR33.ProtocolR33) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    (AspisOneTx.take33 (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 pr stored H pub pf n))).statement = pub := by
  simp only [AspisOneTx.take33, LiteralTranscript.erasePrefix, AspisR33.transcript_statement]

#print axioms statement
#print axioms fields_query
#print axioms fields_of_entries
#print axioms input_of_fields
end AspisRefine.HonestInputAssembly
