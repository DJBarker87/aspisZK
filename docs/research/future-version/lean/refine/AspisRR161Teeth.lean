import AspisRR161Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round161
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

open AspisRefine
attribute [local irreducible] Round157.indexedValue Round157.indexedLog Round157.indexedEvents
  Round157.jointRun Round157.jointLog HonestSpend.explicitData

def firstInvocation (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) : Invocation SRun :=
  ⟨Round155.fixedPublic,Round158.firstHistory H,(Round158.firstTrack H).2.1,
    ([],H []) :: (Round158.secondTrack H).1 ++ (Round158.probe,H Round158.probe) ::
      (eval H (Round158.terminal input D H)).1⟩

def secondInvocation (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) : Invocation SRun :=
  ⟨Round155.fixedPublic,Round158.nextHistory H,(Round158.secondTrack H).2.1,
    (Round158.probe,H Round158.probe) :: (eval H (Round158.terminal input D H)).1⟩

abbrev firstLeaf (H : Bytes → State) := Round157.indexedLeaf (Round157.base 0) 0
  (H Round158.probe) (Round157.indexedValue (Round157.base 0) H 18 0)

theorem first_receipt (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round56.LeafRead (run H (Round158.campaign input D)) (firstInvocation input D H) 0 .C1 (firstLeaf H) := by
  have call := (Round157.tracked_source H).2.2.1
  have offset : Round56.readOffset (firstInvocation input D H) 0 = 1 := by
    simp only [Round56.readOffset,firstInvocation,List.take_zero,List.flatMap_nil,List.length_nil,
      Nat.add_zero,Round158.firstHistory,Round157.firstHistory,Round155.sampledHistory,List.length_singleton]
  have logFirst := first_indexed_log (Round157.base 0) H 18
  have global : (run H (Round158.campaign input D)).1[1]? = some (Round158.probe,H Round158.probe) := by
    rw [(Round158.actual input D H).1]
    simp only [List.cons_append,List.append_assoc,List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by
      rw [(Round157.tracked_source H).1,Round157.jointLog]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega)]
    rw [(Round157.tracked_source H).1,Round157.jointLog]
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by rw [Round157.indexed_log_length,Round155.count18]; omega)]
    exact logFirst
  refine ⟨H Round158.probe,false,false,(H Round158.probe,[]),?_,?_,?_⟩
  · change (Round158.firstTrack H).2.1.privateRun.eventAt 0 = _
    rw [call]
    change (Round157.jointRun (Round157.base 0) 18 H Round155.fixedPublic).events[0]? = _
    simp only [Round157.jointRun,Round87.extend,Round157.indexedRun]
    rw [List.getElem?_append_left (by
      rw [List.length_append,Round157.indexed_events_length,List.length_singleton]; omega),
      List.getElem?_append_left (by rw [Round157.indexed_events_length]; norm_num [Round89.cellCount])]
    exact first_indexed_event _ _ _ _
  · simp only [Round50.receivedAt,List.take_zero,List.flatMap_nil,List.foldl_nil,firstInvocation,
      Round158.firstHistory,Round157.firstHistory,Round155.sampledHistory]
    change ((put emptyTable [] (H [])) (firstLeaf H).address).getD (H Round158.probe) = (firstLeaf H).label
    have addr : (firstLeaf H).address = Round158.probe := rfl
    have ne : Round158.probe ≠ [] := by
      simp only [Round158.probe,Round157.probe,Round157.indexedAddress,Leaf.address,
        Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput,List.cons_ne_nil,not_false_eq_true]
    rw [addr,put,if_neg ne]
    rfl
  · rw [offset]
    exact global

theorem first_definer (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round56.ReuseAt (run H (Round158.campaign input D)) (Round157.base 1).instanceId Round158.probe := by
  refine ⟨0,firstInvocation input D H,0,.C1,firstLeaf H,?_,first_receipt input D H,?_,rfl,?_⟩
  · rw [(Round158.actual input D H).2.2]; rfl
  · intro eq
    have h := congrArg CommitmentId.attempt eq
    change (0:Nat) = 1 at h
    omega
  · intro i lt av hit
    have off : Round56.readOffset (firstInvocation input D H) 0 = 1 := by
      simp [Round56.readOffset,firstInvocation,Round158.firstHistory,Round157.firstHistory,Round155.sampledHistory]
    rw [off] at lt
    have zero : i = 0 := by omega
    subst i
    rw [(Round158.actual input D H).1] at hit
    have eq := Option.some.inj hit
    cases eq
    simp [Round158.probe,Round157.probe,Round157.indexedAddress,Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput]

#print axioms first_receipt
#print axioms first_definer
end AspisRR.Round161
end
