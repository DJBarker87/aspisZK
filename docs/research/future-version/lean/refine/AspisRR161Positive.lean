import AspisRR161Teeth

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
  Round157.jointRun Round157.jointLog HonestSpend.explicitData Round158.acceptedInput fixtureParsed

/-- Replay of the actually issued row program, including rejected suffixes. -/
theorem query_replay (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H Round158.probe = 0) :
    Round56.queries D (run H (Round158.campaign input D)) =
      queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix
        (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof 40))) := by
  let T := Round158.campaign input D
  let z := run H T
  let row := AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0 ⟨input.statement,[]⟩
  have forgery : z.2.1.1.forgery = input := by
    change (run H T).2.1.1.forgery = input
    rw [(Round158.actual input D H).2.1]
    simp only [Round158.outcome,if_pos gate]
  have sub : ∀ av ∈ (eval H row).1, av ∈ z.1 := by
    intro av mem
    change av ∈ (run H T).1
    rw [(Round158.actual input D H).1]
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    change av ∈ (eval H (Round158.terminal input D H)).1
    simp only [Round158.terminal,Round158.outcome,if_pos gate,AspisR33.HitMass.verifier,
      AspisR33.Decision.verifier,eval_bind]
    exact List.mem_append_left _ mem
  have replay := OracleProgramReplay.eval_oracleOf H row z.1
    (by rw [show z.1 = (eval H (erase T)).1 from congrArg Prod.fst (run_projection H T)];
        exact FS.eval_consistent H _) (by
      intro a ha
      obtain ⟨av,mem,eq⟩ := List.mem_map.mp ha
      exact List.mem_map.mpr ⟨av,sub av mem,eq⟩)
  have rows (J : Bytes → State) : (eval J row).2 =
      AspisR33.transcriptR33 (AspisR33.pr D) input.stored J input.statement input.proof 40 := by
    exact congrArg Prod.snd (AspisR33.rows_eval (AspisR33.pr D) input.stored J
      input.statement input.proof 40 0)
  have same := congrArg Prod.snd replay
  rw [rows,rows] at same
  unfold Round56.queries
  rw [forgery]
  change queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix
    (AspisR33.transcriptR33 (AspisR33.pr D) input.stored
      (OracleProgramReplay.oracleOf z.1) input.statement input.proof 40))) = _
  rw [same]

theorem input_query (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : Transport.ModelAccepts D H input) :
    ∃ q, queries (AspisOneTx.take33 (AspisR33.Run.reached40 D (.done input) H)) = some q := by
  let o : Outcome := ⟨input,[],[],0,0⟩
  have accepted : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 (.done o))).2.2 = true := by
    simpa only [AspisRR.experiment,eval_bind,eval,o,Transport.ModelAccepts] using ok
  obtain ⟨p,q,_,query,_⟩ := Round69.paths_with_query D (.done o) H accepted
  exact ⟨q,query⟩

theorem query_stored_eq (input : Input) (stored : Bytes) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) :
    queries (AspisOneTx.take33 (AspisR33.Run.reached40 D (.done {input with stored := stored}) H)) =
    queries (AspisOneTx.take33 (AspisR33.Run.reached40 D (.done input) H)) := by
  rw [AspisR33.Run.reached_take33,AspisR33.Run.reached_take33]
  rfl

theorem fixture_query (D : LiteralByteProtocol.Decoder) :
    ∃ q, Round56.queries D (run HonestCausalSchedule.H
      (Round158.campaign (fixtureInput D) D)) = some q := by
  have gate : HonestCausalSchedule.H Round158.probe = 0 := Round158.indexed_leaf_zero (Round157.base 0) 0
  rw [query_replay _ D _ gate]
  change ∃ q, queries (AspisOneTx.take33 (AspisR33.Run.reached40 D
    (.done {Round158.acceptedInput D with stored := fixtureParsed.wire}) HonestCausalSchedule.H)) = some q
  rw [query_stored_eq]
  exact input_query (Round158.acceptedInput D) D HonestCausalSchedule.H (Round158.acceptedInput_accepts D)

/-- Full semantic Reuse on an END campaign, with zero duplicate mass. The
parsed opening is not authenticated by the event definition. -/
theorem fixture_witness (D : LiteralByteProtocol.Decoder) :
    Round56.Reuse D (run HonestCausalSchedule.H (Round158.campaign (fixtureInput D) D)) := by
  let H := HonestCausalSchedule.H
  let input := fixtureInput D
  let z := run H (Round158.campaign input D)
  have gate : H Round158.probe = 0 := Round158.indexed_leaf_zero (Round157.base 0) 0
  have forgery : z.2.1.1.forgery = input := by
    rw [show z.2.1.1.forgery = (eval H (erase (Round158.campaign input D))).2.1.forgery from
      congrArg (fun r : AspisRR.Run => r.2.1.forgery) (run_projection H _)]
    exact Round158.gate_forgery input D H gate
  obtain ⟨q,query⟩ := fixture_query D
  have atCall : z.2.2.2[1]? = some (secondInvocation input D H) := by
    rw [(Round158.actual input D H).2.2]; rfl
  have call := (Round157.tracked_source H).2.2.2
  have rootZero : Round157.indexedValue (Round157.base 1) H 18 0 = 0 := Round158.indexed_zero _ _ _
  have inst : Round56.Instance (secondInvocation input D H) (Round157.base 1).instanceId .C1 0 := by
    refine ⟨Round89.cellCount 18,18,
      (Round157.indexedBuild (Round157.base 1) H 0 18 0 0).event,?_⟩
    change (Round158.secondTrack H).2.1.privateRun.eventAt _ = _
    rw [call]
    change (Round157.jointRun (Round157.base 1) 18 H Round155.fixedPublic).eventAt _ = _
    rw [Round157.joint_marker,rootZero]
  have drawn : 0 ∈ (Round47.drawn Round155.fixedPublic (Round158.nextHistory H)
      (Round158.secondTrack H).2.1).roots := by
    rw [call,← rootZero]
    exact Round157.joint_root_drawn _ H 17 _ _ (Round158.histories_agree H).2 _
  refine ⟨fixtureParsed,q,0,1,secondInvocation input D H,(Round157.base 1).instanceId,.C1,
    ⟨?_,query,by omega,atCall,?_⟩,?_,0,by omega,?_⟩
  · rw [forgery]; exact fixture_parse
  · rw [fixture_root]; exact drawn
  · rw [fixture_root]; exact inst
  · rw [fixture_leaf]
    exact first_definer input D H

#print axioms query_replay
#print axioms input_query
#print axioms query_stored_eq
#print axioms fixture_query
#print axioms fixture_witness
end AspisRR.Round161
end
