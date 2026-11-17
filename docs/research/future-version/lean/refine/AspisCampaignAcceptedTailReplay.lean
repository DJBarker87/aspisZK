import AspisCampaignFinalCheckReplay
import AspisDigRelationInputs
import AspisDigPreparedAlignment
import AspisAcceptanceJoin

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local irreducible] AspisR33.transcriptR33

/-- Merkle replay uses reads already in the model run; model arithmetic
acceptance is not needed to retain those reads. -/
theorem context_merkle_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (image : Stage2.InputImage pub proof input)
    (H : Oracle) (mpub : Semantic.ModelPublic) (parsed : Parsed)
    (p : verifier.Prepared) (g : Join.G) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i)
    (guard : OraclePortAdmission.Guard (AspisOneTx.take33 (Messages.transcript D
      (AspisRows40.Protocol.protocol D).extract mpub (codecModelBytes proof) parsed H 40)))
    (merkle : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true) :
    Parser.joinMerkle (dig (replayOracle (SourceObservations.modelRun D input H).1)) pub proof () .NONE p = .ok (.Ok ()) := by
  let J := replayOracle (SourceObservations.modelRun D input H).1
  let X := (AspisRows40.Protocol.protocol D).extract
  have he : eval J (AspisOneTx.verifyMergedAll parsed q) = eval H (AspisOneTx.verifyMergedAll parsed q) := by
    apply PinnedProgramAgreement.eval_of_trace_agreement
    intro pair hp
    have covered := context_merkle_reads_model D pub proof input image H mpub parsed p g q i ctx guard pair.1
      (List.mem_map.mpr ⟨pair,hp,rfl⟩)
    obtain ⟨cell,hcell,eq⟩ := List.mem_map.mp covered
    exact model_recorded_answer D input H pair.1 ⟨cell.2,by rw [← eq]; exact hcell⟩
  obtain ⟨wire,length⟩ := Merkle.context_wire_length D X pub proof H mpub parsed p g q i ctx
  obtain ⟨hr0,hr1⟩ := Merkle.context_model_roots ContractNe D X pub proof H mpub parsed p g q i ctx
  have hq := Merkle.queriesOf_decode p.queries q (Messages.DigFact_queryIdentity ContractNe ContractMap D X pub proof H mpub parsed p g q i ctx)
  have source := (Merkle.merged_merkle_verifyMergedAll ContractAny J proof parsed p q wire hq hr0 hr1).mpr
    (by rw [he]; exact merkle)
  rw [Merkle.joinMerkle_folded_root pub proof J parsed p wire (by omega),source]
  simp only [bind_ok]

/-- Accepted source tail replay. The two field identities used for row 33
are derived from the reached arithmetic and off-collision payload consistency. -/
theorem context_accepted_tail_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (image : Stage2.InputImage pub proof input)
    (H : Oracle) (mpub : Semantic.ModelPublic) (parsed : Parsed)
    (p : verifier.Prepared) (g : Join.G) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i)
    (guard : OraclePortAdmission.Guard (AspisOneTx.take33 (Messages.transcript D
      (AspisRows40.Protocol.protocol D).extract mpub (codecModelBytes proof) parsed H 40)))
    (merkle : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true)
    (clean : ¬ Collision.LeafDupColl H parsed q)
    (success : Parser.joinGeometry (dig H) pub proof () .NONE g p = .ok (.Ok ())) :
    Parser.joinGeometry (dig (replayOracle (SourceObservations.modelRun D input H).1)) pub proof () .NONE g p =
      Parser.joinGeometry (dig H) pub proof () .NONE g p := by
  let J := replayOracle (SourceObservations.modelRun D input H).1
  let X := (AspisRows40.Protocol.protocol D).extract
  obtain ⟨geometry,openings,sums,v,a0,claim0,a1,claim1,certificate,
    hgeometry,hopenings,hsums,htest,hv,ha0,h0,ha1,h1,hcert,hfinal,hmerkle⟩ :=
    Parser.native_tail_of_success (dig H) pub proof () .NONE g p success
  have fc : Join.FoldContext proof p geometry openings := ⟨hgeometry,hopenings⟩
  obtain ⟨crhs,erhs⟩ := Join.hsecond_authenticated_oc D X ContractNe ContractMap
    (Messages.DigFact_preparedAlignment ContractNe ContractUnwrap)
    pub proof H mpub parsed p g q i ctx geometry openings fc merkle clean sums hsums
  have rel := (Messages.DigFact_relationInputs ContractNe ContractMap ContractUnwrap D X pub proof H mpub parsed p g q i ctx).1
  obtain ⟨_,cclaim,eclaim⟩ := Join.relation_join proof p i.data rel v a0 a1 claim0 claim1 hv ha0 ha1 h0 h1
  have finalEq := context_final_check_replay ContractNe ContractMap D pub proof input image H mpub parsed p g q i ctx
    v.final_message certificate hcert claim1 sums.rhs2 cclaim crhs eclaim erhs geometry hfinal
  have merkleJ := context_merkle_model_replay ContractNe ContractMap ContractAny D pub proof input image H mpub parsed p g q i ctx guard merkle
  rw [← hmerkle] at merkleJ
  rcases hopenings with ⟨a,b,ha,hb,hopen⟩
  rcases hcert with ⟨off,hoff,hcert⟩
  unfold Parser.joinGeometry Parser.joinFolds Parser.joinFoldTest Parser.joinRelation0 Parser.joinRelation1 Parser.joinFinal
  simp only [verifier.candidate.one_tx.Hook.note,bind_ok,hgeometry,ha,hb,hopen,hsums,htest,hv,ha0,h0,ha1,h1,hoff,hcert,
    core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,ite_false]
  rw [finalEq,hfinal]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  exact merkleJ

set_option pp.fullNames true
#check @context_merkle_model_replay
#print axioms context_merkle_model_replay
#check @context_accepted_tail_replay
#print axioms context_accepted_tail_replay
end AspisCampaign.SemanticCode
end
