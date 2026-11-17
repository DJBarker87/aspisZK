import AspisCampaignAcceptedMerkle
import AspisCampaignObservedTransport
import AspisFinalClaimsContext
import AspisCollisionConsistency

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- The accepted source's exact Merkle calls occur in the same InputImage
model run, even if the model's arithmetic verdict is false. -/
theorem context_merkle_reads_model
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (image : Stage2.InputImage pub proof input)
    (H : Oracle) (mpub : Semantic.ModelPublic) (parsed : Parsed)
    (p : verifier.Prepared) (g : Join.G) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i)
    (guard : OraclePortAdmission.Guard (AspisOneTx.take33 (Messages.transcript D
      (AspisRows40.Protocol.protocol D).extract mpub (codecModelBytes proof) parsed H 40))) :
    ∀ a, FS2.Duplex.Read (eval H (AspisOneTx.verifyMergedAll parsed q)).1 a →
      FS2.Duplex.Read (SourceObservations.modelRun D input H).1 a := by
  obtain ⟨mpub',parsed',hp,hparse,stored,statement,same⟩ := image
  have em := Option.some.inj (Result.ok_injective (hp.symm.trans ctx.1))
  have ep := Option.some.inj (hparse.symm.trans ctx.2.1)
  have statementFinal := statement.trans em
  rw [ep] at same
  let X := (AspisRows40.Protocol.protocol D).extract
  let tr := Messages.transcript D X mpub (codecModelBytes proof) parsed H 40
  have header := (AspisOneTx.acceptsSummed_iff _).mp (AspisOneTx.parseSummed_header _ _ ctx.2.1).1
  have wire := (AspisOneTx.parseSummed_header _ _ ctx.2.1).2
  have valid : Messages.PublicFact_valid mpub := by
    refine ⟨i.decoded,?_⟩
    simpa only [AspisOneTx.take33,Messages.transcript_statement] using
      (OraclePortStoredDecisionDraftC4.input_fields _ _ _ _ ctx.2.2.2.2).1.1
  have align := Messages.aligned D X mpub (codecModelBytes proof) parsed H wire
    (by omega) (Messages.parsed_row_bounds _ _ ctx.2.1) valid
    (by simp only [Messages.PublicFact_tag,FinalRows.absPublic_tag pub mpub ctx.1,
      header.2.2.1,Option.getD_some])
  have reached : AspisOneTx.parseReachedS (codecModelBytes proof) tr = some parsed := by
    simp [AspisOneTx.parseReachedS,ctx.2.1]
    exact align
  intro a read
  unfold SourceObservations.modelRun AspisR33.HitMass.verifier
  rw [AspisR33.Decision.verifier_eval]
  simp only [FS2.Duplex.Read,List.map_append,List.mem_append]
  apply Or.inr
  rw [input_image_transcript D pub proof input mpub parsed stored statementFinal same H 40,stored]
  unfold AspisR33.dV_aspisR33
  rw [if_pos ⟨guard,Messages.transcript_length D X mpub _ parsed H 40⟩,reached,ctx.2.2.2.1]
  simpa only [FS2.Duplex.Read,eval_bind,eval,List.append_nil] using read

/-- Source-derived duplicate collision is an equal-output/distinct-input
pair in the GLOBAL log charged by the existing kappa, at Q+1111*k. -/
theorem accepted_collision_global
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (D : LiteralByteProtocol.Decoder) (s : Observed.Strategy) (Q k : Nat)
    (budget : Observed.Budget D s Q k) (H : Oracle) (item : Submission)
    (mem : item ∈ (eval H (Observed.run D s [])).2.2)
    (pub : SourcePublic) (proof : Slice U8) (image : Stage2.InputImage pub proof item.input)
    (accept : verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ())) :
    ∃ mpub parsed p g q i,
      Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i ∧
      (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true ∧
      (Collision.LeafDupColl H parsed q →
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k)
          (eval H (Observed.run D s []))) ∧
      (∀ a b : Fin 22, (q a).val / 4 = (q b).val / 4 →
        slice (opening parsed a.val) 672 128 ≠ slice (opening parsed b.val) 672 128 →
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k)
          (eval H (Observed.run D s []))) := by
  obtain ⟨mpub,parsed,p,g,q,i,ctx,guard,merkle,collision⟩ :=
    accepted_shared_parent_collision ContractNe ContractMap ContractAny D pub proof item.input image H accept
  have cover := context_merkle_reads_model D pub proof item.input image H mpub parsed p g q i ctx guard
  have subset : Collision.LeafDupColl H parsed q →
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k)
        (eval H (Observed.run D s [])) := by
    intro coll
    apply Collision.leafDupColl_subset H parsed q (eval H (Observed.run D s [])).1 (Q+1111*k)
      (FS.eval_consistent H _) (Observed.first_read_budget D s Q k budget H) ?_ ?_ coll
    · intro kind
      exact AspisOneTx.short_accepted H _ merkle _
        (AspisOneTx.merged_member parsed q kind.val kind.isLt)
    · intro kind a read
      have hm := cover a (AspisOneTx.short_read H _ merkle _
        (AspisOneTx.merged_member parsed q kind.val kind.isLt) a read)
      obtain ⟨tail,pos,hitem⟩ := Observed.submission_position D s H [] item mem
      have logeq := Observed.run_log D s H []
      simp only [List.map_nil,List.nil_append] at logeq
      rw [logeq] at pos
      have er : item.reads = (SourceObservations.modelRun D item.input H).1 := congrArg Prod.fst hitem
      rw [pos]
      simp only [FS2.Duplex.Read,List.map_append,List.mem_append]
      exact Or.inl (Or.inr (by simpa only [← er,FS2.Duplex.Read] using hm))
  exact ⟨mpub,parsed,p,g,q,i,ctx,merkle,subset,fun a b same different => subset (collision a b same different)⟩

set_option pp.fullNames true
#check @context_merkle_reads_model
#print axioms context_merkle_reads_model
#check @accepted_collision_global
#print axioms accepted_collision_global
end AspisCampaign.SemanticCode
end
