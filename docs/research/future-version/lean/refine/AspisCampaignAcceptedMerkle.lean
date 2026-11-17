import AspisCampaignFinalDecisionCut
import AspisSemanticSourcePublic
import AspisDigFactReaders
import AspisDigContextQueries
import AspisMerkleHmerkle
import AspisSecondOffCollision

/-! Accepted source runs supply the Merkle success used below. Authentication
is a conclusion of the reached source equations, never a caller assumption. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- Recover the unchanged model's exact Merkle instance from emitted success.
The source parser, Prepared producer and final Merkle call are all reached. -/
theorem accepted_merkle_context
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (H : Oracle)
    (accept : verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ())) :
    ∃ mpub parsed p g q i,
      Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i ∧
      OraclePortAdmission.Guard (AspisOneTx.take33 (Messages.transcript D
        (AspisRows40.Protocol.protocol D).extract mpub (codecModelBytes proof) parsed H 40)) ∧
      (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true := by
  obtain ⟨mpub,parsed,hpub,hparse,stored,statement,same⟩ := image
  obtain ⟨admitted,p,g,hprep,htail⟩ := Parser.verify_success_prepare (dig H) pub proof () .NONE accept
  obtain ⟨scratch,parsed',source,ha,hparse',cut,habs,hcont⟩ :=
    (Parser.prepare_packed_ok_iff ContractNe (dig H) pub proof () .NONE _ g p admitted).mp hprep
  have ep : parsed' = parsed := Option.some.inj (hparse'.symm.trans hparse)
  have habsFinal := habs.trans ep
  have buffered := Parser.allocated_cut_buffered proof scratch source cut
  obtain ⟨sem,hs,hn⟩ := Parser.prepare_prefix_success (dig H) pub () .NONE _ g source p hcont
  have path := (Parser.packed_buffered_path_iff ContractNe proof source).mp buffered
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hprefix⟩ := path
  have hverify := Parser.prefix_semantic_call (dig H) pub () source sem hprefix hs
  have publicParsed := Messages.source_public_parsed H pub mpub source.1.semantic sem hpub hverify
  obtain ⟨guard,q,i,hq,hi,_,_,_,_⟩ := Messages.DigFact_readers ContractNe ContractMap D
    (AspisRows40.Protocol.protocol D).extract H pub mpub proof parsed source sem _ g p
    hpub publicParsed buffered habsFinal hverify hn
  have ctx : Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i :=
    ⟨hpub,hparse,hprep,hq,hi⟩
  obtain ⟨geometry,openings,sums,v,a0,claim0,a1,claim1,certificate,
    _,_,_,_,_,_,_,_,_,_,_,hmerkle⟩ := Parser.native_tail_of_success (dig H) pub proof () .NONE g p htail
  exact ⟨mpub,parsed,p,g,q,i,ctx,guard,
    Merkle.hmerkle ContractNe ContractMap ContractAny (Messages.DigFact_queryIdentity ContractNe ContractMap)
      D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i ctx hmerkle⟩

/-- The actual merged verifier checks duplicate leaf digests before walking
upward. Thus this implementation yields a collision already at the shared
parent leaf; no root-injectivity or authentication assumption is required. -/
theorem accepted_shared_parent_collision
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (image : Stage2.InputImage pub proof input) (H : Oracle)
    (accept : verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ())) :
    ∃ mpub parsed p g q i,
      Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i ∧
      OraclePortAdmission.Guard (AspisOneTx.take33 (Messages.transcript D
        (AspisRows40.Protocol.protocol D).extract mpub (codecModelBytes proof) parsed H 40)) ∧
      (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true ∧
      ∀ a b : Fin 22, (q a).val / 4 = (q b).val / 4 →
        slice (opening parsed a.val) 672 128 ≠ slice (opening parsed b.val) 672 128 →
        Collision.LeafDupColl H parsed q := by
  obtain ⟨mpub,parsed,p,g,q,i,ctx,guard,merkle⟩ :=
    accepted_merkle_context ContractNe ContractMap ContractAny D pub proof input image H accept
  refine ⟨mpub,parsed,p,g,q,i,ctx,guard,merkle,?_⟩
  intro a b shared different
  by_contra clean
  exact different (second_payload_consistent_off_collision H (codecModelBytes proof) parsed
    ctx.2.1 q merkle clean a b shared)

set_option pp.fullNames true
#check @accepted_merkle_context
#print axioms accepted_merkle_context
#check @accepted_shared_parent_collision
#print axioms accepted_shared_parent_collision
end AspisCampaign.SemanticCode
end
