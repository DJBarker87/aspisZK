import AspisAcceptanceJoin
import AspisJoinInterfaceOC

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD
open AspisAcceptance (EW KQ Rounds)
open RawCutTranscriptRun (ErasedPrefix)
open RecordedBinaryExperimentBin (SourceInputs)
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR1.RoundPairing.quarter

theorem authentication_join
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (hpublic : PublicEndpoint pub)
    (hsem : ∀ mpub parsed,
      Semantic.absPublic pub = .ok (some mpub) →
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed →
      SemEndpoint pub proof H (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40) parsed)
    (hmerkle : ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      MerkleEndpoint pub proof H p parsed q)
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (hpre : PublicPre pub)
    (haccept : verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ())) :
    ∃ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i ∧
      let tr := Messages.transcript D X mpub (codecModelBytes proof) parsed H 40
      OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧ tr.rounds.length = 40 ∧
      AspisOneTx.parseReachedS (codecModelBytes proof) tr = some parsed ∧
      (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true := by
  obtain ⟨mpub,hpub,hvalid,htag⟩ := hpublic hpre
  obtain ⟨hadmit,p,g,hprep,htail⟩ := Parser.verify_success_prepare (dig H) pub proof () .NONE haccept
  obtain ⟨scratch,parsed,source,ha,hparsed,hsource,habs,hcrypto⟩ :=
    (Parser.prepare_packed_ok_iff Contract_sliceArrayNe (dig H) pub proof () .NONE _ g p hadmit).mp hprep
  have hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed := hparsed
  let tr := Messages.transcript D X mpub (codecModelBytes proof) parsed H 40
  obtain ⟨sem,hs,hnew⟩ := Parser.prepare_prefix_success (dig H) pub () .NONE _ g source p hcrypto
  have hprefix : r1_wire.Prefix.parse source.1.semantic = .ok (.Ok source.2) := by
    obtain ⟨_,_,so,yo,back,enc,cy,sm,y,sf,yf,_,_,_,_,_,_,_,_,hpf⟩ := hsource
    exact hpf
  have hverify := Parser.prefix_semantic_call (dig H) pub () source sem hprefix hs
  obtain ⟨guard,q,i,hq,hi,hread,hequations,hdecode,hrel,crho,erho⟩ :=
    hsem mpub parsed hpub hp source sem p g
      (Parser.allocated_cut_buffered proof scratch source hsource) habs hverify hnew
  have ctx : Context D X pub proof H mpub parsed p g q i := ⟨hpub,hp,hprep,hq,hi⟩
  obtain ⟨geometry,openings,sums,v,a0,claim0,a1,claim1,certificate,
    hgeometry,hopenings,hsums,htest,hv,ha0,h0,ha1,h1,hcert,hfinalcall,hmerklecall⟩ :=
    Parser.native_tail_of_success (dig H) pub proof () .NONE g p htail
  have fc : FoldContext proof p geometry openings := ⟨hgeometry,hopenings⟩
  have header := (AspisOneTx.acceptsSummed_iff _).mp (AspisOneTx.parseSummed_header _ _ hp).1
  have wire := (AspisOneTx.parseSummed_header _ _ hp).2
  have align := Messages.aligned D X mpub (codecModelBytes proof) parsed H wire
    (by omega) (Messages.parsed_row_bounds _ _ hp) hvalid (by simp only [Messages.PublicFact_tag,htag,header.2.2.1,Option.getD_some])
  have reached : AspisOneTx.parseReachedS (codecModelBytes proof) tr = some parsed := by
    simp [AspisOneTx.parseReachedS,hp]
    exact align
  exact ⟨mpub,parsed,p,g,q,i,ctx,guard,Messages.transcript_length D X mpub _ parsed H 40,
    reached,hmerkle mpub parsed p g q i ctx hmerklecall⟩

theorem acceptance_join_oc
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (hpublic : PublicEndpoint pub)
    (hsem : ∀ mpub parsed,
      Semantic.absPublic pub = .ok (some mpub) →
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed →
      SemEndpoint pub proof H (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40) parsed)
    (hfirst : ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
        FirstFoldEndpoint openings p g geometry i.data q (SelectedChallengeMap.rhoOf i.rho))
    (hsecond : ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
        SecondFoldEndpointOC parsed openings p.queries p.rho p.alpha g geometry .NONE i.data q
          (SelectedChallengeMap.rhoOf i.rho))
    (hweights : ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      WeightsEndpoint p i.data)
    (hfinal : ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
      ∀ v, verifier.candidate.one_tx.relation_view proof = .ok (.Ok v) →
      ∀ certificate, CertificateSlice proof certificate → ∀ claim rhs,
        FinalSumcheckEndpoint H p v.final_message certificate claim rhs geometry
          (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))
          i.data q (SelectedChallengeMap.rhoOf i.rho))
    (hmerkle : ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      MerkleEndpoint pub proof H p parsed q)
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (clean : ∀ mpub parsed q, Semantic.absPublic pub = .ok (some mpub) →
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed →
      queries (AspisOneTx.take33 (Messages.transcript D X mpub
        (codecModelBytes proof) parsed H 40)) = some q → ¬ Collision.LeafDupColl H parsed q)
    (hpre : PublicPre pub)
    (haccept : verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ())) :
    ∃ mpub parsed, Semantic.absPublic pub = .ok (some mpub) ∧
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed ∧
      let tr := Messages.transcript D X mpub (codecModelBytes proof) parsed H 40
      OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧ tr.rounds.length = 40 ∧ ∃ p q i,
        AspisOneTx.parseReachedS (codecModelBytes proof) tr = some p ∧
        queries (AspisOneTx.take33 tr) = some q ∧
        (eval H (AspisOneTx.verifyMergedAll p q)).2 = true ∧
        input p q (AspisOneTx.take33 tr) = some i ∧
        AspisOneTx.verifyS (typedRows p q tr) i = true := by
  obtain ⟨mpub,hpub,hvalid,htag⟩ := hpublic hpre
  obtain ⟨hadmit,p,g,hprep,htail⟩ := Parser.verify_success_prepare (dig H) pub proof () .NONE haccept
  obtain ⟨scratch,parsed,source,ha,hparsed,hsource,habs,hcrypto⟩ :=
    (Parser.prepare_packed_ok_iff Contract_sliceArrayNe (dig H) pub proof () .NONE _ g p hadmit).mp hprep
  have hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed := hparsed
  let tr := Messages.transcript D X mpub (codecModelBytes proof) parsed H 40
  obtain ⟨sem,hs,hnew⟩ := Parser.prepare_prefix_success (dig H) pub () .NONE _ g source p hcrypto
  have hprefix : r1_wire.Prefix.parse source.1.semantic = .ok (.Ok source.2) := by
    obtain ⟨_,_,so,yo,back,enc,cy,sm,y,sf,yf,_,_,_,_,_,_,_,_,hpf⟩ := hsource
    exact hpf
  have hverify := Parser.prefix_semantic_call (dig H) pub () source sem hprefix hs
  obtain ⟨guard,q,i,hq,hi,hread,hequations,hdecode,hrel,crho,erho⟩ :=
    hsem mpub parsed hpub hp source sem p g
      (Parser.allocated_cut_buffered proof scratch source hsource) habs hverify hnew
  have ctx : Context D X pub proof H mpub parsed p g q i := ⟨hpub,hp,hprep,hq,hi⟩
  obtain ⟨geometry,openings,sums,v,a0,claim0,a1,claim1,certificate,
    hgeometry,hopenings,hsums,htest,hv,ha0,h0,ha1,h1,hcert,hfinalcall,hmerklecall⟩ :=
    Parser.native_tail_of_success (dig H) pub proof () .NONE g p htail
  have fc : FoldContext proof p geometry openings := ⟨hgeometry,hopenings⟩
  have hm := hmerkle mpub parsed p g q i ctx hmerklecall
  have consistent := second_payload_consistent H (codecModelBytes proof) parsed hp q hm
    (clean mpub parsed q hpub hp hq)
  have first := hfirst mpub parsed p g q i ctx geometry openings fc sums hsums htest
  obtain ⟨crhs,erhs⟩ := hsecond mpub parsed p g q i ctx geometry openings fc consistent sums hsums
  obtain ⟨boundaries,cclaim,eclaim⟩ := relation_join proof p i.data hrel v a0 a1 claim0 claim1 hv ha0 ha1 h0 h1
  have pieces := hfinal mpub parsed p g q i ctx geometry openings fc v hv certificate hcert
    claim1 sums.rhs2 cclaim crhs eclaim erhs (hweights mpub parsed p g q i ctx) hfinalcall
  have finalpart : AspisOneTx.FinalPart (typedRows parsed q tr) i.data q (SelectedChallengeMap.rhoOf i.rho) := by
    obtain ⟨m,lam,state,rounds,hlen,hm,hd,hr,hcheck⟩ := pieces
    exact ⟨m,lam,state,absE claim1,absE sums.rhs2,rounds,hlen,hm,hd,eclaim,erhs,hr,hcheck⟩
  have arith : AspisOneTx.verifyS (typedRows parsed q tr) i = true := by
    unfold AspisOneTx.verifyS
    rw [hread]
    rw [decide_eq_true_eq]
    refine ⟨rfl,boundaries,hequations,?_⟩
    intro q' hq'
    have same : q' = q := Option.some.inj (hq'.symm.trans hdecode)
    subst q'
    exact ⟨first,finalpart⟩
  have header := (AspisOneTx.acceptsSummed_iff _).mp (AspisOneTx.parseSummed_header _ _ hp).1
  have wire := (AspisOneTx.parseSummed_header _ _ hp).2
  have align := Messages.aligned D X mpub (codecModelBytes proof) parsed H wire
    (by omega) (Messages.parsed_row_bounds _ _ hp) hvalid (by simp only [Messages.PublicFact_tag,htag,header.2.2.1,Option.getD_some])
  have reached : AspisOneTx.parseReachedS (codecModelBytes proof) tr = some parsed := by
    simp [AspisOneTx.parseReachedS,hp]
    exact align
  exact ⟨mpub,parsed,hpub,hp,guard,Messages.transcript_length D X mpub _ parsed H 40,
    parsed,q,i,reached,hq,hmerkle mpub parsed p g q i ctx hmerklecall,hi,arith⟩

#print axioms authentication_join
#print axioms acceptance_join_oc
end AspisRefine.Join
end
