import AspisJoinInterface

/-! Conditional acceptance join. The seven implementation endpoint families
remain hypotheses; the caller admission, parser alignment, row bounds,
relation arithmetic and control-flow cuts are proved, not additional premises. -/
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

private theorem if_success {α ε : Type} (P : Prop) [Decidable P] (z x : α) (e : ε)
    (h : (if P then (core.result.Result.Ok z : core.result.Result α ε) else .Err e) = .Ok x) :
    P ∧ x = z := by
  by_cases hp : P <;> simp_all

/-- Compose the landed relation-round theorem at the actual returned values.
The endpoint provides only coefficient parses and input/value projections. -/
theorem relation_join (proof : Slice U8) (p : verifier.Prepared) (d : Relation.ModelData)
    (hinputs : RelationInputs proof p d)
    (v : verifier.View) (a0 a1 claim0 claim1 : E)
    (hv : verifier.candidate.one_tx.relation_view proof = .ok (.Ok v))
    (ha0 : Array.index_usize p.alpha 0#usize = .ok a0)
    (ha1 : Array.index_usize p.alpha 1#usize = .ok a1)
    (h0 : verifier.finish_relation_round v.round0 a0 p.claim 0#usize = .ok (.Ok claim0))
    (h1 : verifier.finish_relation_round v.round1 a1 claim0 1#usize = .ok (.Ok claim1)) :
    AspisOneTx.Boundaries d ∧ CanonE claim1 ∧ absE claim1 = d.p1.eval d.alpha1 := by
  obtain ⟨c0,c1,hb0,hb1,ca0,ca1,cc,dp0,dp1,da0,da1,dc⟩ := hinputs v a0 a1 hv ha0 ha1
  obtain ⟨z0,cz0,ez0,hz0⟩ := Relation.finish_relation_round_refines v.round0 c0 hb0 a0 p.claim ca0 cc 0#usize
  obtain ⟨b0,hc0⟩ := if_success _ z0 claim0 verifier.Error.Relation
    (by simpa only [Result.ok.injEq] using hz0.symm.trans h0)
  subst claim0
  obtain ⟨z1,cz1,ez1,hz1⟩ := Relation.finish_relation_round_refines v.round1 c1 hb1 a1 z0 ca1 cz0 1#usize
  obtain ⟨b1,hc1⟩ := if_success _ z1 claim1 verifier.Error.Relation
    (by simpa only [Result.ok.injEq] using hz1.symm.trans h1)
  subst claim1
  have ev1 := ez1.trans (Relation.polynomial_eval_field_agrees (OpeningPolynomialView.polynomial c1) (absE a1)).symm
  refine ⟨?_,cz1,?_⟩
  · apply (Relation.boundaries_direct_eval d).mpr
    have b1' := b1.trans (congrArg (fun x : AspisWideTower.WideExact => RoundPairing.quarter * x) ez0)
    have b0' := b0.trans (congrArg (fun x : AspisWideTower.WideExact => RoundPairing.quarter * x) dc)
    exact ⟨by simpa only [dp0,dp1,da0] using b1', by simpa only [dp0] using b0'⟩
  · simpa only [dp1,da1] using ev1

/-- Plan 2.1's exact acceptance-details conclusion, with checked public
abstraction and the actual DIG transcript. D/X are data parameters: the causal
runner uses LiteralByteSampler.samp independently of these decoder/extractor
fields. The seven universally scoped endpoint families are the only open
implementation hypotheses. The source success antecedent and PublicPre are
the brief's named domain; sliceArrayNe is the named trust-row contract. -/
theorem acceptance_join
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
        SecondFoldEndpoint openings p.queries p.rho p.alpha g geometry .NONE i.data q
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
  have first := hfirst mpub parsed p g q i ctx geometry openings fc sums hsums htest
  obtain ⟨crhs,erhs⟩ := hsecond mpub parsed p g q i ctx geometry openings fc sums hsums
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

#print axioms relation_join
#print axioms acceptance_join
end AspisRefine.Join
end
