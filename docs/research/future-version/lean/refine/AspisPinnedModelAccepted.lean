import AspisPinnedFinalPart
import AspisPinnedSemanticTerminal
import AspisPinnedSemanticClaimRead
import AspisPinnedFirstResiduals
import AspisPinnedMergedAll
import AspisSemanticReaderPayloads
import AspisHonestVerifyAssembly

/-! Assembly of the recorded pinned model run. F1B is MEASURED, not proved.
No emitted acceptance or real SHA-256 agreement is asserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine.Pinned
attribute [local irreducible] words proofBytes pinnedSemanticPolynomials pinnedSemanticPoints
  pinnedSemanticClaim pinnedSemanticLastValue AspisR33.transcriptR33

/-- Attach the proved semantic equations to the actual reader's universal
claim and polynomial witnesses. All decoding observations come from stored bytes. -/
theorem pinned_equation_endpoint_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      R3SemanticRemainingJoins.EquationEndpoint i.decoded
        (typedRows pinnedParsed pinnedQueries (AspisOneTx.take33 tr)) i.data := by
  dsimp only
  obtain ⟨i,v,_,hi,hv,ht⟩ := pinned_semantic_terminal_of_recorded D E H hrecord
  refine ⟨i,hi,?_⟩
  intro view claim polys hopen hc hp
  have same := Option.some.inj (hopen.symm.trans hv)
  subst view
  have hv' : LiteralOpeningView.read (pinnedReadRows D E H) = some v := by
    rw [← pinned_terminal_rows D E H]
    exact hv
  obtain ⟨hlen,_,hc2,hs,_⟩ := LiteralOpeningPrefixFacts.read_prefix_components _ v hv'
  obtain ⟨ps,cs,he,hd⟩ := SemanticReaders.read_eq_pairs_decodes
    LiteralOpeningView.eK _ v.semantic v.c2 hs hlen hc2
  have dec (j : Fin 25) (hj : 0 < j.val) :
      SemanticRecordCodec.decode j (rowBytes pinnedParsed j.val) = some (ps j) := by
    have hb := Messages.parsed_row_bounds _ _ pinned_parse_summed
    obtain ⟨c,hget⟩ := Messages.readRows_payload D E pinnedPublic proofBytes pinnedParsed H
      pinnedQueries hb j.val hj (by omega)
    have hjlen : j.val < (pinnedReadRows D E H).length := by
      rw [Messages.readRows_length]; omega
    have ei := Option.some.inj ((List.getElem?_eq_getElem hjlen).symm.trans hget)
    have hdj := hd j
    simp only [List.getElem_take,ei,Messages.record_restore] at hdj
    rw [Messages.parsed_storedView _ _ pinned_parse_summed] at hdj
    exact hdj
  have liftEq : SelectedSemanticPrefixFacts.lift v.semantic =
      SemanticPayloadView.rounds (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK v.c2) ps cs := by
    rw [he]; rfl
  rw [liftEq,SemanticPayloadView.claimOf_rounds] at hc
  rw [liftEq,SemanticPayloadView.semPolysZ_rounds] at hp
  have claimEq : claim = pinnedSemanticClaim := by
    have d := Option.some.inj ((dec ⟨14,by omega⟩ (by change 0 < 14; omega)).symm.trans pinned_semantic_claim_read)
    have val := congrArg (fun p => p.val) d
    rw [SemanticPayloadView.claimAt14_payload] at val
    have := SemanticRecordCodec.Payload.maskSum.inj val
    have ce : SemanticPayloadView.claimAt14 ps = pinnedSemanticClaim := congrArg Subtype.val this
    exact (Option.some.inj hc).symm.trans ce
  have polysEq : polys = pinnedSemanticPolynomials := by
    rw [← Option.some.inj hp]
    funext j
    obtain ⟨c,hdc,hec⟩ := pinned_semantic_coefficients_read j
    have d := Option.some.inj ((dec ⟨15+j.val,by omega⟩ (by change 0 < 15+j.val; omega)).symm.trans hdc)
    have val := congrArg (fun p => p.val) d
    rw [SemanticPayloadView.coeffAt_payload] at val
    rw [SemanticRecordCodec.Payload.polynomial.inj val]
    exact hec
  have alphaEq : (fun j : Fin 10 => (v.semantic.map Prod.snd).getD (15+j.val) 0) =
      pinnedSemanticPoints := by
    funext j
    have hj := opening_read_challenges (pinnedReadRows D E H) v hv' (15+j.val) (by omega)
    rw [pinned_read_rows_ordinary D E H _ (by omega),
      pinned_semantic_points_of_recorded D E H hrecord j] at hj
    simp only [List.getD_eq_getElem?_getD,hj,Option.getD_some]
  rw [claimEq,polysEq,alphaEq,ht]
  exact pinned_semantic_polynomial_equations

/-- The unchanged effectful model accepts the pinned input under exactly the
recorded finite-answer agreement. This does not discharge that agreement for SHA-256. -/
theorem pinned_model_accepted_run_of_recorded (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (hrecord : RecordedAgreement H) :
    Transport.ModelAccepts D H pinnedInput := by
  let E := (AspisR33.pr D).extract
  let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
  let rs := typedRows pinnedParsed pinnedQueries tr
  have cut : rs.take 33 = typedRows pinnedParsed pinnedQueries (AspisOneTx.take33 tr) :=
    HonestDecisionAssembly.typed_take _ _ _ 33
  obtain ⟨i,hq,hi,hr,hd,_⟩ := pinned_source_input_of_recorded D E H hrecord
  obtain ⟨j,_,hj,hb,_,_⟩ := pinned_input_opening_checks_of_recorded D E H hrecord
  have same : j = i := Option.some.inj (hj.symm.trans hi)
  subst j
  obtain ⟨j,hj,hs⟩ := pinned_equation_endpoint_of_recorded D E H hrecord
  have same : j = i := Option.some.inj (hj.symm.trans hi)
  subst j
  obtain ⟨j,_,hj,_,hf⟩ := pinned_input_first_batch_of_recorded D E H hrecord
  have same : j = i := Option.some.inj (hj.symm.trans hi)
  subst j
  obtain ⟨j,_,hj,hfinal⟩ := pinned_input_final_part_of_recorded D E H hrecord
  have same : j = i := Option.some.inj (hj.symm.trans hi)
  subst j
  have hv : AspisR33.verifySR33 rs i = true := by
    apply HonestVerifyAssembly.verify rs i (cut.symm ▸ hr) hb (cut.symm ▸ hs)
    intro q hdecode
    have same : q = pinnedQueries := Option.some.inj (hdecode.symm.trans hd)
    subst q
    constructor
    · unfold AspisAcceptance.FirstBatch
      trace_state
      trace "BATCH WITNESS:"
      have hh := hf (SelectedChallengeMap.rhoOf i.rho)
      trace_state
      exact hh
    · exact hfinal
  have hl : tr.rounds.length = 40 := by
    simp only [tr,LiteralTranscript.erasePrefix,List.length_map,pinnedTranscript,
      AspisR33.transcript_length]
  have ha := HonestDecisionAssembly.forward H proofBytes tr
    (LiteralTranscript.erase (pinnedInput.proof 40)) pinnedParsed pinnedQueries i
    (pinned_guard_of_recorded D E H hrecord) hl (pinned_parse_reached D E H) hq
    (merged_all_of_recorded H hrecord) hi hv
  unfold Transport.ModelAccepts AspisR33.HitMass.verifier
  rw [AspisR33.Decision.verifier_eval]
  exact ha

#check @pinned_equation_endpoint_of_recorded
#print axioms pinned_equation_endpoint_of_recorded
#check @pinned_model_accepted_run_of_recorded
#print axioms pinned_model_accepted_run_of_recorded
end AspisRefine.PinnedArithmetic
