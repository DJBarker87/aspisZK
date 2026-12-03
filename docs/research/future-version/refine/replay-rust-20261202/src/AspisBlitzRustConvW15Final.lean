import AspisBlitzRustConvW15Filter
import AspisBlitzRustConvW15Semantic

/-! STEP 4 (W15): Full `ConverseOffFilter D X callerFilter2 (callerImage d) CirclePointsCoincide`
and `rust_model_verdict_eq_off_filter2`, under the six adopted library rows and the two named
owner proposals (`ProposedVerifierTryReserveExactSuccess25015` and `ProposedClaimsBoxArray3Success`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW15
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Relation AspisRefine.Messages
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisBlitzRustConv AspisBlitzRustConvW4 AspisBlitzRustConvW5 AspisBlitzRustConvW6
open AspisBlitzRustConvW12 AspisBlitzRustConvW14
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

def CirclePointsCoincide (c : EntryContext) (H : Bytes → State) : Prop :=
  ∃ s pub proof source,
    callerInputs c = .ok (.Ok (s, pub, proof)) ∧
    Parser.packedBufferedParsePath proof source ∧
    CirclePointsCoincideAt H pub source.2

theorem verify_hooked_converse_off
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : ProposedVerifierTryReserveExactSuccess25015)
    (box3 : ProposedClaimsBoxArray3Success)
    (c : EntryContext) (H : Bytes → State)
    (pub : Join.Public) (proof : Slice U8) (input : Input)
    (hpre : PublicPre pub)
    (hcons : ∀ sp, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = .ok sp →
      TransitionConsistent sp)
    (himg : InputImage pub proof input)
    (hnbad : ¬ Bad D X c H input)
    (hncoinc : ∀ source, Parser.packedBufferedParsePath proof source →
      ¬ CirclePointsCoincideAt H pub source.2)
    (hmodel : Transport.ModelAccepts D H input) :
    verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ()) := by
  obtain ⟨mpub, parsed, hpub, hp, hguard, hlen40, q, i, hreached, hq, hmerkle, hi, hverifyS⟩ :=
    model_accepts_details D X pub proof H input himg hmodel
  have hclean : ¬ Collision.LeafDupColl H parsed q := by
    intro hcoll
    apply hnbad
    obtain ⟨mpub', parsed', hpub', hp', hstored, hstmt, _⟩ := himg
    have ep : mpub' = mpub := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
    have er : parsed' = parsed := Option.some.inj (hp'.symm.trans hp)
    exact ⟨parsed, q, by rw [hstored]; exact hp, by rw [hstored, hstmt, ep]; exact hq, hcoll⟩
  obtain ⟨hshape, hscan, scratch, source, hscratch, hcut, habs, hprep_eq⟩ :=
    parseSummed_source_cut ContractNe ContractReserve alloc proof parsed hp
  have hbuf : Parser.packedBufferedParsePath proof source :=
    Parser.allocated_cut_buffered proof scratch source hcut
  obtain ⟨sem, hsem⟩ := semanticVerifyUnobservedConverseOff D X
    ContractNe ContractMap ContractUnwrap ContractReserve ContractClone
    alloc box3 H pub mpub proof parsed source q i hpre hcons hpub hp hbuf habs
    hguard hq hi hverifyS (hncoinc source hbuf)
  obtain ⟨p, g, hprep_new⟩ := prepared_new_converse ContractNe ContractMap D X H pub mpub proof
    parsed source sem q i hpub hp hbuf habs hsem hq hi
    (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)
  have hprefix : r1_wire.Prefix.parse source.1.semantic = .ok (.Ok source.2) := by
    rcases hbuf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpf⟩
    exact hpf
  have hsem_after : Parser.semanticAfterPrefix (dig H) pub () source.2 = .ok (.Ok sem) := by
    have hfac := Parser.verify_unobserved_prefix_factor (dig H) pub source.1.semantic ()
    rw [hfac, hprefix, bind_ok] at hsem
    exact hsem
  have hprep_ok : verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p, g) := by
    rw [hprep_eq]
    unfold Parser.preparePackedAfterPrefix
    simp! only [hsem_after, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      verifier.candidate.one_tx.Hook.note, bind_tc_eq, bind_ok, hprep_new]
  have ctx : Join.Context D X pub proof H mpub parsed p g q i := ⟨hpub, hp, hprep_ok, hq, hi⟩
  have hgeom_ok := joinGeometry_converse ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve alloc D X pub proof H mpub parsed p g q i ctx hmerkle hclean hverifyS
  rw [Parser.verify_hooked_stages]
  unfold Parser.verifyHookedStages Parser.joinScan Parser.joinPrepare
  simp! only [hshape, hscan, verifier.candidate.one_tx.Hook.note, hprep_ok, hgeom_ok,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, uncurry]

theorem converseOffFilter2
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (box3 : ProposedClaimsBoxArray3Success) :
    ConverseOffFilter D X callerFilter2 (callerImage d) CirclePointsCoincide := by
  intro ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone alloc
    c H hS2 himg hnbad hncoinc hmodel
  have ⟨_, hET⟩ := callerFilter2_false_parts c hS2
  obtain ⟨s, pub, proof, hci, hinput_img⟩ := himg
  obtain ⟨s', pub', proof', hvalid, hsem_pub, hpair⟩ :=
    entry_success (fun s pub proof => .ok (.Ok (s, pub, proof)))
      c.program_id c.accounts c.data c.current_slot (s, pub, proof) hci
  have heq : (s', pub', proof') = (s, pub, proof) := core.result.Result.Ok.inj (Result.ok_injective hpair)
  have hs_eq : s' = s := (Prod.mk.inj heq).1
  have hpub_eq : pub' = pub := (Prod.mk.inj (Prod.mk.inj heq).2).1
  rw [hs_eq] at hvalid hsem_pub
  rw [hpub_eq] at hsem_pub
  have hpre : PublicPre pub := ⟨s, hvalid, hsem_pub⟩
  have hcons : ∀ sp,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = .ok sp →
      TransitionConsistent sp := fun sp hsp => hET s pub proof sp hci hsp
  have hncoinc_at : ∀ source, Parser.packedBufferedParsePath proof source →
      ¬ CirclePointsCoincideAt H pub source.2 :=
    fun source hbuf hco => hncoinc ⟨s, pub, proof, source, hci, hbuf, hco⟩
  have hvh := verify_hooked_converse_off D X ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone alloc box3 c H pub proof (callerImage d c)
    hpre hcons hinput_img hnbad hncoinc_at hmodel
  obtain ⟨out, hout⟩ := AspisBlitzRustConvW9.emit_result_converse ContractNe s hvalid
  have hfin : finish (dig H) s pub proof = .ok (.Ok out) := by
    unfold finish verifier.candidate.one_tx.verify_unobserved
    simp! only [hvh, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_eq, bind_ok, hout]
  have hcap : captureFinish (dig H) s pub proof = .ok (.Ok (s, pub, proof, out)) := by
    simp only [captureFinish, hfin, bind_ok]
  have hobs : observed (dig H) c = .ok (.Ok (s, pub, proof, out)) :=
    entry_of_callerInputs (captureFinish (dig H)) c s pub proof (s, pub, proof, out) hci hcap
  exact ⟨(s, pub, proof, out), hobs, hinput_img⟩

theorem rust_model_verdict_eq_off_filter2
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : ProposedVerifierTryReserveExactSuccess25015)
    (box3 : ProposedClaimsBoxArray3Success)
    (c : EntryContext) (H : Bytes → State)
    (hS2 : callerFilter2 c = false) (hb : ¬ Bad D X c H (callerImage d c))
    (hb' : ¬ CirclePointsCoincide c H) :
    rustVerdict H c = (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (callerImage d c))).2 :=
  rust_model_verdict_eq_off_of_converse D X callerFilter2 (callerImage d) CirclePointsCoincide
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone alloc
    (converseOffFilter2 D X d box3)
    c H hS2 (callerImage_spec d c (callerFilter2_false_parts c hS2).1) hb hb'

#check @converseOffFilter2
#print axioms converseOffFilter2
#check @rust_model_verdict_eq_off_filter2
#print axioms rust_model_verdict_eq_off_filter2

end AspisBlitzRustConvW15
end
