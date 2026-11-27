import AspisSemanticSourceFinish
import AspisSemanticTerminalReader
import AspisSemanticEquationCongruence
import AspisSemanticSourceClaims
import AspisSemanticInitialModel
import AspisSemanticPublicProjection
import AspisSemanticPublicInputCanonical
import AspisSemanticFinishMasked
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Semantic AspisRefine.SemanticTranscript
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] R0P.Mask.terminalZ R0P.Mask.maskClaimsR0
  semanticPublic arrayAt absQM31

/-- Values at the actual accepted semantic continuation on the buffered source guard.
Canonicality and call successes are derived, not additional premises. -/
theorem source_terminal_values
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (SemBFact_public_digest_packed : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      (∀ x ∈ sp.anchor.val, CanonM31 x) →
      (∀ x ∈ sp.nullifier.val, CanonM31 x) →
      (∀ a ∈ sp.recipient, ∀ x ∈ a.val, CanonM31 x) →
      (∀ x ∈ sp.change.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.live_snapshot.frontier j).val, CanonM31 x) →
      (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.candidate_afterstate.next_frontier j).val, CanonM31 x) →
      ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed sp o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup sp o s j)
    (SemBFact_evaluate_with_selectors : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      ∀ (lambda chi : aspis_core.field.QM31), CanonQM31 lambda → CanonQM31 chi →
      ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource sp a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          sp.transition.live_snapshot.next_pair_index.val (absVariant sp.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (hsource : Parser.packedBufferedParsePath proof source)
    (ha : Parser.abstractPackedParsed proof source = parsed)
    (hverify : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (hn : verifier.Prepared.new (dig H) sem source.1 ()
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g))
    (hq : queries (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some q)
    (hi : input parsed q (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some i)
    (view : LiteralOpeningView.View)
    (hview : LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q)=some view) :
    ∃ (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
      (t t1 : SemanticTranscript.T) (running : aspis_core.field.QM31),
      Parser.abstractPackedParsed proof source=parsed ∧
      r1_semantic.semantic_rounds (dig H) source.2 t=.ok (.Ok (running,sem.alpha,t1)) ∧
      maskEmbed (absQM31 running)=R3SemanticRemainingJoins.terminal i.decoded view i.data ∧
      ∀ j : Fin 10, maskEmbed (absQM31 (arrayAt sem.alpha j))=(view.semantic.map Prod.snd).getD (15+j.val) 0 := by
  obtain ⟨source,sem,sp,t,t1,running,hsource,ha,hverify,hn,hr,epub,claims,extra,eterm⟩ :=
    source_finish_model ContractNe ContractMap ContractClone ContractUnwrap D X pub proof H
      SemBFact_public_digest_packed SemBFact_evaluate_with_selectors mpub parsed p g q i source sem hpub hp hsource ha hverify hn hq hi
  obtain ⟨initial,t',hbegin,hfinish,cv⟩ := packed_begin_view_values ContractNe D X H pub mpub
    proof source parsed sem q hpub hp hsource ha hverify view hview
  have align := source_preparedAlignment ContractNe ContractUnwrap D X pub proof H mpub parsed p g q i source sem hpub hp hsource ha hverify hn hq hi view
    (by rw [typedRows_take33]; exact hview)
  obtain ⟨_,pa,_,_,_⟩ := weights_prepared_native_inputs H sem source.1 _ g p hn
  have ea (j : Fin 10) : maskEmbed (absQM31 (arrayAt sem.alpha j))=
      (view.semantic.map Prod.snd).getD (15+j.val) 0 := by
    have e := align.2.2.1 j
    rw [pa] at e
    simpa only [maskEmbed,Semantic.arrayAt,Relation.arrayAt,SelectedOpeningFunctionals.alpha] using e
  have et : maskEmbed (absQM31 running)=R3SemanticRemainingJoins.terminal i.decoded view i.data :=
    eterm.trans (masked_terminal_reader sp sem view i.decoded i.data epub
      (fun j => (cv j).2) claims extra ea)
  exact ⟨source,sem,t,t1,running,ha,hr,et,ea⟩

#print axioms source_terminal_values
end AspisRefine.Messages
end
