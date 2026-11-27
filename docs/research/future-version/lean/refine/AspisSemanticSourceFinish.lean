import AspisSemanticSourcePublic
import AspisSemanticContextPublic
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

/-- The buffered source guard reaches the actual masked native terminal, with all required
domains and successes derived before the model-reader representation join. -/
theorem source_finish_model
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
    (hi : input parsed q (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some i) :
    ∃ (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
      (sp : SemanticPublic) (t t1 : SemanticTranscript.T) (running : aspis_core.field.QM31),
      Parser.packedBufferedParsePath proof source ∧ Parser.abstractPackedParsed proof source=parsed ∧
      r1_semantic.verify_unobserved (dig H) pub source.1.semantic ()=.ok (.Ok sem) ∧
      verifier.Prepared.new (dig H) sem source.1 ()
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO)=.ok (.Ok p,g) ∧
      r1_semantic.semantic_rounds (dig H) source.2 t=.ok (.Ok (running,sem.alpha,t1)) ∧
      (SpendDataMap.mapPublic maskEmbed (semanticPublic sp)=SpendDataMap.mapPublic ExactBaseProjection.embed i.decoded) ∧
      (∀ (r : Fin 3) (l : Fin 29), maskEmbed (absQM31 (arrayAt (arrayAt sem.claims r) l))=i.data.Y ⟨r.val,by have := r.isLt; omega⟩ l) ∧
      (∀ l : Fin 29, maskEmbed (absQM31 (arrayAt sem.extra l))=i.data.Y 3 l) ∧
      maskEmbed (absQM31 running)=
R0P.Mask.terminalZ (R0P.Mask.maskClaimsR0 AspisR1.ConcretePackBasis.basis)
          (AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic sp))
          (maskEmbed (absQM31 sem.challenges.lambda)) (maskEmbed (absQM31 sem.challenges.chi))
          (maskEmbed (absQM31 sem.challenges.theta)) (maskEmbed (absQM31 sem.challenges.mu)) (maskEmbed (absQM31 sem.challenges.eta))
          (fun j => maskEmbed (absQM31 (arrayAt sem.challenges.zc j))) AspisR1.ConcretePackBasis.basis
          (fun r j => maskEmbed (absQM31 (arrayAt (arrayAt sem.claims r) j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.extra j)))
          (fun j => maskEmbed (absQM31 (arrayAt sem.alpha j))) := by
  obtain ⟨source,sem,hsource,ha,hverify,hn,canon,claims,extra⟩ :=
    source_semantic_claims ContractNe D X pub proof H mpub parsed p g q i source sem hpub hp hsource ha hverify hn hq hi
  obtain ⟨initial,t,hbegin,hfinish,_⟩ := packed_begin_record_values ContractNe H pub mpub proof source sem hpub hsource hverify
  obtain ⟨clambda,cchi,ctheta,czc,cmu,ceta⟩ := begin_challenge_canonical H source.2 initial t sem.challenges hbegin
  have hp : ∃ sp, r0.Public.semantic pub=.ok sp := by
    as_aux_lemma => cases pub <;> exact ⟨_,rfl⟩
  obtain ⟨sp,hsp⟩ := hp
  have decoded := (input_fields _ _ _ _ hi).1.1
  rw [take33_transcript40,transcript_statement] at decoded
  obtain ⟨ca,cw,epub⟩ := public_semantic_projection pub mpub sp i.decoded hpub hsp decoded
  obtain ⟨can,cn,crecip,cchange,cf,croot,cf2⟩ := public_semantic_input_canonical pub mpub sp hpub hsp
  have cc : ∀ r j, CanonQM31 (arrayAt (arrayAt sem.claims r) j) := by
    as_aux_lemma => simpa only [arrayAt,Relation.arrayAt] using canon.1
  have ce : ∀ j, CanonQM31 (arrayAt sem.extra j) := by
    as_aux_lemma => simpa only [arrayAt,Relation.arrayAt] using canon.2.1
  obtain ⟨running,t1,hr,eterm⟩ := verify_finish_masked_model ContractMap ContractClone H pub source.2 t
    sem.challenges sem sp hsp cc ce ctheta cmu ceta czc ca cw
    (SemBFact_public_digest_packed sp hsp can cn crecip cchange cf croot cf2)
    (SemBFact_evaluate_with_selectors sp hsp sem.challenges.lambda sem.challenges.chi clambda cchi) hfinish
  exact ⟨source,sem,sp,t,t1,running,hsource,ha,hverify,hn,hr,epub,claims,extra,eterm⟩
#print axioms source_finish_model
end AspisRefine.Messages
end
