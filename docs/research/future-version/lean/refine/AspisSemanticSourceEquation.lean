import AspisSemanticSourceTerminal
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_semantic_terminal
/-- The unchanged EquationEndpoint on the buffered source guard’s exact msgsOf transcript.
Every canonicality domain and native call success is derived internally. -/
theorem source_equation_endpoint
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
    R3SemanticRemainingJoins.EquationEndpoint i.decoded
      ((typedRows parsed q (transcript D X mpub (codecModelBytes proof) parsed H 40)).take 33) i.data := by
  intro view claim polys hview hclaim hpolys
  change LiteralOpeningView.read (readRows D X mpub (codecModelBytes proof) parsed H q)=some view at hview
  obtain ⟨source,sem,t,t1,running,ha,hr,et,ea⟩ := source_terminal_values ContractNe ContractMap ContractClone ContractUnwrap
    D X pub proof H SemBFact_public_digest_packed SemBFact_evaluate_with_selectors mpub parsed p g q i source sem hpub hp hsource ha hverify hn hq hi view hview
  have eqs := (semantic_rounds_reader_equations D X mpub proof parsed H source q hp ha
    t t1 running sem.alpha hr view claim polys hview hclaim hpolys).2.2
  rw [et] at eqs
  exact equations_alpha_congr claim (R3SemanticRemainingJoins.terminal i.decoded view i.data)
    (fun j => maskEmbed (absQM31 (arrayAt sem.alpha j)))
    (fun j => (view.semantic.map Prod.snd).getD (15+j.val) 0) polys ea eqs
#print axioms source_equation_endpoint
end AspisRefine.Messages
end
