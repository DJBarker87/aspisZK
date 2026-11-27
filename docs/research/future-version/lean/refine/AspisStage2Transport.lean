import AspisStage2Observed

/-! Conditional stage-2 source-to-model composition and P0-DIG transport.
All seven endpoint families remain explicit hypotheses, in the join's exact
Context/FoldContext/CertificateSlice guarded forms. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Stage2
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open Join
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisFuture.StageD

variable (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
variable
    (hpublic : ∀ pub, PublicEndpoint pub)
    (hsem : ∀ pub proof H, ∀ mpub parsed,
      Semantic.absPublic pub = .ok (some mpub) →
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed →
      SemEndpoint pub proof H (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40) parsed)
    (hfirst : ∀ pub proof H, ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
        FirstFoldEndpoint openings p g geometry i.data q (SelectedChallengeMap.rhoOf i.rho))
    (hsecond : ∀ pub proof H, ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
        SecondFoldEndpoint openings p.queries p.rho p.alpha g geometry .NONE i.data q
          (SelectedChallengeMap.rhoOf i.rho))
    (hweights : ∀ pub proof H, ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      WeightsEndpoint p i.data)
    (hfinal : ∀ pub proof H, ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
      ∀ v, verifier.candidate.one_tx.relation_view proof = .ok (.Ok v) →
      ∀ certificate, CertificateSlice proof certificate → ∀ claim rhs,
        FinalSumcheckEndpoint H p v.final_message certificate claim rhs geometry
          (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))
          i.data q (SelectedChallengeMap.rhoOf i.rho))
    (hmerkle : ∀ pub proof H, ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      MerkleEndpoint pub proof H p parsed q)
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)

include D X hpublic hsem hfirst hsecond hweights hfinal hmerkle Contract_sliceArrayNe

/-- Conditional refinement on all entry contexts, all total H and every model
input related to the observed source inputs. PublicPre is discharged. -/
theorem rust_refines : ∀ c H input, RustAccepts c H input → Transport.ModelAccepts D H input := by
  intro c H input ha
  obtain ⟨pub,proof,hpre,haccept,himage⟩ := rust_accepts_cut c H input ha
  obtain ⟨mpub,parsed,hpub,hparsed,hdetails⟩ := acceptance_join D X pub proof H
    (hpublic pub) (hsem pub proof H) (hfirst pub proof H) (hsecond pub proof H)
    (hweights pub proof H) (hfinal pub proof H) (hmerkle pub proof H)
    Contract_sliceArrayNe hpre haccept
  obtain ⟨mpub',parsed',hpub',hparsed',hstored,hstatement,hsame⟩ := himage
  have ep : mpub' = mpub := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
  have er : parsed' = parsed := Option.some.inj (hparsed'.symm.trans hparsed)
  have hm := details_to_model D X mpub (codecModelBytes proof) parsed H hdetails
  apply (model_accepts_off33 D H input
    { stored := codecModelBytes proof, statement := mpub,
      proof := Messages.msgsOf D X mpub (codecModelBytes proof) parsed H }
    hstored (hstatement.trans ep) ?_).mpr hm
  intro j hj
  change LiteralTranscript.erase (input.proof j) =
    LiteralTranscript.erase (Messages.msgsOf D X mpub (codecModelBytes proof) parsed H j)
  rw [Messages.msgsOf_off33 D X mpub (codecModelBytes proof) parsed H j hj]
  simpa only [er] using hsame j hj

/-- Under the same endpoint hypotheses, every accepted stage-2 entry has a
model input image. Indexing RustAccepts does not discard accepted entries. -/
theorem entry_covered (c : EntryContext) (H : Bytes → State) :
    (∃ o, observed (dig H) c = .ok (.Ok o)) ↔ ∃ input, RustAccepts c H input := by
  constructor
  · rintro ⟨o,ho⟩
    obtain ⟨s,pub,proof,hvalid,hpub,hnext⟩ := entry_success (captureFinish (dig H))
      c.program_id c.accounts c.data c.current_slot o ho
    obtain ⟨out,rfl,hfinish⟩ := capture_success (dig H) s pub proof o hnext
    have hpre : PublicPre pub := ⟨s,hvalid,hpub⟩
    have haccept := finish_success (dig H) s pub proof out hfinish
    obtain ⟨mpub,parsed,hpub,hparsed,_⟩ := acceptance_join D X pub proof H
      (hpublic pub) (hsem pub proof H) (hfirst pub proof H) (hsecond pub proof H)
      (hweights pub proof H) (hfinal pub proof H) (hmerkle pub proof H)
      Contract_sliceArrayNe hpre haccept
    let image : Input :=
      { stored := codecModelBytes proof
        statement := mpub
        proof := Messages.baseMsgs (codecModelBytes proof) parsed }
    refine ⟨image,(s,pub,proof,out),ho,mpub,parsed,hpub,hparsed,rfl,rfl,?_⟩
    intro j hj; rfl
  · rintro ⟨input,o,ho,_⟩; exact ⟨o,ho⟩

/-- Concrete emitted-entry specialization under the named runtime contract.
The existential is only the observed entry's byte-preserving model image. -/
theorem deployed_acceptance (c : EntryContext) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (accepted : ∃ out, r1_pool_adapter.owned.stage2_owned
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)) :
    ∃ input, RustAccepts c H input ∧ Transport.ModelAccepts D H input := by
  have observed := (observed_runtime_iff c H runtime).mpr accepted
  obtain ⟨input,ha⟩ := (entry_covered D X hpublic hsem hfirst hsecond hweights hfinal hmerkle
    Contract_sliceArrayNe c H).mp observed
  exact ⟨input,ha,rust_refines D X hpublic hsem hfirst hsecond hweights hfinal hmerkle
    Contract_sliceArrayNe c H input ha⟩

/-- Rust-level extraction-failure bound with the unchanged model right side.
This does not instantiate or discharge the seven endpoint families. -/
theorem rust_failure_bound (P : Prover) (c : EntryContext) (g : Bytes → State) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      Transport.rustFailureMass RustAccepts c D P
        (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) ≤
      lazyMean (AspisR33.exp D P) (fun _ => none)
        RawRecordedOracleExtractionMassBin.failureMass :=
  Transport.transport RustAccepts D P
    (rust_refines D X hpublic hsem hfirst hsecond hweights hfinal hmerkle Contract_sliceArrayNe) c g

/-- The entry context may depend arbitrarily on the experiment's total oracle.
The mean still ranges over every finite table, without conditioning on context. -/
theorem rust_failure_bound_ctx (P : Prover) (ctx : (Bytes → State) → EntryContext)
    (g : Bytes → State) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      Transport.rustFailureMass RustAccepts
        (ctx (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) D P
        (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) ≤
      lazyMean (AspisR33.exp D P) (fun _ => none)
        RawRecordedOracleExtractionMassBin.failureMass :=
  Transport.transport_ctx RustAccepts D P
    (rust_refines D X hpublic hsem hfirst hsecond hweights hfinal hmerkle Contract_sliceArrayNe)
    ctx g

#print axioms rust_failure_bound_ctx
#print axioms deployed_acceptance
#print axioms entry_covered
#print axioms rust_refines
#print axioms rust_failure_bound
end AspisRefine.Stage2
end
