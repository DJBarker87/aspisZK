import AspisAcceptanceJoinOCA
import AspisStage2TransportOC
import AspisJoinCollisionImage
import AspisCollisionTransport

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
        FirstFoldEndpointOCA H parsed openings p g geometry i.data q (SelectedChallengeMap.rhoOf i.rho))
    (hsecond : ∀ pub proof H, ∀ mpub parsed p g q i, Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
        SecondFoldEndpointOCA H parsed openings p.queries p.rho p.alpha g geometry .NONE i.data q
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

section
include D X hpublic hsem hfirst hsecond hweights hfinal hmerkle Contract_sliceArrayNe
theorem rust_refines_offCollision_oca : ∀ c H input, RustAccepts c H input → ¬ Bad D X c H input → Transport.ModelAccepts D H input := by
  intro c H input ha clean
  obtain ⟨pub,proof,hpre,haccept,himage⟩ := rust_accepts_cut c H input ha
  obtain ⟨mpub,parsed,hpub,hparsed,hdetails⟩ := acceptance_join_oca D X pub proof H
    (hpublic pub) (hsem pub proof H) (hfirst pub proof H) (hsecond pub proof H)
    (hweights pub proof H) (hfinal pub proof H) (hmerkle pub proof H)
    Contract_sliceArrayNe (by
      intro mpub parsed q hpub hp hq hb
      obtain ⟨mpub',parsed',hpub',hp',stored,statement,_⟩ := himage
      have ep : mpub' = mpub := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
      apply clean
      refine ⟨parsed,q,?_,?_,hb⟩
      · simpa only [stored] using hp
      · simpa only [stored,statement,ep] using hq) hpre haccept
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

end

section
include D X hpublic hsem hfirst hsecond hweights hfinal hmerkle Contract_sliceArrayNe
/-- The unchanged bound40P RHS, for an arbitrary oracle-dependent entry context. -/
theorem rust_failure_bound_oca (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (ctx : (Bytes → State) → EntryContext) (g : Bytes → State) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      Transport.rustFailureMass RustAccepts
        (ctx (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) D P
        (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 :=
  Collision.failure_bound_offCollision RustAccepts (Bad D X) D P Q hq
    (rust_refines_offCollision_oca D X hpublic hsem hfirst hsecond hweights hfinal hmerkle Contract_sliceArrayNe)
    (covered D X hpublic hsem hmerkle Contract_sliceArrayNe P Q hq) ctx g

end

#print axioms rust_refines_offCollision_oca
#print axioms rust_failure_bound_oca
end AspisRefine.Stage2
end
