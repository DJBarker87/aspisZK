import AspisStage2TransportOCA
import BindPublicEndpoint
import AspisDigHmerkle
import AspisFinalHfinal
import AspisGeomHweightsProved
import AspisGeomHsecondOCAProved
import AspisFirstFoldEndpointOCA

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
    (hsem : ∀ pub proof H, ∀ mpub parsed,
      Semantic.absPublic pub = .ok (some mpub) →
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed →
      SemEndpoint pub proof H (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40) parsed)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)

include D X hsem ContractAny ContractReserve

/-- Six endpoint families instantiated; semantic refinement remains open. -/
theorem rust_refines_offCollision_oca_six :
    ∀ c H input, RustAccepts c H input → ¬ Bad D X c H input →
      Transport.ModelAccepts D H input :=
  rust_refines_offCollision_oca D X public_endpoint hsem
    (hfirst_oca_proved ContractReserve D X)
    (hsecond_oca_proved D X)
    (hweights_proved D X)
    (hfinal D X)
    (Messages.hmerkle ContractAny D X)

/-- Exact bound40P bound, allowing every entry-context field to depend on H. -/
theorem rust_failure_bound_oca_six_ctx (P : Prover) (Q : Nat)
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
  rust_failure_bound_oca D X public_endpoint hsem
    (hfirst_oca_proved ContractReserve D X)
    (hsecond_oca_proved D X)
    (hweights_proved D X)
    (hfinal D X)
    (Messages.hmerkle ContractAny D X) P Q hq ctx g

/-- Fixed-entry-context specialization with the identical bound40P RHS. -/
theorem rust_failure_bound_oca_six (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (c : EntryContext) (g : Bytes → State) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      Transport.rustFailureMass RustAccepts
        c D P
        (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 :=
  rust_failure_bound_oca_six_ctx D X hsem ContractAny ContractReserve P Q hq (fun _ => c) g

omit ContractReserve in
/-- Every accepted observed entry has its actual byte-preserving model image.
Only the public, semantic and Merkle endpoints are needed for this fact. -/
theorem entry_covered_oca_six (c : EntryContext) (H : Bytes → State) :
    (∃ o, observed (dig H) c = .ok (.Ok o)) ↔ ∃ input, RustAccepts c H input := by
  constructor
  · rintro ⟨o,ho⟩
    obtain ⟨s,pub,proof,hvalid,hpub,hnext⟩ := entry_success (captureFinish (dig H))
      c.program_id c.accounts c.data c.current_slot o ho
    obtain ⟨out,rfl,hfinish⟩ := capture_success (dig H) s pub proof o hnext
    have hpre : PublicPre pub := ⟨s,hvalid,hpub⟩
    have haccept := finish_success (dig H) s pub proof out hfinish
    obtain ⟨mpub,parsed,p,g,q,i,ctx,_⟩ := authentication_join D X pub proof H
      (public_endpoint pub) (hsem pub proof H)
      (Messages.hmerkle ContractAny D X pub proof H)
      hpre haccept
    let image : Input :=
      { stored := codecModelBytes proof
        statement := mpub
        proof := Messages.baseMsgs (codecModelBytes proof) parsed }
    refine ⟨image,(s,pub,proof,out),ho,mpub,parsed,ctx.1,ctx.2.1,rfl,rfl,?_⟩
    intro j hj; rfl
  · rintro ⟨input,o,ho,_⟩; exact ⟨o,ho⟩

/-- Runtime identification is used only here. OCA preserves the all-three-tree
collision alternative; no collision-free runtime execution is assumed. -/
theorem deployed_acceptance_oca_six (c : EntryContext) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (accepted : ∃ out, r1_pool_adapter.owned.stage2_owned
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)) :
    ∃ input, RustAccepts c H input ∧
      (Transport.ModelAccepts D H input ∨ Bad D X c H input) := by
  have observed := (observed_runtime_iff c H runtime).mpr accepted
  obtain ⟨input,ha⟩ := (entry_covered_oca_six D X hsem ContractAny c H).mp observed
  refine ⟨input,ha,?_⟩
  by_cases bad : Bad D X c H input
  · exact Or.inr bad
  · exact Or.inl (rust_refines_offCollision_oca_six D X hsem ContractAny ContractReserve c H input ha bad)

#check @rust_refines_offCollision_oca_six
#print axioms rust_refines_offCollision_oca_six
#check @rust_failure_bound_oca_six_ctx
#print axioms rust_failure_bound_oca_six_ctx
#check @rust_failure_bound_oca_six
#print axioms rust_failure_bound_oca_six
#check @entry_covered_oca_six
#print axioms entry_covered_oca_six
#check @deployed_acceptance_oca_six
#print axioms deployed_acceptance_oca_six
end AspisRefine.Stage2
end
