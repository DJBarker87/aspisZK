import AspisStage2TransportOCASix

/-! Exact Rust KS bound specialized to the transported RR query budget.
This is not yet the equality/coupling from the programmed RR ideal law. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Stage2.RRKS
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
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)

include D X hsem ContractNe ContractMap ContractAny ContractUnwrap ContractReserve


/-- c_P includes honest sampling/rejected work; c_S includes every simulator
read and programming materialization. Their source maxima remain open. -/
def transportedBudget (Q_H Q_P c_P c_S : Nat) : Nat := Q_H + Q_P*(c_P+c_S)

def epsilonKS (Q : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (Q+1111) +
    ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
      1/(2:ℚ)^126 + 1/(2:ℚ)^454

/-- All five library contracts and hsem remain explicit. hq must apply to
this combined P, not to A alone. The probability on the left is the original
length-domain Rust failure experiment, including query-scan failure. -/
theorem rust_KS_at_transported_budget (P : Prover) (Q_H Q_P c_P c_S : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ transportedBudget Q_H Q_P c_P c_S)
    (c : EntryContext) (g : Bytes → State) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      Transport.rustFailureMass RustAccepts c D P
        (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) +
      QueryScanModelFailure.failureProbability (2^18) ≤
        epsilonKS (transportedBudget Q_H Q_P c_P c_S) :=
  rust_failure_bound_oca_six D X hsem ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve P (transportedBudget Q_H Q_P c_P c_S) hq c g

#check @rust_KS_at_transported_budget
#print axioms rust_KS_at_transported_budget
end AspisRefine.Stage2.RRKS
end
