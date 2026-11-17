import AspisSettlementPayout22
import AspisPaymentFailureBound19

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisRefine.Stage2
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisFuture.StageD
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable
attribute [local irreducible] runContext19 observed

/-- Per-occurrence inequality. Decoded payout fields are derived below. -/
theorem settlement_payout_without_extraction_bound22
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (g : Bytes → State)
    (x : LiteralTranscript.Public) (amount : Nat) (destination : Adapter.Address)
    (run : (Bytes → State) → PaymentRun19) (fallback : EntryContext)
    (tx : (Bytes → State) → Transaction21)
    (atom : AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
    (invoke : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState →
      Bool → Execution21 → Prop)
    (rollback : AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState →
      AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
    (statementAt : (Bytes → State) → LiteralTranscript.Public)
    (vault : (Bytes → State) → solana_pubkey.Pubkey)
    (rootIndex cpiIndex : Nat)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (dc : DataCells) (lc : LamportCells) (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (enter : Targets.ValidatorEntry)
    (entryReconstruction : Targets.EntryReconstruction dc lc enter)
    (entryBorrowDomain : Targets.EntryBorrowDomain dc lc)
    (execute : Targets.ValidatorExecution)
    (pinnedExecution : ∀ H, Targets.PinnedExecution
      (runContext19 dc lc (run H) fallback).program_id execute)
    (writes : InvocationWrites)
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (setterSuffix : ∀ H, Targets.SetterSuffix dc lc
      (runContext19 dc lc (run H) fallback).program_id writes setWrites)
    (imageHash : solana_pubkey.Pubkey → U64 → String)
    (idImage : ∀ H, (settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex) H x amount destination → Targets.VerifierImageAt imageHash
      (runContext19 dc lc (run H) fallback).program_id (run H).slot)
    (computeUnits : (Bytes → State) → Nat) (computeBudget : Nat)
    (cu : ∀ H, (settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex) H x amount destination → computeUnits H ≤ computeBudget)
    (statementImage : ∀ H, (settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex) H x amount destination → (eval H P).2.statement = x)
    (runtimeDigest : ∀ H, (settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex) H x amount destination →
      AspisContracts.RuntimeSha256Value.digest H)
    (inputImage : ∀ H o, (settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex) H x amount destination →
      observed (AspisRefine.dig H) (runContext19 dc lc (run H) fallback) = .ok (.Ok o) →
      InputImage o.2.1 o.2.2.1 (eval H P).2) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        indicator (payWithoutExtraction19 (settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex) D P
          (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)
          x amount destination coins))) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 + poolJoinLoss19 := by
  apply payout_without_extraction_bound19 D X ContractNe ContractMap ContractAny
    ContractUnwrap ContractReserve ContractClone P Q hq g
    (settlementPayout22 atom invoke rollback run tx statementAt vault rootIndex cpiIndex) x amount destination
    run fallback dc lc response boundary eqContract neContract enter entryReconstruction
    entryBorrowDomain execute pinnedExecution writes form6 setWrites form5 setterSuffix
    imageHash idImage computeUnits computeBudget cu
    (fun H hp => committed_source_success21 atom invoke rollback (run H) (tx H) hp.1 hp.2.1)
    (by
      intro H hp
      obtain ⟨_,_,_,ix,accounts,signers,b,a,body,p,infos,seeds,cpiSigners,cb,ca,child,
        hroot,hsource,hchild,hattributed,hvault,ha,hd⟩ := hp
      obtain ⟨inputs,pub,vs,ds,hl,ht,hamount,hdestination,_⟩ :=
        settlement_payout_fields22 eqContract keyBytes (run H) p infos seeds
          hattributed amount destination ha hd
      exact ⟨inputs,pub,hl,ht,hamount,hdestination⟩)
    statementImage runtimeDigest inputImage

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.piBinderNames true
#check @settlement_payout_without_extraction_bound22
#print axioms settlement_payout_without_extraction_bound22
end AspisRefine.Payment
end
