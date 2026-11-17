import AspisPaymentExperiment19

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

/-- No Pool bad event has been justified. Missing deterministic source,
runtime or deployment proofs are hypotheses, never small probability terms. -/
def poolJoinLoss19 : ℚ := 0

/-- The raw payment observation is kept independent of verifier acceptance.
The extractor, complete recorded run and private coins are exactly those of
rustFailureMass. `statementImage` below is required to identify this as
extraction failure for x. -/
def payWithoutExtraction19
    (pays : (Bytes → State) → LiteralTranscript.Public → Nat → Adapter.Address → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (x : LiteralTranscript.Public) (amount : Nat) (destination : Adapter.Address)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  pays H x amount destination ∧
    RawRecordedPublicSpendExtractorBin.extract (eval H (AspisR33.exp D P)) coins = none

/-- Explicit experiment identification: the extractor run's public statement
is the payment statement. This is a consequence of a statement equality,
not an assumed acceptance or extraction verdict. -/
theorem payment_extractor_statement19
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (x : LiteralTranscript.Public) (same : (eval H P).2.statement = x) :
    (eval H (AspisR33.exp D P)).2.1.1 = x :=
  (Transport.settling_statement D P H).trans same

/-- Conditional payment inequality for a raw payout observation interface.
`payoutEntry` is the still-open physical-payout/public-handler observation
row; it asserts only a native source call, not RustAccepts, event containment,
a model verdict or a probability inequality. `inputImage` is the separate
same-experiment byte/public/proof-message relation. Neither is discharged by
this theorem. The runtime/deployment rows remain separately visible below.
ID-IMAGE is a release deployment item. No verifier upgrade trust row is added:
V2 selection checks NONE (registry_v2_immutable_field, Round 18).

The bound includes only the named zero Pool addition. It does not condition
on a context value, change P's query budget, or resample extractor coins. -/
theorem payout_without_extraction_bound19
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
    (pays : (Bytes → State) → LiteralTranscript.Public → Nat → Adapter.Address → Prop)
    (x : LiteralTranscript.Public) (amount : Nat) (destination : Adapter.Address)
    (run : (Bytes → State) → PaymentRun19) (fallback : EntryContext)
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
    (idImage : ∀ H, pays H x amount destination → Targets.VerifierImageAt imageHash
      (runContext19 dc lc (run H) fallback).program_id (run H).slot)
    (computeUnits : (Bytes → State) → Nat) (computeBudget : Nat)
    (cu : ∀ H, pays H x amount destination → computeUnits H ≤ computeBudget)
    (payoutEntry : ∀ H, pays H x amount destination → HandlerSuccess19 (run H))
    (payoutFields : ∀ H, pays H x amount destination → ∃ inputs pub,
      AspisX2.pair_forest.load_terminal_inputs_v1
        (run H).program (run H).accounts (run H).data = .ok (.Ok inputs) ∧
      inputs.request.public = .Withdrawal pub ∧
      pub.amount.val = amount ∧ pub.destination_token_account = destination)
    (statementImage : ∀ H, pays H x amount destination → (eval H P).2.statement = x)
    (runtimeDigest : ∀ H, pays H x amount destination →
      AspisContracts.RuntimeSha256Value.digest H)
    (inputImage : ∀ H o, pays H x amount destination →
      observed (AspisRefine.dig H) (runContext19 dc lc (run H) fallback) = .ok (.Ok o) →
      InputImage o.2.1 o.2.2.1 (eval H P).2) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        indicator (payWithoutExtraction19 pays D P
          (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)
          x amount destination coins))) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 + poolJoinLoss19 := by
  let ctx := fun H => runContext19 dc lc (run H) fallback
  have inclusion : ∀ H coins, payWithoutExtraction19 pays D P H x amount destination coins →
      RustAccepts (ctx H) H (eval H P).2 ∧
        RawRecordedPublicSpendExtractorBin.extract (eval H (AspisR33.exp D P)) coins = none := by
    intro H coins hp
    obtain ⟨paid,failed⟩ := hp
    have hc := run_context19_spec dc lc response boundary eqContract neContract
      (run H) fallback (payoutEntry H paid)
    have ha := run_context19_accepts dc lc (run H) _ hc
    obtain ⟨o,ho⟩ := (observed_runtime_iff (ctx H) H (runtimeDigest H paid)).mpr ha
    exact ⟨⟨o,ho,inputImage H o paid ho⟩,failed⟩
  have transport :
      mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
        mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
          indicator (payWithoutExtraction19 pays D P
            (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)
            x amount destination coins))) ≤
      mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
        Transport.rustFailureMass RustAccepts
          (ctx (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) D P
          (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) := by
    apply mean_mono
    intro H
    apply mean_mono
    intro coins
    exact indicator_mono (inclusion _ coins)
  have bound := rust_failure_bound_oca_lib_ctx D X ContractNe ContractMap ContractAny
    ContractUnwrap ContractReserve ContractClone P Q hq ctx g
  have scan_nonneg : 0 ≤ QueryScanModelFailure.failureProbability (2^18) := by
    unfold QueryScanModelFailure.failureProbability
    positivity
  simpa only [poolJoinLoss19,add_zero] using
    (le_trans transport (le_trans (le_add_of_nonneg_right scan_nonneg) bound))

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.piBinderNames true
#check @payment_extractor_statement19
#print axioms payment_extractor_statement19
#check @payout_without_extraction_bound19
#print axioms payout_without_extraction_bound19
end AspisRefine.Payment
end
