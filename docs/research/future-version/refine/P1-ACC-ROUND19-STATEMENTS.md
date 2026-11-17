# Round 19 complete source statements

The final compiled audit prints the unelided elaborated signatures and all target definitions; see P1-ACC-ROUND19-AXIOMS.json. Complete committed source follows, including definitions and each proof. This file is an inventory, not a new proof.

## AspisPaymentRuntimeJoin19

- `docs/research/future-version/lean/refine/AspisPaymentRuntimeJoin19.lean:11` — `theorem return_last_of_setter_suffix`
- `docs/research/future-version/lean/refine/AspisPaymentRuntimeJoin19.lean:28` — `theorem runtime_join_of_setter_suffix`

```lean
import AspisPaymentRuntimeTargets

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std

/-- RETURN-LAST is discharged by the exact remaining RETURN-SUFFIX row and
the atomic form-5 row. No claim about a validator trace follows merely from
the pure source setter returning ok. -/
theorem return_last_of_setter_suffix
    (dc : DataCells) (lc : LamportCells) (selected : solana_pubkey.Pubkey)
    (writes : InvocationWrites)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (suffix : Targets.SetterSuffix dc lc selected writes setWrites) :
    Targets.ReturnLast dc lc selected writes := by
  intro ix infos bytes call hid hp h
  obtain ⟨prior,ht⟩ := suffix ix infos bytes call hid hp h
  obtain ⟨data,hbytes,hset⟩ := payment_form5_write setWrites form5 ix.program_id
    (paymentCpiEntry dc lc infos) ix.data.slice bytes hp h
  refine ⟨prior,data,hbytes,?_⟩
  rw [ht,hset]
  simp only [bind_ok]

/-- The successful source call's bytes are visible through the actual
form-6 boundary, conditional on the precisely named final-suffix row. -/
theorem runtime_join_of_setter_suffix
    (dc : DataCells) (lc : LamportCells) (selected : solana_pubkey.Pubkey)
    (writes : InvocationWrites)
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (suffix : Targets.SetterSuffix dc lc selected writes setWrites)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (bytes : Array U8 792#usize) (call : Targets.PaymentCall ix infos)
    (hid : ix.program_id = selected)
    (hp : AspisX1.r1_pool_adapter.process ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction ix.program_id
      (paymentCpiEntry dc lc infos) ix.data.slice = .ok (.Ok ())) :
    ∃ data, data.slice.val = bytes.val ∧
      AspisX2.account_write.invoke_for_return_data_v1 ix infos =
        .ok (.Ok (some (ix.program_id,data))) ∧
      ConcreteVerifierAccepts dc lc ix infos (some (ix.program_id,data)) := by
  obtain ⟨prior,ht⟩ := suffix ix infos bytes call hid hp h
  exact payment_runtime_from_forms dc lc writes form6 setWrites form5 ix infos prior bytes hp h ht

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @return_last_of_setter_suffix
#print axioms return_last_of_setter_suffix
#check @runtime_join_of_setter_suffix
#print axioms runtime_join_of_setter_suffix
end AspisRefine.Payment
end
```

## AspisPaymentExperiment19

- `docs/research/future-version/lean/refine/AspisPaymentExperiment19.lean:13` — `structure PaymentRun19 where`
- `docs/research/future-version/lean/refine/AspisPaymentExperiment19.lean:24` — `def HandlerSuccess19 (r : PaymentRun19) : Prop :=`
- `docs/research/future-version/lean/refine/AspisPaymentExperiment19.lean:32` — `def RunContext19 (dc : DataCells) (lc : LamportCells)`
- `docs/research/future-version/lean/refine/AspisPaymentExperiment19.lean:48` — `theorem handler_context19`
- `docs/research/future-version/lean/refine/AspisPaymentExperiment19.lean:74` — `def runContext19 (dc : DataCells) (lc : LamportCells) (r : PaymentRun19)`
- `docs/research/future-version/lean/refine/AspisPaymentExperiment19.lean:78` — `theorem run_context19_spec`
- `docs/research/future-version/lean/refine/AspisPaymentExperiment19.lean:90` — `theorem run_context19_accepts (dc : DataCells) (lc : LamportCells)`

```lean
import AspisPaymentRuntimeJoin19
import AspisPoolPaymentBridge
import AspisPaymentTransport

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisRefine.Pool AspisRefine.Stage2
open AspisX2
attribute [local instance] Classical.propDecidable

/-- Data only: the arguments/results of the pinned public Pool handler. -/
structure PaymentRun19 where
  program : solana_pubkey.Pubkey
  accounts : Slice solana_account_info.AccountInfo
  data : Slice U8
  slot : U64
  rent : solana_rent.Rent
  before : processor.SolanaPoolCpiRuntimeV1
  after : processor.SolanaPoolCpiRuntimeV1

/-- Successful public handler, including its final writes. This is a source
observable, not a definition of physical token settlement. -/
def HandlerSuccess19 (r : PaymentRun19) : Prop :=
  pair_forest.process_pair_forest_terminal_v1
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    r.program r.accounts r.data r.slot r.rent r.before = .ok (.Ok (),r.after)

/-- Source-compatible context candidates. The request image is retained.
No model verdict,
extraction fact or probability bound occurs in this relation. -/
def RunContext19 (dc : DataCells) (lc : LamportCells)
    (r : PaymentRun19) (c : EntryContext) : Prop :=
  ∃ inputs layout verified hostOut ix infos returned owned current bytes requestBytes,
    pair_forest.load_terminal_inputs_v1 r.program r.accounts r.data = .ok (.Ok inputs) ∧
    pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      r.program r.accounts inputs layout r.slot () = .ok (.Ok verified,hostOut) ∧
    payoutEncode inputs.request (requestPayout inputs.request) = some requestBytes ∧
    ix.data.slice.val = requestBytes.val ∧
    ConcreteVerifierAccepts dc lc ix infos returned ∧
    paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned,current) ∧
    AspisX1.r1_pool_adapter.owned.stage2_owned ix.program_id owned ix.data.slice current =
      .ok (.Ok bytes) ∧ c = ⟨ix.program_id,owned,ix.data.slice,current⟩

/-- The source-to-entry acceptance step is proved, rather than placed in the
experiment hypothesis. The concrete form-6 interpretation is still a target. -/
theorem handler_context19
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (r : PaymentRun19) (h : HandlerSuccess19 r) :
    ∃ c, RunContext19 dc lc r c := by
  obtain ⟨hostOut,hh⟩ := terminal_process_call
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    r.program r.accounts r.data r.slot r.rent r.before r.after h
  obtain ⟨inputs,layout,marker,plan,created,rt1,rt2,host1,verified,master,image,
    hload,hprepare,hverify,hmaster,hsettle,himage,hwrite⟩ := terminal_handler_calls
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      r.program r.accounts r.data r.slot r.rent r.before r.after () hostOut hh
  obtain ⟨b,selected,metas,infos,sent,returned,common,statement,he,hd,hbytes,ha,hst,hresult⟩ :=
    terminal_verifier_accepts (ConcreteVerifierAccepts dc lc) response boundary eqContract neContract
      r.program r.accounts inputs layout r.slot () host1 verified hverify
  obtain ⟨owned,current,bytes,resultData,hs,ho,hp,hentry,hr,hb⟩ := ha
  exact ⟨⟨selected,owned,sent.slice,current⟩,inputs,layout,verified,host1,
    ⟨selected,metas,sent⟩,infos,some (selected,returned),owned,current,bytes,b,
    hload,hverify,he,hbytes,⟨owned,current,bytes,resultData,hs,ho,hp,hentry,hr,hb⟩,hs,ho,rfl⟩

/-- Choose only among contexts of THIS run; fallback is used off that domain.
This introduces no conditioning of the oracle distribution. -/
def runContext19 (dc : DataCells) (lc : LamportCells) (r : PaymentRun19)
    (fallback : EntryContext) : EntryContext :=
  if h : ∃ c, RunContext19 dc lc r c then Classical.choose h else fallback

 theorem run_context19_spec
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (r : PaymentRun19) (fallback : EntryContext) (h : HandlerSuccess19 r) :
    RunContext19 dc lc r (runContext19 dc lc r fallback) := by
  have he := handler_context19 dc lc response boundary eqContract neContract r h
  simp only [runContext19,dite_eq_left he]
  exact Classical.choose_spec he

 theorem run_context19_accepts (dc : DataCells) (lc : LamportCells)
    (r : PaymentRun19) (c : EntryContext) (h : RunContext19 dc lc r c) :
    ∃ bytes, AspisX1.r1_pool_adapter.owned.stage2_owned
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok bytes) := by
  obtain ⟨inputs,layout,verified,hostOut,ix,infos,returned,owned,current,bytes,requestBytes,
    hload,hverify,he,hbytes,ha,hs,ho,rfl⟩ := h
  exact ⟨bytes,ho⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @handler_context19
#print axioms handler_context19
#check @run_context19_spec
#print axioms run_context19_spec
#check @run_context19_accepts
#print axioms run_context19_accepts
end AspisRefine.Payment
end
```

## AspisPaymentFailureBound19

- `docs/research/future-version/lean/refine/AspisPaymentFailureBound19.lean:19` — `def poolJoinLoss19 : ℚ := 0`
- `docs/research/future-version/lean/refine/AspisPaymentFailureBound19.lean:25` — `def payWithoutExtraction19`
- `docs/research/future-version/lean/refine/AspisPaymentFailureBound19.lean:36` — `theorem payment_extractor_statement19`
- `docs/research/future-version/lean/refine/AspisPaymentFailureBound19.lean:53` — `theorem payout_without_extraction_bound19`

```lean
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
```

## AspisPaymentPhysicalEvent19

- `docs/research/future-version/lean/refine/AspisPaymentPhysicalEvent19.lean:21` — `def physicalPayout19`

```lean
import AspisPoolPhysicalFrame
import AspisPaymentConcrete

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pool AspisX2 AspisR1

/-- Physical token payout observation, independent of verifier acceptance.
`committed`, `statementAt`, `vault`, `before` and `after` are observations of
one execution, not alternate implementations of the token program. Their
identification with the native call is an explicit runtime target in the
bound. Failed/rolled-back transactions do not satisfy this event.

For the observed statement x, the named vault loses amount and the account
constructed from destination gains the same amount. Both accounts retain the
same token mint. Account data is read from the physical pre/post states. -/
def physicalPayout19
    (committed : (Bytes → State) → Bool)
    (statementAt : (Bytes → State) → LiteralTranscript.Public)
    (vault : (Bytes → State) → solana_pubkey.Pubkey)
    (before after : (Bytes → State) → PhysicalAccountState)
    (H : Bytes → State) (x : LiteralTranscript.Public) (amount : Nat)
    (destination : AspisRefine.Adapter.Address) : Prop :=
  committed H = true ∧ statementAt H = x ∧ 0 < amount ∧
  ∃ destinationKey v0 d0 v1 d1,
    AspisX2.solana_pubkey.Pubkey.new_from_array destination = .ok destinationKey ∧
    destinationKey ≠ vault H ∧
    AspisX2.vault.parse_legacy_token_account_v1
      ((before H (vault H)).copied_data.deref) = .ok (.Ok v0) ∧
    AspisX2.vault.parse_legacy_token_account_v1
      ((before H destinationKey).copied_data.deref) = .ok (.Ok d0) ∧
    AspisX2.vault.parse_legacy_token_account_v1
      ((after H (vault H)).copied_data.deref) = .ok (.Ok v1) ∧
    AspisX2.vault.parse_legacy_token_account_v1
      ((after H destinationKey).copied_data.deref) = .ok (.Ok d1) ∧
    v0.mint = d0.mint ∧ v1.mint = v0.mint ∧ d1.mint = d0.mint ∧
    v1.amount.val + amount = v0.amount.val ∧
    d1.amount.val = d0.amount.val + amount

#print axioms physicalPayout19
end AspisRefine.Payment
end
```

## AspisPaymentReleaseRows19

- `docs/research/future-version/lean/refine/AspisPaymentReleaseRows19.lean:10` — `def CanonicalVault19 (program pool vault authority : solana_pubkey.Pubkey) : Prop :=`
- `docs/research/future-version/lean/refine/AspisPaymentReleaseRows19.lean:18` — `def PoolHistoryCreation19`
- `docs/research/future-version/lean/refine/AspisPaymentReleaseRows19.lean:26` — `def PoolHistoryAuthority19 (deployed : String → Prop)`
- `docs/research/future-version/lean/refine/AspisPaymentReleaseRows19.lean:32` — `def PoolHistoryPrestate19 (program : solana_pubkey.Pubkey)`
- `docs/research/future-version/lean/refine/AspisPaymentReleaseRows19.lean:38` — `def PoolUpgradeAuthority19`
- `docs/research/future-version/lean/refine/AspisPaymentReleaseRows19.lean:45` — `def PoolImageAt19 (imageHash : solana_pubkey.Pubkey → U64 → String)`

```lean
import AspisPoolDirectoryScope
import AspisPaymentRuntimeTargets

set_option autoImplicit false
namespace AspisRefine.Payment.Targets
open Aeneas Aeneas.Std

/-- Canonical addresses computed by the PIN source's find_program_address
helpers. This is an address property, not DirectoryPolicyAt or payment. -/
def CanonicalVault19 (program pool vault authority : solana_pubkey.Pubkey) : Prop :=
  ∃ vaultBump authorityBump,
    AspisX2.vault.pool_v1_vault_token_account_address program pool = .ok (vault,vaultBump) ∧
    AspisX2.vault.pool_v1_vault_authority_address program pool = .ok (authority,authorityBump)

/-- PoolHistoryCanonical, creation part. `deployed` ranges over EVERY image
that has ever run at this Pool id. `creates` describes those images' creation
behaviour, not just calls in the current instruction or only the pin image. -/
def PoolHistoryCreation19
    (program : solana_pubkey.Pubkey) (deployed : String → Prop)
    (creates : String → solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop) : Prop :=
  ∀ image, deployed image → ∀ pool vault authority, creates image pool vault authority →
    CanonicalVault19 program pool vault authority

/-- Separate history part: no deployed image changes an initialized vault's
recorded authority. SDK/SPL authority preservation is not proved here. -/
def PoolHistoryAuthority19 (deployed : String → Prop)
    (changes : String → solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop) : Prop :=
  ∀ image, deployed image → ∀ vault old new, changes image vault old new → new = old

/-- Separate initial-state part, excluding noncanonical initialized vaults
before the recorded creation history. This is not supplied by today's ELF. -/
def PoolHistoryPrestate19 (program : solana_pubkey.Pubkey)
    (preexists : solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop) : Prop :=
  ∀ pool vault authority, preexists pool vault authority → CanonicalVault19 program pool vault authority

/-- PoolUpgradeAuthority remains a trust row. This is separate from the
VERIFIER's V2 registry NONE check, which was proved in Round 18. -/
def PoolUpgradeAuthority19
    (authorityAt : solana_pubkey.Pubkey → U64 → Option solana_pubkey.Pubkey)
    (trusted : solana_pubkey.Pubkey → Bool) (program : solana_pubkey.Pubkey) : Prop :=
  ∀ slot, authorityAt program slot = none ∨
    ∃ key, authorityAt program slot = some key ∧ trusted key = true

/-- PIN Pool deployment item; distinct from the frozen devnet image. -/
def PoolImageAt19 (imageHash : solana_pubkey.Pubkey → U64 → String)
    (program : solana_pubkey.Pubkey) (slot : U64) : Prop :=
  imageHash program slot = "ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e"

#print axioms CanonicalVault19
#print axioms PoolHistoryCreation19
#print axioms PoolHistoryAuthority19
#print axioms PoolHistoryPrestate19
#print axioms PoolUpgradeAuthority19
#print axioms PoolImageAt19
end AspisRefine.Payment.Targets
```

## AspisPaymentPhysicalBound19

- `docs/research/future-version/lean/refine/AspisPaymentPhysicalBound19.lean:27` — `theorem physical_payout_without_extraction_bound19`

```lean
import AspisPaymentFailureBound19
import AspisPaymentPhysicalEvent19
import AspisPaymentReleaseRows19
import AspisPaymentProcess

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

/-- One inequality for committed physical payout (amount,destination) for
statement x with no witness extracted in the SAME recorded experiment.
All runtime, deployment, compute and experiment-image hypotheses are printed
in full below. In particular payoutEntry, payoutFields, statementImage and
inputImage are open observation/refinement rows, not cryptographic errors.
This is conditional composition, not evidence that those rows hold at release.
The source theorem does not establish custody, campaign security or availability. -/
theorem physical_payout_without_extraction_bound19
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
    (committed : (Bytes → State) → Bool)
    (statementAt : (Bytes → State) → LiteralTranscript.Public)
    (vault : (Bytes → State) → solana_pubkey.Pubkey)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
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
    (idImage : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination → Targets.VerifierImageAt imageHash
      (runContext19 dc lc (run H) fallback).program_id (run H).slot)
    (computeUnits : (Bytes → State) → Nat) (computeBudget : Nat)
    (cu : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination → computeUnits H ≤ computeBudget)
    (cellBytes : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (s2Borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (s2Deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (poolBorrow : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination →
      AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
        (fun key => (before H key).copied_data.deref))
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (createExecute : AspisX2.SignedCopyOneSemantics)
    (createPost : AspisX2.SignedInvocationPostState)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute createPost)
    (unsignedPost : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame createPost)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute createPost)
    (verifierPost : AspisX2.InvocationPostState)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (AspisRefine.Pool.verifierInvocation (ConcreteVerifierAccepts dc lc) response) verifierPost)
    (settleExecute : AspisX2.SignedCopyTwoSemantics)
    (settlementPost : AspisX2.SignedInvocationPostState)
    (settleBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo settleExecute)
    (settleVisible : ∀ state, AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData settleExecute
      (AspisRefine.Pool.physicalPostData settlementPost state))
    (settleFrame : AspisContracts.RuntimeCpi.poolFrame settleExecute settlementPost)
    (writePost : AspisX2.WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (poolExecute : (Bytes → State) → Result
      (core.result.Result Unit AspisX2.solana_program_error.ProgramError × AspisX2.processor.SolanaPoolCpiRuntimeV1))
    (poolPinnedExecution : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination →
      poolExecute H = AspisX2.pair_forest.process_pair_forest_terminal_v1
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        (run H).program (run H).accounts (run H).data (run H).slot (run H).rent (run H).before)
    (filteredBoundaryAt : ∀ H, Targets.FilteredBoundaryAt dc lc
      (runContext19 dc lc (run H) fallback).program_id response)
    (sharedIdentity : solana_pubkey.Pubkey → AspisX2.aspis_statement.pool_v1.format.PoolIdentityV1)
    (sharedHints : solana_pubkey.Pubkey → AspisX2.vault.VaultBumpHintsV1)
    (masterFallback : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (directoryPolicy : ∀ H inputs master vh,
      AspisX2.pair_forest.load_terminal_inputs_v1 (run H).program (run H).accounts (run H).data =
        .ok (.Ok inputs) →
      Slice.index_usize (run H).accounts 0#usize = .ok master →
      AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh →
      AspisRefine.Pool.DirectoryPolicyAt sharedIdentity
        (fun key => (AspisRefine.Pool.masterDirectory
          (fun key => (before H key).copied_data.deref) masterFallback key).identity)
        sharedHints (fun _ => vh) master.key)
    (deployed : String → Prop)
    (creates changes : String → solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop)
    (preexists : solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop)
    (poolHistoryCreation : ∀ H, Targets.PoolHistoryCreation19 (run H).program deployed creates)
    (poolHistoryAuthority : Targets.PoolHistoryAuthority19 deployed changes)
    (poolHistoryPrestate : ∀ H, Targets.PoolHistoryPrestate19 (run H).program preexists)
    (authorityAt : solana_pubkey.Pubkey → U64 → Option solana_pubkey.Pubkey)
    (trustedPoolAuthority : solana_pubkey.Pubkey → Bool)
    (poolUpgradeAuthority : ∀ H, Targets.PoolUpgradeAuthority19 authorityAt trustedPoolAuthority (run H).program)
    (poolImageAt : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination →
      Targets.PoolImageAt19 imageHash (run H).program (run H).slot)
    (payoutEntry : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination → HandlerSuccess19 (run H))
    (payoutFields : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination → ∃ inputs pub,
      AspisX2.pair_forest.load_terminal_inputs_v1
        (run H).program (run H).accounts (run H).data = .ok (.Ok inputs) ∧
      inputs.request.public = .Withdrawal pub ∧
      pub.amount.val = amount ∧ pub.destination_token_account = destination)
    (statementImage : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination → (eval H P).2.statement = x)
    (runtimeDigest : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination →
      AspisContracts.RuntimeSha256Value.digest H)
    (inputImage : ∀ H o, (physicalPayout19 committed statementAt vault before after) H x amount destination →
      observed (AspisRefine.dig H) (runContext19 dc lc (run H) fallback) = .ok (.Ok o) →
      InputImage o.2.1 o.2.2.1 (eval H P).2) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        indicator (payWithoutExtraction19 (physicalPayout19 committed statementAt vault before after) D P
          (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)
          x amount destination coins))) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 + poolJoinLoss19 := by
  exact payout_without_extraction_bound19 D X ContractNe ContractMap ContractAny
    ContractUnwrap ContractReserve ContractClone P Q hq g
    (physicalPayout19 committed statementAt vault before after) x amount destination
    run fallback dc lc response boundary eqContract neContract enter entryReconstruction
    entryBorrowDomain execute pinnedExecution writes form6 setWrites form5 setterSuffix
    imageHash idImage computeUnits computeBudget cu payoutEntry payoutFields statementImage
    runtimeDigest inputImage

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.piBinderNames true
#check @physical_payout_without_extraction_bound19
#print axioms physical_payout_without_extraction_bound19
end AspisRefine.Payment
end
```

## AspisPaymentRound19Audit


```lean
import AspisPaymentPhysicalBound19

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.piBinderNames true

#check @AspisRefine.Payment.return_last_of_setter_suffix
#print axioms AspisRefine.Payment.return_last_of_setter_suffix
#check @AspisRefine.Payment.runtime_join_of_setter_suffix
#print axioms AspisRefine.Payment.runtime_join_of_setter_suffix
#check @AspisRefine.Payment.handler_context19
#print axioms AspisRefine.Payment.handler_context19
#check @AspisRefine.Payment.run_context19_spec
#print axioms AspisRefine.Payment.run_context19_spec
#check @AspisRefine.Payment.run_context19_accepts
#print axioms AspisRefine.Payment.run_context19_accepts
#check @AspisRefine.Payment.payment_extractor_statement19
#print axioms AspisRefine.Payment.payment_extractor_statement19
#check @AspisRefine.Payment.payout_without_extraction_bound19
#print axioms AspisRefine.Payment.payout_without_extraction_bound19
#check @AspisRefine.Payment.physical_payout_without_extraction_bound19
#print axioms AspisRefine.Payment.physical_payout_without_extraction_bound19
#print AspisRefine.Payment.physicalPayout19
#print AspisRefine.Payment.payWithoutExtraction19
#print AspisRefine.Payment.RunContext19
#print AspisRefine.Payment.Targets.EntryReconstruction
#print AspisRefine.Payment.Targets.EntryBorrowDomain
#print AspisRefine.Payment.Targets.SetterSuffix
#print AspisRefine.Payment.Targets.ReturnLast

#print AspisRefine.Payment.Targets.CanonicalVault19
#print AspisRefine.Payment.Targets.PoolHistoryCreation19
#print AspisRefine.Payment.Targets.PoolHistoryAuthority19
#print AspisRefine.Payment.Targets.PoolHistoryPrestate19
#print AspisRefine.Payment.Targets.PoolUpgradeAuthority19
#print AspisRefine.Payment.Targets.PoolImageAt19
```
