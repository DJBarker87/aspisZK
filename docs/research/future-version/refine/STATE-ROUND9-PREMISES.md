# STATE round 9 — premise definitions

Status: target not yet established.

All contracts below are reused adopted SDK/runtime/WRITE contracts, with their original definitions unchanged. They are hypotheses about the same primitive interpretations as in P1-ACC round 33. They are not axioms installed by this round. The formulas in the typed #check outputs identify each instantiation. RuntimeFaithfulPool6 is adopted but not used by these source/log results; RuntimeAtomic6 and EntryOwner8 are named **unadopted** hypotheses, unused here. RUNTIME-CUSTODY21 is adopted in prose (OWNER-DECISIONS item 6), but no signer-origin projection or seeded-address signing exclusion is added.

## AspisContracts.AccountWriteBoundary.poolWriteData — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/AccountWriteBoundary_poolWriteData.lean`.

```lean
import AspisX2.Funs

/-! AccountWriteBoundary (RuntimePersistence), trust rows 2026-11-12,
Pool instantiation table, form 2. Pinned account_write.rs:24-31 copies a
parameter slice at caller-checked bounds. This contract retains all mutable
account fields and the whole address space; it is not a token-model fact.
A concrete execution must supply its boundary occurrence's pre/post states.
The account's key and flags are immutable runtime metadata, not copied fields. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev PhysicalAccountState := solana_pubkey.Pubkey → account_write.AccountCopyV1
abbrev WriteDataPostState := solana_account_info.AccountInfo → Usize → Usize → Slice U8 →
  PhysicalAccountState → PhysicalAccountState

def _root_.AspisContracts.AccountWriteBoundary.poolWriteData
    (post : WriteDataPostState) : Prop :=
  ∀ account start stop bytes before,
    start.val ≤ stop.val → stop.val - start.val = bytes.val.length →
    stop.val ≤ (before account.key).copied_data.deref.val.length →
    account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ()) →
    let after := post account start stop bytes before
    (after account.key).copied_owner = (before account.key).copied_owner ∧
    (after account.key).copied_lamports = (before account.key).copied_lamports ∧
    (after account.key).copied_data.deref.val =
      (before account.key).copied_data.deref.val.take start.val ++ bytes.val ++
        (before account.key).copied_data.deref.val.drop stop.val ∧
    ∀ key, key ≠ account.key → after key = before key

#print axioms AspisContracts.AccountWriteBoundary.poolWriteData
end AspisX2
```

## AspisContracts.RuntimeCpi.poolFrame — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_poolFrame.lean`.

```lean
import contracts.AccountWriteBoundary_poolWriteData
import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyTwo

/-! RuntimeCpi, moved-read / writable-set clause, trust rows 2026-11-12,
round 2f: CPI changes no unpassed or read-only account. This is the mutable
account-state projection of that clause. Key and flags stay fixed in the
AccountInfo metadata. No token transfer, SDK instruction builder behaviour,
Aspis plan, or payout-model RowB is assumed by this contract. -/
namespace AspisX2
open Aeneas Aeneas.Std

def instructionWritable (instruction : solana_instruction.Instruction)
    (key : solana_pubkey.Pubkey) : Prop :=
  ∃ am ∈ instruction.accounts.slice.val, am.pubkey = key ∧ am.is_writable = true

abbrev SignedInvocationPostState := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → Slice (Slice (Slice U8)) →
  PhysicalAccountState → PhysicalAccountState

def _root_.AspisContracts.RuntimeCpi.poolFrame
    (execute : SignedCopyTwoSemantics) (post : SignedInvocationPostState) : Prop :=
  ∀ instruction infos seeds first second v d before,
    execute instruction infos seeds first second = .ok (.Ok (v,d)) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos seeds before key = before key

#print axioms AspisContracts.RuntimeCpi.poolFrame
end AspisX2
```

## AspisContracts.RuntimeCpi.poolInvokeFrame — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_poolInvokeFrame.lean`.

```lean
import contracts.RuntimeCpi_RuntimeReturnData_invokeForReturnData
import contracts.RuntimeCpi_poolFrame

/-! RuntimeCpi writable-set clause for the unsigned form-6 invocation. This
is the same runtime frame row as poolFrame, with return data instead of two
account copies. It asserts no verifier, token, directory or handler fact. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev InvocationPostState := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → PhysicalAccountState → PhysicalAccountState

def _root_.AspisContracts.RuntimeCpi.poolInvokeFrame
    (invoke : InvocationSemantics) (post : InvocationPostState) : Prop :=
  ∀ instruction infos initial returned before,
    invoke instruction infos initial = .ok (.Ok returned) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos before key = before key

#print axioms AspisContracts.RuntimeCpi.poolInvokeFrame
end AspisX2
```

## AspisContracts.RuntimeCpi.poolInvokeSignedFrame — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_poolInvokeSignedFrame.lean`.

```lean
import contracts.RuntimeCpi_poolFrame

/-! RuntimeCpi writable-set clause, trust record lines 103,131-132.
Raw invoke_signed success preserves every non-writable account on the supplied
occurrence pre-state; successive calls use the predecessor post-state. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.RuntimeCpi.poolInvokeSignedFrame
    (post : SignedInvocationPostState) : Prop :=
  ∀ instruction infos (seeds : Slice (Slice (Slice U8))) before,
    solana_program.program.invoke_signed instruction infos seeds = .ok (.Ok ()) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos seeds before key = before key

#print axioms AspisContracts.RuntimeCpi.poolInvokeSignedFrame
end AspisX2
```

## AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_poolInvokeUnsignedFrame.lean`.

```lean
import contracts.RuntimeCpi_poolFrame

/-! RuntimeCpi writable-set clause, trust record lines 103,131-132.
Raw invoke success preserves every non-writable account on the supplied
occurrence pre-state; successive calls use the predecessor post-state. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame
    (post : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → PhysicalAccountState → PhysicalAccountState) : Prop :=
  ∀ instruction infos  before,
    solana_program.program.invoke instruction infos = .ok (.Ok ()) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos before key = before key

#print axioms AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame
end AspisX2
```

## AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_RuntimeReturnData_invokeForReturnData.lean`.

```lean
import AspisX2.Funs

/-! RuntimeCpi + RuntimeReturnData, form 6, Pool trust map at research
3dbb6b35d88: account_write::invoke_for_return_data_v1, clear-invoke-get
boundary (decision B, round 2i). Pinned account_write.rs:193-199 clears with
set_return_data(&[]), invokes this instruction with ?, then gets return data.

`invoke` is the runtime's callee execution semantics, including its final
return-data cell and the program id of the setter. The input cell is None:
pre-existing return data cannot survive the boundary. A successful CPI does
not force the final setter to be the top-level callee (nested CPI is possible);
the Pool caller must check the returned attribution against its verifier id.
No Aspis codec, result validation or verifier acceptance property is assumed
by this SDK boundary contract. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev InvocationReturnData := Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)
abbrev InvocationResult := core.result.Result InvocationReturnData solana_program_error.ProgramError
abbrev InvocationSemantics := solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
  InvocationReturnData → Result InvocationResult

def _root_.AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
    (invoke : InvocationSemantics) : Prop :=
  ∀ instruction infos,
    account_write.invoke_for_return_data_v1 instruction infos = invoke instruction infos none

#print axioms AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
end AspisX2
```

## AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean`.

```lean
import contracts.RuntimeCpi_poolFrame

/-! RuntimeCpi + S2TrustedSdkBorrow, form 4 (Pool trust map, research
3dbb6b35d88): one signed invocation, then one named passed account copied by
value. The copy is the refreshed owner/lamports/data. The `before` supplied to
an occurrence is its predecessor's post-state (successive-call clause).
No System instruction behaviour or handler correctness is included here. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev SignedCopyOneSemantics := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → Slice (Slice (Slice U8)) → Usize →
  Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne
    (execute : SignedCopyOneSemantics) : Prop :=
  ∀ instruction infos seeds index,
    account_write.invoke_signed_copy_v1 instruction infos seeds index =
      execute instruction infos seeds index

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState
    (execute : SignedCopyOneSemantics) (post : SignedInvocationPostState) : Prop :=
  ∀ instruction infos seeds index copy account before,
    execute instruction infos seeds index = .ok (.Ok copy) →
    Slice.index_usize infos index = .ok account →
    post instruction infos seeds before account.key = copy

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame
    (execute : SignedCopyOneSemantics) (post : SignedInvocationPostState) : Prop :=
  ∀ instruction infos seeds index copy before,
    execute instruction infos seeds index = .ok (.Ok copy) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos seeds before key = before key

#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame
#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne
#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState
end AspisX2
```

## AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean`.

Full defining file is printed above.

## AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean`.

Full defining file is printed above.

## AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyTwo.lean`.

```lean
import AspisX2.Funs

/-! Pool trust map research 3dbb6b35d88, RuntimeCpi + S2TrustedSdkBorrow,
form 4. account_write.rs:158-190 invokes signed, propagates its error,
then copies owner/lamports/data at `first` and `second`, propagating borrow
errors. `executeAndCopy` denotes precisely that runtime operation, with
refreshed post-CPI account memory; it is not a token-transfer specification.
No amount, mint, destination, or Aspis validation condition is in this row.
The Pool caller proves those checks. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev SignedCopyTwoSemantics := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → Slice (Slice (Slice U8)) →
  Usize → Usize → Result (core.result.Result
    (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo
    (executeAndCopy : SignedCopyTwoSemantics) : Prop :=
  ∀ instruction infos seeds first second,
    account_write.invoke_signed_copy_two_v1 instruction infos seeds first second =
      executeAndCopy instruction infos seeds first second

#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo
end AspisX2
```

## AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/S2TrustedSdkBorrow_poolAccountInfoClone.lean`.

```lean
import AspisX2.Funs

/-! Pool S2TrustedSdkBorrow, AccountInfo Clone. solana-account-info 2.3.0
AccountInfo derives Clone: key/owner references and flags are copied, data
and lamports Rc cells are shared (Rc::clone), not deep copied. Thus the
emitted value is unchanged; the back function is irrelevant to shared reads.
No data-read or token-account assertion is included. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone : Prop :=
  ∀ a b back, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a =
    .ok (b,back) → b = a

#print axioms AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone
end AspisX2
```

## AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/S2TrustedSdkBorrow_poolTryBorrowDataBytes.lean`.

```lean
import AspisX2.Funs

/-! Pool S2TrustedSdkBorrow read side, research 3dbb6b35d88.
`data` interprets the current account data state by address. A successful
shared data borrow and dereference read those bytes. This success-only
contract adds no borrow-success premise, token parsing, or balance condition.
solana-account-info 2.3.0 lib.rs:121-125 uses RefCell::try_borrow; the returned
Ref and Rc clones share the account cell. Apply this to pre-CPI reads, not
to stale cells across a state-changing invocation. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
    (data : solana_pubkey.Pubkey → Slice U8) : Prop :=
  ∀ a guard release bytes,
    solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard,release) →
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
    bytes = data a.key

#print axioms AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
end AspisX2
```

## AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/SdkInstructionBuilders_allocateWithSeedWritable.lean`.

```lean
import contracts.RuntimeCpi_poolFrame

/-! SdkInstructionBuilders, Pool trust map research 3dbb6b35d88.
Success-only writable-set projection of solana-system-interface 1.0.0,
locked at the pin (Cargo.lock checksum 94d7c18c…), src/instruction.rs:1019-1039.
The builder may abort in allocation/serialization. No callee behaviour is
assumed; aliases in its public-key parameters are permitted. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable : Prop :=
  ∀ (account base : solana_pubkey.Pubkey) (seed : Str) (size : U64) (owner : solana_pubkey.Pubkey) (instruction : solana_instruction.Instruction),
    solana_system_interface.instruction.allocate_with_seed account base seed size owner = .ok instruction →
    ∀ key, instructionWritable instruction key → key = account

#print axioms AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable
end AspisX2
```

## AspisContracts.SdkInstructionBuilders.assignWithSeedWritable — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/SdkInstructionBuilders_assignWithSeedWritable.lean`.

```lean
import contracts.RuntimeCpi_poolFrame

/-! SdkInstructionBuilders, Pool trust map research 3dbb6b35d88.
Success-only writable-set projection of solana-system-interface 1.0.0,
locked at the pin (Cargo.lock checksum 94d7c18c…), src/instruction.rs:631-649.
The builder may abort in allocation/serialization. No callee behaviour is
assumed; aliases in its public-key parameters are permitted. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.assignWithSeedWritable : Prop :=
  ∀ (account base : solana_pubkey.Pubkey) (seed : Str) (owner : solana_pubkey.Pubkey) (instruction : solana_instruction.Instruction),
    solana_system_interface.instruction.assign_with_seed account base seed owner = .ok instruction →
    ∀ key, instructionWritable instruction key → key = account

#print axioms AspisContracts.SdkInstructionBuilders.assignWithSeedWritable
end AspisX2
```

## AspisContracts.SdkInstructionBuilders.createWithSeedWritable — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/SdkInstructionBuilders_createWithSeedWritable.lean`.

```lean
import contracts.RuntimeCpi_poolFrame

/-! SdkInstructionBuilders, Pool trust map research 3dbb6b35d88.
Success-only writable-set projection of solana-system-interface 1.0.0,
locked at the pin (Cargo.lock checksum 94d7c18c…), src/instruction.rs:431-456.
The builder may abort in allocation/serialization. No callee behaviour is
assumed; aliases in its public-key parameters are permitted. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.createWithSeedWritable : Prop :=
  ∀ (payer account base : solana_pubkey.Pubkey) (seed : Str) (amount size : U64) (owner : solana_pubkey.Pubkey) (instruction : solana_instruction.Instruction),
    solana_system_interface.instruction.create_account_with_seed payer account base seed amount size owner = .ok instruction →
    ∀ key, instructionWritable instruction key → key = payer ∨ key = account

#print axioms AspisContracts.SdkInstructionBuilders.createWithSeedWritable
end AspisX2
```

## AspisContracts.SdkInstructionBuilders.poolAccountMeta — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/SdkInstructionBuilders_poolAccountMeta.lean`.

```lean
import AspisX2.Funs

/-! Pool SdkInstructionBuilders, solana-instruction 2.3.3 AccountMeta:
new(pubkey,is_signer) sets writable=true; new_readonly sets writable=false.
These are value constructors; no transfer or address property is assumed. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.poolAccountMeta : Prop :=
  (∀ key signer, solana_instruction.account_meta.AccountMeta.new key signer =
    .ok {pubkey := key, is_signer := signer, is_writable := true}) ∧
  (∀ key signer, solana_instruction.account_meta.AccountMeta.new_readonly key signer =
    .ok {pubkey := key, is_signer := signer, is_writable := false})

#print axioms AspisContracts.SdkInstructionBuilders.poolAccountMeta
end AspisX2
```

## AspisContracts.SdkInstructionBuilders.transferWritable — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/SdkInstructionBuilders_transferWritable.lean`.

```lean
import contracts.RuntimeCpi_poolFrame

/-! SdkInstructionBuilders, Pool trust map research 3dbb6b35d88.
Success-only writable-set projection of solana-system-interface 1.0.0,
locked at the pin (Cargo.lock checksum 94d7c18c…), src/instruction.rs:815-820.
The builder may abort in allocation/serialization. No callee behaviour is
assumed; aliases in its public-key parameters are permitted. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.transferWritable : Prop :=
  ∀ (payer account : solana_pubkey.Pubkey) (amount : U64) (instruction : solana_instruction.Instruction),
    solana_system_interface.instruction.transfer payer account amount = .ok instruction →
    ∀ key, instructionWritable instruction key → key = payer ∨ key = account

#print axioms AspisContracts.SdkInstructionBuilders.transferWritable
end AspisX2
```

## AspisContracts.SdkTypeModels.poolPubkeyEq — reused adopted

Source: `docs/research/future-version/lean/refine/contracts/SdkTypeModels_poolPubkeyEq.lean`.

```lean
import AspisX2.Funs

/-! Pool SdkTypeModels (HM-A), Pubkey PartialEq::eq. solana-pubkey 2.4.0
src/lib.rs derives PartialEq for the 32-byte value. The same contract as the
verifier item, resolved inside the Pool namespace for packaging stability. -/
namespace AspisX2
open Aeneas Aeneas.Std Classical
noncomputable section

def _root_.AspisContracts.SdkTypeModels.poolPubkeyEq : Prop :=
  ∀ p q, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq p q = .ok (decide (p = q))

#print axioms AspisContracts.SdkTypeModels.poolPubkeyEq
end
end AspisX2
```

## Local source observations and typed values

`h`, `computed`, `accepted`, `read`, `deref`, `parsed`, `lengthRead`, `fit` and `success` are the literal source-function equalities printed in CHECKS. They select actual successful source evaluations; they are not new runtime rows. Typed arbitrary parameters are instructions, AccountInfos, slices, plans, source runtime states and physical states; they do not assert footprint preservation.

For the root-page helper only, `length : len.val = (before page.key).copied_data.deref.val.length` is an explicit local predecessor-length observation, and `fit` is the successful emitted guard. The complete terminal theorem discharges these observations internally: it takes only the original root-entry borrow row and source success plus the reused P1-ACC primitive contracts, reconstructs the created-marker copy length, proves stability across verifier and settlement, and transports lengths through each WRITE. It takes no created-length shortcut or intermediate-state borrow premise.

`CheckedWrites9` and `AllWriteBounds9` are conclusions of the full terminal theorem. Their use as inputs to generic helper lemmas is ordinary proof composition, not a premise added to the terminal theorem. `ReadToken9` is a witness of the actual borrow/dereference/parse triple, derived from each accepted transfer planner. None assumes that tokens or WRITE targets are disjoint from markers.

`nonsigner_cannot_pay9` takes a local non-signing observation. That observation is NOT derived for an arbitrary existing marker and this helper is NOT the System payer-exclusion theorem. `marker_address_is_seeded9` takes only actual address-constructor success.

The unchanged `ExistingMarker8` selects Pool ownership, nonzero data, physical length 208 and successful marker decode. It contains no canonical-address equation or off-curve fact. `EntryOwner8` remains the named round-8 indexed owner equation; P1-ACC round 34 proposes its symmetric orientation and does not adopt it. No theorem here needs either orientation.
