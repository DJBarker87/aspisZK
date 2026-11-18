# STATE-RAW round 10 — F7 full statements, contracts and proofs

All new elaborated theorem signatures, expanded target predicates, actual source selection and SDK bytes boundary:

```text
def AspisRefine.State.RawForeign10.Rules10 : (pool current : solana_pubkey.Pubkey) →
  AspisRefine.Payment.Execution21 → Prop :=
fun pool current x =>
  AspisRefine.Payment.Execution21.brecOn (motive := fun x => (current : solana_pubkey.Pubkey) → Prop) x
    (AspisRefine.State.RawForeign10.Rules10._f pool) current
AspisRefine.State.RawForeign10.foreign_fold10 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool : solana_pubkey.Pubkey) (e : AspisRefine.Payment.Execution21)
  (valid : AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec e) (current : solana_pubkey.Pubkey)
  (foreign : current ≠ pool) (rules : AspisRefine.State.RawForeign10.Rules10 pool current e)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (marker : AspisRefine.State.RawDesign1.Recorded1 pool e.pre key nf),
  AspisRefine.State.RawDesign1.Recorded1 pool e.post key nf
AspisRefine.State.RawForeign10.f7_same_trace10 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool current : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21)
  (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root) (foreign : current ≠ pool)
  (rules : AspisRefine.State.RawForeign10.Rules10 pool current root) (key : solana_pubkey.Pubkey)
  (nf : AspisRefine.State.RawDesign1.Nullifier1),
  AspisRefine.State.RawDesign1.Recorded1 pool root.pre key nf →
    AspisRefine.State.RawDesign1.Recorded1 pool root.post key nf
AspisRefine.State.RawForeign10.preprocessing_scope10 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system current : solana_pubkey.Pubkey)
  (t : AspisRefine.Payment.Transaction21) (root : AspisRefine.Payment.Execution21)
  (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t) (distinct : pool ≠ system)
  (entry : root.pre = t.entry) (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
  (foreign : current ≠ pool) (rules : AspisRefine.State.RawForeign10.Rules10 pool current root)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (marker : AspisRefine.State.RawDesign1.Recorded1 pool t.before key nf),
  AspisRefine.State.RawDesign1.Recorded1 pool root.post key nf
'AspisRefine.State.RawForeign10.foreign_fold10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawForeign10.f7_same_trace10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawForeign10.preprocessing_scope10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

## Source and axiom ledger

### AspisStateRawForeign10.lean

Source `docs/research/future-version/lean/refine/AspisStateRawForeign10.lean`, SHA256 `7489a6bb24408ace19aca9b562723c706b6c5122c7cc6c7b0593a8ebf6cee384`, attempt `STATE-RAW-r10-AspisStateRawForeign10-1795001083468892000`.

Declarations: `foreign_fold10` :38, `f7_same_trace10` :69, `preprocessing_scope10` :80.

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawDesign1
import RuntimePoolNestedOutcome15

/-! F7: preservation outside a successful Pool scope, on one raw tree.
Rules10 packages only existing adopted primitive/compiler projections at the
same nodes. It contains no marker predicate, endpoint equality or preservation
conclusion. Failed subtrees are retained by Raw6 and skipped by this fold.
RuntimePoolNestedOutcome15 is the compiler-class instance, with F2-R3A evidence;
historical pending labels in its source are superseded by the owner ruling. -/
noncomputable section
namespace AspisRefine.State.RawForeign10
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultCons.Hybrid15
open RawDesign1

/-- The existing rawForeignWrite16 / RuntimeOwnerChange8 atom projections and
nested source-outcome/height observations. The executing program changes at
calls. No Token-specific semantics or exact source-child list is needed. -/
def Rules10 (pool current : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom b a =>
      AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 current pool b a ∧
      (∀ key, (a key).copied_owner ≠ (b key).copied_owner →
        ∃ writable, AspisContracts.RuntimeOwnerChange8 current (b key).copied_owner
          writable (b key).copied_data.deref.val)
  | .seq a b => Rules10 pool current a ∧ Rules10 pool current b
  | .call ix infos signers b a success body =>
      (ix.program_id = pool → ∃ height top,
        processor.runtime_stack_height_v1 = .ok height ∧
        solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ height ≠ top ∧
        AspisContracts.RuntimePoolNestedOutcome15 pool height top
          (.call ix infos signers b a success body)) ∧
      (success = true → ix.program_id ≠ pool → Rules10 pool ix.program_id body)

/-- Structural fold. A Pool call reached outside a Pool scope is nested and
has effective identity by the source gate; a failed foreign call rolls back
without using its tentative body. Successful foreign calls recurse, threading
Raw6's actual endpoints. Marker invariance is derived, never a rules field. -/
theorem foreign_fold10 (writes : Writes6) (exec : Exec6)
    (pool : solana_pubkey.Pubkey) (e : Execution21) (valid : Raw6 writes exec e)
    (current : solana_pubkey.Pubkey) (foreign : current ≠ pool)
    (rules : Rules10 pool current e) (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (marker : Recorded1 pool e.pre key nf) : Recorded1 pool e.post key nf := by
  induction e generalizing current with
  | atom b a =>
      exact foreign_atom_recorded1 current pool b a rules.1 rules.2 foreign key nf marker
  | seq a b ia ib =>
      have first := ia valid.1 current foreign rules.1 marker
      exact ib valid.2.1 current foreign rules.2 (valid.2.2 ▸ first)
  | call ix infos signers b a success body ih =>
      by_cases isPool : ix.program_id = pool
      · obtain ⟨height,top,stack,constant,nested,outcome⟩ := rules.1 isPool
        have identity := (nested_effective_identity15 pool height top stack constant nested
          ix isPool infos signers b a success body outcome [] []).2.1
        rw [identity]
        exact marker
      · cases success with
        | false => exact marker
        | true =>
            have childMarker : Recorded1 pool body.pre key nf := by
              rw [valid.2.2.1]
              exact marker
            have child := ih valid.2.1 ix.program_id isPool (rules.2 rfl isPool) childMarker
            rw [valid.2.2.2] at child
            exact child

/-- F7 on the SAME complete raw validator tree. All row instances in Rules10
refer to this tree; no observation transport or successful-Pool summary is
used. current is the actual executor for atoms in this enclosing scope. -/
theorem f7_same_trace10 (writes : Writes6) (exec : Exec6)
    (pool current : solana_pubkey.Pubkey) (root : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
    (foreign : current ≠ pool) (rules : Rules10 pool current root) :
    ∀ key nf, Recorded1 pool root.pre key nf → Recorded1 pool root.post key nf := by
  intro key nf marker
  exact foreign_fold10 writes exec pool root complete.2 current foreign rules key nf marker

/-- The fee/nonce preprocessing step followed by this one foreign raw scope.
This is not root-list or transaction-sequence induction. Fee lamports may
change; the original decoded nullifier, owner, bytes and size survive. -/
theorem preprocessing_scope10 (writes : Writes6) (exec : Exec6)
    (pool system current : solana_pubkey.Pubkey) (t : Transaction21) (root : Execution21)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
    (distinct : pool ≠ system) (entry : root.pre = t.entry)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
    (foreign : current ≠ pool) (rules : Rules10 pool current root)
    (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (marker : Recorded1 pool t.before key nf) : Recorded1 pool root.post key nf := by
  apply f7_same_trace10 writes exec pool current root complete foreign rules key nf
  rw [entry]
  exact preprocessing_recorded1 pool system key t nf preprocess distinct marker

set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.proofs true
#print Rules10
#check @foreign_fold10
#check @f7_same_trace10
#check @preprocessing_scope10
#print axioms foreign_fold10
#print axioms f7_same_trace10
#print axioms preprocessing_scope10
end AspisRefine.State.RawForeign10
end
```
