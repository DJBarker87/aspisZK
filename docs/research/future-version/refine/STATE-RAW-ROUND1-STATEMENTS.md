# STATE-RAW round 1 — exact source and compiled statements

Status: target not yet established.

Source SHA256: `ad05d3118f4ff42500c088fa8692497612785bbeaa1c771b20c1b793685cbd63`. Final attempt: `STATE-RAW-r1-design-02`. Source lines below are authoritative; the six theorem signatures and audits also appear literally in the successful compiler output. No theorem asserts Target1.

```lean
import AspisVaultSequenceSolvency17
import AspisStatePayerBoundary8

/-! STATE-RAW round 1: a compiled target, not a marker-safety proof.
All executions below are the existing Execution21 trees in Transaction21.
No observation-to-source-child bridge or new runtime contract is introduced.
The domain is the unchanged CONFIG / VAULT-CONS domain with raw completeness;
its physical adopted-row instances and the missing derivations are itemized
in STATE-RAW-20261118.md. In particular Domain1 alone is not claimed sufficient
for MarkerSafety1. RR, privacy and deployment observation are out of scope. -/
noncomputable section
namespace AspisRefine.State.RawDesign1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultCons
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17

abbrev Nullifier1 := Array aspis_core.field.M31 8#usize

/-- A withdrawal observation on the actual raw root, not on a supplied log.
The source loader and layout planner determine the request and marker index.
The successful raw call and exact ASQ8 bytes are retained. Completeness of this
classification for successful source withdrawals is a separate obligation. -/
def Withdrawal1 (pool : solana_pubkey.Pubkey) (root : Execution21)
    (key : solana_pubkey.Pubkey) (nf : Nullifier1) : Prop :=
  match root with
  | .call ix accounts _ _ _ true _ =>
    ix.program_id = pool ∧ ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8] ∧
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (layout : pair_forest.PairForestSpendLayoutV1) (a : solana_account_info.AccountInfo),
      pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
      inputs.request.public = .Withdrawal pub ∧ pub.nullifier = nf ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal
        inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok a ∧ a.key = key
  | _ => False

/-- The physical marker records this nullifier. No decoder correctness is
assumed: the emitted decoder and nonzero test occur in the desired OUTPUT. -/
def Recorded1 (pool : solana_pubkey.Pubkey) (state : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) (nf : Nullifier1) : Prop :=
  Occupied pool state key ∧ (state key).copied_data.deref.val.length = 208 ∧
  ∃ payload, aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker
    (state key).copied_data.deref = .ok (.Ok payload) ∧ payload.nullifier = nf

/-- Pairwise traverses positions, including equal raw-root values at different
positions. flatMap only selects the original ordered roots; it makes no new
execution carrier or independently supplied observation list. The first clause
prevents a vacuous uniqueness claim based on absent post-write records. -/
def MarkerSafety1 (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) : Prop :=
  (∀ t ∈ ts, ∀ root ∈ t.1.instructions, ∀ key nf,
    Withdrawal1 pool root key nf → Recorded1 pool root.post key nf) ∧
  (ts.flatMap (fun t => t.1.instructions)).Pairwise (fun earlier later =>
    ∀ key first second, Withdrawal1 pool earlier key first →
      Withdrawal1 pool later key second → False)

/-- Exactly the existing Nat-safe VAULT-CONS solvency conclusion, with its
existing attributed D/W receipt sums, not an endpoint residual or a new flow. -/
def Solvency1 (pool token key : solana_pubkey.Pubkey) (observations : Observations1)
    (before after : PhysicalAccountState) : Prop :=
  ∃ aBase aEnd : Nat,
    vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
    aBase + sequenceSum17 (deposits16 pool token key) observations ≤
      aEnd + sequenceSum17 (debits16 pool token key) observations

/-- THE DESIGN TARGET. No theorem in this file asserts this conjunction for a
nonempty sequence. It is on the same raw roots and endpoints as Domain1. -/
def Target1 (pool token key : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  MarkerSafety1 pool ts ∧ Solvency1 pool token key observations before after

/-- The requested sequence domain, with no marker-invariance conclusion as an
input. Each root IS the complete validator tree; the equality part of
traceComplete6 is reflexive only because there is just this one raw carrier.
This does not derive physical row instances from abstract Raw6 validity.
AmountEvidence16 retains its existing hybrid receipt attribution verbatim. -/
def Domain1 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
  (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
  List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations ∧
  Transactions13 ts before after ∧ before key = initial ∧
  ∀ t ∈ ts, ∀ root ∈ t.1.instructions,
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root

/-- Direct reuse: the solvency half is already proved, on this exact domain.
No marker assumption, new runtime row or new receipt bridge is consumed. -/
theorem solvency_from_domain1 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState)
    (domain : Domain1 writes exec pool system token mint pda key initial ts observations before after) :
    Solvency1 pool token key observations before after := by
  obtain ⟨initialization,canonical,distinct,source,evidence,thread,base,_⟩ := domain
  exact committed_sequence_solvency17 pool system token mint pda key initial initialization canonical
    distinct ts observations source evidence before after thread base

/-- Raw execution at an occurrence follows immediately from the SAME complete
trace. It gives exec, not an equation with a separately computed source CPI. -/
theorem raw_occurrence1 (writes : Writes6) (exec : Exec6) (root : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
    (o : Occurrence6) (member : o ∈ occurrences6 [] [] root) :
    exec o.receipt.1 o.before = some o.after :=
  occurrence_exec6 writes exec root complete.2 [] [] o member

/-- Non-vacuous marker type projection, with the exact decoded nullifier. -/
theorem recorded_existing1 (pool : solana_pubkey.Pubkey) (state : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) (nf : Nullifier1) :
    Recorded1 pool state key nf → Fold8.ExistingMarker8 pool state key := by
  rintro ⟨occupied,size,payload,decoded,_⟩
  exact ⟨occupied,size,payload,decoded⟩

/-- The direct preprocessing consequence, retaining the unresolved Pool/System
identity as an explicit implication, NOT an adopted new distinction row.
Lamports are deliberately absent: fees need not preserve them. -/
theorem preprocessing_recorded1 (pool system key : solana_pubkey.Pubkey)
    (t : Transaction21) (nf : Nullifier1)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t) :
    pool ≠ system → Recorded1 pool t.before key nf → Recorded1 pool t.entry key nf := by
  intro distinct marker
  obtain ⟨owner,data | nonce⟩ := preprocess.2 key
  · rcases marker with ⟨occupied,size,payload,decoded,nullifier⟩
    refine ⟨⟨owner.trans occupied.1,?_⟩,?_,payload,?_,nullifier⟩
    · rw [data]; exact occupied.2
    · rw [data]; exact size
    · rw [data]; exact decoded
  · exact False.elim (distinct (marker.1.1.symm.trans nonce))

/-- A foreign raw atom preserves the marker's owner and data using exactly
rawForeignWrite16 and the per-owner-change projection already used by
RawRules16. These rows must be instantiated on THIS atom, not inferred from
traceComplete6. No claim about a Pool-executed atom or lamports is made. -/
theorem foreign_atom_recorded1 (current pool : solana_pubkey.Pubkey)
    (before after : PhysicalAccountState)
    (dataFrame : AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 current pool before after)
    (ownerChanges : ∀ key, (after key).copied_owner ≠ (before key).copied_owner →
      ∃ writable, AspisContracts.RuntimeOwnerChange8 current (before key).copied_owner
        writable (before key).copied_data.deref.val) :
    current ≠ pool → ∀ key nf, Recorded1 pool before key nf → Recorded1 pool after key nf := by
  intro foreign key nf marker
  have owner : (after key).copied_owner = (before key).copied_owner := by
    by_contra changed
    obtain ⟨_,checks⟩ := ownerChanges key changed
    exact foreign (checks.1.trans marker.1.1)
  have data := dataFrame key marker.1.1 foreign
  rcases marker with ⟨occupied,size,payload,decoded,nullifier⟩
  refine ⟨⟨owner.trans occupied.1,?_⟩,?_,payload,?_,nullifier⟩
  · rw [data]; exact occupied.2
  · rw [data]; exact size
  · rw [data]; exact decoded

/-- Separate adopted rollback case, without conflating entry with before. -/
theorem failed_recorded1 (pool key : solana_pubkey.Pubkey) (t : Transaction21)
    (atomic : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false) (nf : Nullifier1) :
    Recorded1 pool t.after key nf ↔ Recorded1 pool t.before key nf := by
  rw [atomic failed]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check Target1
#print Target1
#print Domain1
#check @solvency_from_domain1
#check @raw_occurrence1
#check @recorded_existing1
#check @preprocessing_recorded1
#check @foreign_atom_recorded1
#check @failed_recorded1
#print axioms solvency_from_domain1
#print axioms raw_occurrence1
#print axioms recorded_existing1
#print axioms preprocessing_recorded1
#print axioms foreign_atom_recorded1
#print axioms failed_recorded1
end AspisRefine.State.RawDesign1
end
```

## Literal final compile output

```text
AspisRefine.State.RawDesign1.Target1 (pool token key : solana_pubkey.Pubkey)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : AspisX2.PhysicalAccountState) : Prop
def AspisRefine.State.RawDesign1.Target1 : (pool token key : solana_pubkey.Pubkey) →
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) →
    (observations : AspisRefine.Pool.VaultCons.Observations1) → (before after : AspisX2.PhysicalAccountState) → Prop :=
fun pool token key ts observations before after =>
  AspisRefine.State.RawDesign1.MarkerSafety1 pool ts ∧
    AspisRefine.State.RawDesign1.Solvency1 pool token key observations before after
def AspisRefine.State.RawDesign1.Domain1 : (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6) →
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) →
    (pool system token mint pda key : solana_pubkey.Pubkey) →
      (initial : AspisX2.account_write.AccountCopyV1) →
        (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) →
          (observations : AspisRefine.Pool.VaultCons.Observations1) →
            (before after : AspisX2.PhysicalAccountState) → Prop :=
fun writes exec pool system token mint pda key initial ts observations before after =>
  AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial ∧
    AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda ∧
      token ≠ system ∧
        (∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t) ∧
          List.Forall₂
              (AspisRefine.Pool.VaultCons.Hybrid16.TransactionEvidence16 pool system token mint pda key initial) ts
              observations ∧
            AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after ∧
              before key = initial ∧
                ∀ t ∈ ts,
                  ∀ root ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root
AspisRefine.State.RawDesign1.solvency_from_domain1 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : AspisX2.PhysicalAccountState)
  (domain :
    AspisRefine.State.RawDesign1.Domain1 writes exec pool system token mint pda key initial ts observations before
      after),
  AspisRefine.State.RawDesign1.Solvency1 pool token key observations before after
AspisRefine.State.RawDesign1.raw_occurrence1 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (root : AspisRefine.Payment.Execution21)
  (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
  (o : AspisRefine.Pool.VaultCons.Trace6.Occurrence6)
  (member : o ∈ AspisRefine.Pool.VaultCons.Trace6.occurrences6 [] [] root),
  exec o.receipt.1 o.before = Option.some o.after
AspisRefine.State.RawDesign1.recorded_existing1 : ∀ (pool : solana_pubkey.Pubkey) (state : AspisX2.PhysicalAccountState)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
  AspisRefine.State.RawDesign1.Recorded1 pool state key nf → AspisRefine.State.Fold8.ExistingMarker8 pool state key
AspisRefine.State.RawDesign1.preprocessing_recorded1 : ∀ (pool system key : solana_pubkey.Pubkey)
  (t : AspisRefine.Payment.Transaction21) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t),
  pool ≠ system →
    AspisRefine.State.RawDesign1.Recorded1 pool t.before key nf →
      AspisRefine.State.RawDesign1.Recorded1 pool t.entry key nf
AspisRefine.State.RawDesign1.foreign_atom_recorded1 : ∀ (current pool : solana_pubkey.Pubkey)
  (before after : AspisX2.PhysicalAccountState)
  (dataFrame : AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 current pool before after)
  (ownerChanges :
    ∀ (key : solana_pubkey.Pubkey),
      (after key).copied_owner ≠ (before key).copied_owner →
        ∃ writable,
          AspisContracts.RuntimeOwnerChange8 current (before key).copied_owner writable
            ↑(before key).copied_data.deref),
  current ≠ pool →
    ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
      AspisRefine.State.RawDesign1.Recorded1 pool before key nf →
        AspisRefine.State.RawDesign1.Recorded1 pool after key nf
AspisRefine.State.RawDesign1.failed_recorded1 : ∀ (pool key : solana_pubkey.Pubkey)
  (t : AspisRefine.Payment.Transaction21) (atomic : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = Bool.false)
  (nf : AspisRefine.State.RawDesign1.Nullifier1),
  AspisRefine.State.RawDesign1.Recorded1 pool t.after key nf ↔
    AspisRefine.State.RawDesign1.Recorded1 pool t.before key nf
'AspisRefine.State.RawDesign1.solvency_from_domain1' depends on axioms: [propext,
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
'AspisRefine.State.RawDesign1.raw_occurrence1' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.RawDesign1.recorded_existing1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.State.RawDesign1.preprocessing_recorded1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.State.RawDesign1.foreign_atom_recorded1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.State.RawDesign1.failed_recorded1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
```
