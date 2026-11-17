# P1-ACC Round 31 — exhaustive endpoint proposal (incomplete deliverable)

Status: target not yet established. UNADOPTED. **MARKER-SIZE is not proved.**
The proposed contract and its structural tests compile; this is not the complete
single deliverable requested by the lead and is not ready for adoption.

Merged origin/future-version first (fast-forward f59b9001f3e to 5d1269ef13e).
Read the round-30 lead review in P1-ACC-20261116.md and STATE-ROUND4-STATEMENTS.md.

## Contract

```lean
def _root_.AspisContracts.RuntimeFaithful31 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (root : Execution21) : Prop :=
  root.RootSuccess → ∀ after log,
    run inst program accounts data slot rent runtime [] = .ok ((.Ok (),after),log) →
    Endpoint unsigned signed verifier writePost log root

```

The supporting `poolEffect`, `effect`, `fold`, and `Endpoint` definitions are
in the same file, lines 21, 35, 45, and 52. All seven Pool method constructors
retain ordered infos and actual signed seeds. The separate verifier form-6
record uses verifierPost; WRITE uses writePost and consumes no CPI. The fold
threads each predecessor's complete state to the next operation, in combined
log order. Its equality covers every address and owner/lamports/data field.
The root's ENTRY, not a transaction's earlier pre-fee state, starts the fold.

The unsigned/signed/verifier/write interpretations are typed data, not fields
carrying a marker assertion. At a real use they must be the SAME interpretations
used by the adopted RuntimeCpi frames, copy-one/two visibility, form 6, and
poolWriteData. The contract does not prove these boundary contracts or the
actual validator instantiation. RootSuccess and the successful emitted run
specify its successful-root domain. Transaction commitment and identification
of this supplied root as the selected Pool instruction remain caller scope;
no equality with the final state after later roots is asserted.

## Established statements and hypotheses

Every new theorem below is a local formula/structural test, not a source-to-model
or validator refinement and not a marker-size theorem. `satisfier` constructs a
synthetic root for an actual supplied successful source log. It does not prove
that its body is a valid physical runtime execution. `changed_endpoint_violator`
rejects a distinct supplied endpoint; its `different` premise is the generic
inequality being tested, not a discharged marker-size result. `endpoint_at_every_key`
is pointwise elimination of the endpoint assertion. `identity_fold` checks the
synthetic identity interpretation. `endpoint209_violator` retains the supplied
CPI children in its body and appends the sized 208-to-209 atom from STATE's
structural argument, with an actual supplied successful log. Its identity
interpretations are synthetic; it is explicitly NOT a joint countermodel or
satisfier for adopted copy visibility and poolWriteData. No such joint package
is claimed. The same account endpoints have owner=program and 208/209 zero
bytes, width-generic bounds and zero lamports, as STATE's sizedState witness.

Assertion premises: the source-success equation `h` in satisfier and both
violator theorems is exactly the supplied successful combined-run observation;
`different` in changed_endpoint_violator is explicitly its generic endpoint
inequality; `h` in endpoint_at_every_key is the endpoint proposition being
eliminated. identity_fold has no assertion premise. Other arguments are typed
data. No theorem assumes MARKER-SIZE, PlatformWord64 or a new runtime row.
No axiom declaration, proof placeholder or changed Rust/emission/model is used.

### satisfier

`lean/refine/contracts/RuntimeFaithful31.lean:86`

```lean
theorem satisfier {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (entry : PhysicalAccountState) (log : List (Entry R))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
    AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
      unsigned signed verifier writePost
      (.call ix accounts signers entry (fold unsigned signed verifier writePost entry log)
        true (.atom entry (fold unsigned signed verifier writePost entry log)))
```

### changed_endpoint_violator

`lean/refine/contracts/RuntimeFaithful31.lean:107`

```lean
theorem changed_endpoint_violator {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (entry final : PhysicalAccountState) (log : List (Entry R))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (body : Execution21)
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log))
    (different : final ≠ fold unsigned signed verifier writePost entry log) :
    ¬ AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
      unsigned signed verifier writePost
      (.call ix accounts signers entry final true body)
```

### endpoint_at_every_key

`lean/refine/contracts/RuntimeFaithful31.lean:124`

```lean
theorem endpoint_at_every_key {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (log : List (Entry R)) (root : Execution21)
    (h : Endpoint unsigned signed verifier writePost log root)
    (key : solana_pubkey.Pubkey) :
    root.post key = fold unsigned signed verifier writePost root.pre log key
```

### identity_fold

`lean/refine/contracts/RuntimeFaithful31.lean:138`

```lean
theorem identity_fold {R : Type} (entry : PhysicalAccountState) (log : List (Entry R)) :
    fold identityUnsigned identitySigned identityUnsigned identityWrite entry log = entry
```

### endpoint209_violator

`lean/refine/contracts/RuntimeFaithful31.lean:172`

```lean
theorem endpoint209_violator {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (log : List (Entry R)) (frames : InvokeRecord R → FrameData)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
    ¬ AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
      identityUnsigned identitySigned identityUnsigned identityWrite
      (.call ix accounts signers (entry208 program) (final209 program) true
        (.seq (invokeBody (entry208 program) frames (invokes log))
          (.atom (entry208 program) (final209 program))))
```

## Earlier proposals: replacement scope, not false implication claims

For the successful root ACCOUNT ENDPOINT, this is the proposed single replacement
question for the intended endpoint uses of children28, WriteOccurrence29 and
Occurrence25. It adds the missing exhaustive fold equality.
It is not a proof of their complete formulas:

- children28/children28Combined30 assert exact immediate child lists. Equal
  account endpoints do not identify children: an additional state-preserving
  invocation is invisible to account equality. The original Pool-only formula
  also omits the combined log's verifier CPI.
- WriteOccurrence29 constrains independently supplied ReachedSuccessfulWrite
  and WriteStep relations and write observations. Endpoint equality has no
  quantifiers over those relations, cursors or intermediate return-data state.
- Occurrence25 additionally covers attempted calls, copy/get action order,
  failed reads, rejection/abort/divergence prefixes and invocation paths. A
  successful account endpoint clause cannot imply that wider-domain contract.

Consequently no literal subsumption theorem for these full clauses is claimed.
An owner can replace their proposed role in the successful endpoint argument
with this one question without treating rejected-prefix operational statements
as established. Existing adopted primitive boundary assumptions remain.

## Missing MARKER-SIZE proof

There is no conditional MARKER-SIZE theorem in this landing. The missing work is
a SOURCE-DERIVED invariant of this exact combined fold: classify the actual
marker on entry, show either the zero-call branch starts with 208 bytes or the
last creation copy establishes 208, then transport it through the form-6 frame,
the optional token settlement frame and all successful direct writes. Finally
use RuntimeFaithful31 to transfer that invariant to the root's exit. In
particular, the required invariant is not added as a theorem hypothesis or
buried inside the proposed contract.

The historical marker_creation_physical is a local creation-stage theorem,
not equality of that stage with this combined-log fold. The historical
poolWriteData clause preserves the length at checked physical bounds; it does
not make a 209-byte account into a 208-byte one. Neither fact alone supplies
this missing source/log induction. This is unfinished proof work, not a proved
counterexample to MARKER-SIZE under the intended adopted contracts.

## Validation and reuse

P1-ACC-ROUND31-COMPILES.json records both focused compiles, their exact target,
command, revision, SHA256, LEAN_PATH, exit, wall, peak RSS, swap and full axioms
output. Both exited 0; final attempt P1-ACC-r31-contract-2: wall 0:01.83,
peak RSS 4690472 KiB, swaps 0. Each launch checked HOLD first; each used fv_slot
with an 8 GiB max, 6 GiB high and swap.max=0, one scope at a time. The existing
fresh acc/objs-x20 overlay was reused by reference; the retired overlay was not
on the path. No package-wide replay, Rust gate or Aeneas rebuild was run.

P1-ACC-ROUND31-REUSE.json freshly hashes the unchanged sources and cites their
historical clean X20 receipts, including round 30's combined-log modules.
P1-ACC-ROUND31-EXTERNALS.json lists the fresh final axioms and each external's
pinned trust-row mapping reused from round 30. Only standard kernel axioms and
pinned emitted external constants appear. Those external behaviors remain
undischarged. All four raw emission hashes and the X20 path hash were freshly
checked before source inspection and agree with the requested pins.

Full final axioms output:

```text
'AspisRefine.Pool.Faithful31.identity_fold' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.Pool.Faithful31.endpoint209_violator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_for_return_data_v1,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
'AspisRefine.Pool.Faithful31.poolEffect' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.Pool.Faithful31.effect' depends on axioms: [propext, solana_pubkey.Pubkey, alloc.rc.Rc, core.cell.RefCell]
'AspisRefine.Pool.Faithful31.fold' depends on axioms: [propext, solana_pubkey.Pubkey, alloc.rc.Rc, core.cell.RefCell]
'AspisContracts.RuntimeFaithful31' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_for_return_data_v1,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
'AspisRefine.Pool.Faithful31.satisfier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_for_return_data_v1,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
'AspisRefine.Pool.Faithful31.changed_endpoint_violator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_for_return_data_v1,
 account_write.write_account_data_v1,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
'AspisRefine.Pool.Faithful31.endpoint_at_every_key' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]

```

Explicitly out of scope: adopting the row; the bound revision; native history;
POOL-VAULT-CONFIG21. No wallet keys were created, changed or removed.

Remaining blocker and next deliverable: finish the source-derived 208-byte
invariant of the combined fold and conditional endpoint theorem, with a joint
adopted-boundary satisfiability/violator scope assessment. The lead's requested
single deliverable is incomplete until that proof is supplied.

Status: target not yet established.
