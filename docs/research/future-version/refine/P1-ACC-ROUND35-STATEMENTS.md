# P1-ACC round 35 — adopted EntryOwner closes MARKER-SIZE ownership

18 November 2026. **The ONE deliverable is established:** the actual selected
marker exits with physical owner equal to the Pool program and data length
exactly 208, under adopted EntryOwner and the unchanged adopted primitive and
RuntimeFaithful31 rows. The before-final-WRITE length and exit-209 exclusion
are retained. This is a conditional source/log-to-physical-root refinement,
not a composed security theorem. Status: target not yet established.

Read /Users/dominic/ZK/AGENTS.md in full, the round-34 lead review and the
18 November owner-decision/resumption section in P1-ACC-20261116.md.
Fetched origin and merged origin/future-version first: already up to date;
start HEAD 8e0cac20beef2ed46763c78e1542a37fdbfcbf91 contains target
12175c7b8ec2a2fbab9ff20a56be6082237d90a5. New Lean sources were committed at
f0458ba843cff504f2948c2ea56e2432a5d1f495 before copying to the host.

## Adopted clause and exact discharge

OWNER-DECISIONS-20261118.md §3 item 2, lines 34–35, records:
> EntryOwner (P1-ACC round 34): at entry, the owner field a program sees for each account is that account's actual owner.

The same day's lead resumption gives the precise formula from round 34.
contracts/EntryOwner.lean:17 defines exactly:

```lean
def AspisContracts.EntryOwner
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ (i : Usize) (a : solana_account_info.AccountInfo),
    Slice.index_usize accounts i = .ok a → (root.pre a.key).copied_owner = a.owner
```

The declaration is inside namespace AspisX2, with `open Aeneas Aeneas.Std
AspisRefine.Payment`. The slice is the complete delivered entry slice of the
same selected root occurrence; pre is after runtime preprocessing immediately
before execution. Duplicates are included. The contract has no source-success,
Pool-owner, data, post-state or transaction.before restriction. It is a
Prop-valued definition taken as an adopted trust hypothesis, never a new axiom.
The lane does not prove Solana serialization from its implementation.

Before: AspisRefine.State.MarkerFold33.root_marker_size,
AspisMarkerFullFold33.lean:153, ends in the implication:

```lean
(root.pre account.key).copied_owner = account.owner →
  (root.post account.key).copied_owner = program ∧
  (root.post account.key).copied_data.deref.val.length = 208
```

After: AspisRefine.State.MarkerOwner35.root_marker_size,
AspisMarkerOwner35.lean:15, adds only the now-adopted
`entryOwner : AspisContracts.EntryOwner accounts root` to the unchanged old
premises and removes the displayed antecedent from the conclusion. All
quantifiers, carriers, source function, successful domain, primitive
interpretations, selected index, root, accounts, final log suffix, pre-WRITE
length, endpoint length and 209 exclusion are unchanged. The proof applies
`howner (entryOwner layout.marker_index account hi)` using the old theorem's
own `hi`. It neither assumes Pool ownership at entry nor hides the desired
exit conclusion in a contract. RuntimeFaithful31 remains adopted by
OWNER-DECISIONS-20261117 §7; its stale proposal comment is unchanged.

## Every hypothesis and parameter

The full statement below is authoritative. Its assertion premises are:

| Names | Meaning and justification |
|---|---|
| eqRow | Existing SdkTypeModels.poolPubkeyEq row; unchanged SDK equality contract. |
| clone | Existing S2TrustedSdkBorrow.poolAccountInfoClone row; unchanged SDK clone contract. |
| metas | Existing SdkInstructionBuilders.poolAccountMeta row. |
| createBoundary | Existing RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne, at createExecute. |
| createVisible | Existing copyOneState visibility row, at the SAME createExecute and signed post-state. |
| createMeta, allocateMeta, assignMeta, transferMeta | Existing SdkInstructionBuilders create/allocate/assign-with-seed and transfer writable-set contracts. |
| unsignedFrame, signedFrame | Existing RuntimeCpi unsigned/signed frame contracts on the same unsigned/signed functions. |
| createFrame | Existing copyOneFrame row, at createExecute and signed. |
| verifierBoundary | Existing RuntimeCpi_RuntimeReturnData.invokeForReturnData row, instantiated at verifierInvocation VerifierAccepts response. |
| verifierFrame | Existing RuntimeCpi.poolInvokeFrame on that same verifier invocation and verifier post-state. |
| boundary, frame | Existing invokeSignedCopyTwo and poolFrame rows, sharing execute and signed. |
| writeBoundary | Existing AccountWriteBoundary.poolWriteData at writePost. |
| borrow | Existing S2TrustedSdkBorrow.poolTryBorrowDataBytes, observing root.pre bytes. |
| h | Named allowed source precondition: successful actual Combined30.run, with returned runtime after and complete out. |
| faithful | Adopted RuntimeFaithful31, same source arguments, root and physical effect interpretations; 17 November §7. |
| success | Named allowed source/runtime successful-root domain, root.RootSuccess. |
| entryOwner | Exact adopted runtime entry observation, 18 November §3 item 2 and lead resumption. This is the sole added row premise. |

The unchanged primitive contracts are the adopted SDK/runtime/translation
class instances already audited and accepted in round 33; their external
trust-row mappings are carried forward in ROUND35-EXTERNALS.json. No pending
Occurrence25, children28/30, WriteOccurrence29, RuntimeCpiExact13,
RuntimeAtomic6, RuntimeOwnerChange8, custody, vault or bound row is used.

Data/interpretation parameters, not assertion premises: createExecute;
unsigned; signed; VerifierAccepts; response; verifier; execute; writePost;
root; program; accounts; data; slot; rent; runtime; after; out. As before,
the semantics functions must be the actual interpretations satisfying the
listed boundary and frame contracts, not chosen to fit the endpoint.
VerifierAccepts is a predicate parameter, not a premise asserting acceptance.
The theorem proves no verifier soundness or payment claim.

No PlatformWord64, account disjointness, write bound, marker length, marker
preservation or ownerRead hypothesis is introduced. Those source properties
are still derived by the unchanged round-33 proof. All wrap/no-wrap and
width-generic arguments are reused with their receipts, not re-established.

## Full theorem statements

In AspisRefine.State.MarkerOwner35, opens are exactly as in the source;
`solana` abbreviates
`processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1`.
This is the full source statement (the actual Lean #print output, including
its proof term, is also retained verbatim in COMPILES stdout.log):

```lean
theorem root_marker_size
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (root : Execution21)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (root.pre key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out))
    (faithful : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent runtime
      unsigned signed verifier writePost root)
    (success : root.RootSuccess)
    (entryOwner : AspisContracts.EntryOwner accounts root) :
    ∃ (layout : pair_forest.PairForestSpendLayoutV1) (account : solana_account_info.AccountInfo)
      (markerImage : Array U8 208#usize) (priorLog : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      out = priorLog ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImage) (.Ok ())] ∧
      (fold unsigned signed verifier writePost root.pre priorLog account.key).copied_data.deref.val.length = 208 ∧
      (root.post account.key).copied_data.deref.val.length = 208 ∧
      (root.post account.key).copied_data.deref.val.length ≠ 209 ∧
      ((root.post account.key).copied_owner = program ∧
        (root.post account.key).copied_data.deref.val.length = 208)
```

The two structural test theorems are in AspisRefine.EntryOwner35, with
`open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment`.
`singleton a = Slice.from [a] ...` and
`owned owner state = fun key => { state key with copied_owner := owner }`.
These are local contract tests, not successful Pool fixtures, validator
executions, or joint satisfiability proofs of all runtime contracts.
The singleton makes the satisfier nonempty and the violator reads index zero.
The satisfier places no assertion premise on its inputs; final, success and
body are arbitrary. The violator's only assertion premise is
`different : owner ≠ a.owner`, justified solely as the distinguishing input
for this contract diagnostic; it is not a hypothesis of the refinement.
All remaining binders are arbitrary data/interpretations.

contracts/EntryOwner.lean:36:

```lean
theorem satisfier (a : solana_account_info.AccountInfo)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (state final : PhysicalAccountState) (success : Bool) (body : Execution21) :
    AspisContracts.EntryOwner (singleton a)
      (.call ix (singleton a) signers (owned a.owner state) final success body)
```

contracts/EntryOwner.lean:51:

```lean
theorem violator (a : solana_account_info.AccountInfo)
    (owner : solana_pubkey.Pubkey) (different : owner ≠ a.owner)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (state final : PhysicalAccountState) (success : Bool) (body : Execution21) :
    ¬ AspisContracts.EntryOwner (singleton a)
      (.call ix (singleton a) signers (owned owner state) final success body)
```

## Validation and axioms

Two serialized, focused host compiles ran, smallest changed module first.
Each checked HOLD absent immediately before launch and used FV_CAP_G=8,
fv_slot.sh, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0,
`lean -j1 -M7000 -DElab.async=false`, timeout 240 s. Source files were written
to new names and renamed; outputs were promoted only on success. Each source
is from committed f0458ba843c. Exact commands, source hashes, revision,
LEAN_PATH, exit, scope wall, /usr/bin/time wall, RSS, swaps, cgroup peak,
limits and admission logs are in P1-ACC-ROUND35-COMPILES.json.

| Target | Attempt | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---:|---:|---:|---:|
| contracts/EntryOwner.lean | P1-ACC-r35-entry-1 | 0 | 0:02.39 | 4658072 | 0 |
| AspisMarkerOwner35.lean | P1-ACC-r35-marker-1 | 0 | 0:02.39 | 4664180 | 0 |

The X20 LEAN_PATH is acc/objs-x20 followed by the exact contents of
p0/rebuild-x20/final/lean_path_verifier_bind.txt, whose SHA-256 is
f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2.
No retired object overlay was used. Both pinned emission Funs/Types pairs
were freshly hashed and match the brief (exact paths/hashes in FINAL.json).
Host lane footprint: 229 MiB, below 3 GB. No failed compile, overlapping lane
scope, memory kill, raised limit, or heavy arithmetic job occurred.

Both files print their full statements and #print axioms; four declarations
are audited, including the contract definition. All final axiom sets contain
only propext, Classical.choice, Quot.sound and 56 previously mapped pinned
emitted externals. ROUND35-EXTERNALS.json lists every used external with its
trust row and canonical name, reused from accepted ROUND33-EXTERNALS.json.
No new opaque declaration or unaccepted axiom is present. Full #print axioms
output follows:

```text
'AspisContracts.EntryOwner' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.EntryOwner35.satisfier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.EntryOwner35.violator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.State.MarkerOwner35.root_marker_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_for_return_data_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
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
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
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
```

ROUND35-REUSE.json freshly checks all 1,033 sources from ROUND34-AUDIT.json;
none changed. Every entry cites its successful historical X20 receipt and
source hash. In particular the unchanged round-33 source dependencies use
P1-ACC-r33-cpi-3, prepare-4, write-12 and full-3 in
ROUND33-COMPILES.json (the old full theorem hash is
abf5d3f5b844fd6e5b19e8c426793c6a7562ee060d681ae03782694e75363de9).
ROUND33-STATEMENTS.md records their full statements and limitations.
No unchanged full regression, runtime/adversarial suite, Aeneas replay,
SBF rebuild or coherent release rebuild was run. Existing accepted evidence
is reused explicitly. No Rust, emitted Lean, model, library, wallet key or
account state changed. Only new Lean files and lane records are committed.

Landing review: review_landing.py HEAD origin/future-version, captured in
ROUND35-LANDING.json after committing the sources and evidence.

Explicitly out of scope: **other STATE invariants; vault conservation; the
bound revision**. MARKER-SIZE ownership has no remaining entry-owner blocker
under the adopted row. Next deliverable belongs to STATE: consume this
owner/208 result in its remaining state composition. The complete security
release obligations and bound refinement remain open.

Status: target not yet established.
