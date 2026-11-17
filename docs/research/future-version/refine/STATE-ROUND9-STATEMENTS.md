# STATE round 9 — seeded-marker correction and terminal WRITE bounds

17 November 2026. To zk-73. **Status: target not yet established.**

The complete successful-root marker-preservation theorem is **not delivered**. The fallback consisting of all three requested standalone cases is also **not fully delivered**. The proposed payer argument has a source mismatch: pair-forest markers are created with `Pubkey.create_with_seed(master, seed, program_id)`; the **master** is the PDA. The source explicitly documents “no curve test and no bump.” RUNTIME-CUSTODY21's adopted PDA-signing restriction cannot by itself establish a non-signing property for these seeded marker addresses. No no-signature, no-private-key, program-ID-distinctness or writable-disjointness premise has been added to make the proof go through.

The first mutation merged `future-version`, fast-forwarding `1e228a6c7e8` to `66dc9d04e6b`. Work remains on `aspis/state-20261117`. All eight briefs, the common brief, AGENTS rules and P1-ACC round 34's landed owner audit were read. The target is unchanged.

## What is established and what is open

| Requested piece | Actual result |
| --- | --- |
| 1. System payer exclusion | **Open.** `payer_requires_signer9` and its refreshed-owner counterpart prove the actual source check demands `is_signer = true`. `terminal_computed_payer_signer9` extracts that flag at the actual indexed payer from the computed preparation. `marker_address_is_seeded9` proves the actual address-constructor provenance. These do not prove every existing marker is a non-signer. |
| 2. Computed token-account extraction | **Transfers established.** Deposits: root slice `start+1`, `start+3`; withdrawals: `start+1`, `start+2`. Exact CPI info arrays put those accounts at positions 0 and 2, matching both copy indices. Accepted planners parse those exact accounts, derive the exact writable set, and exclude every 208-byte marker using its physical entry bytes. **AS8I's InitializeAccount3 CPI remains unconnected**; the complete “each token CPI” case is not claimed. |
| 3. WRITE predecessor bounds | **Full terminal log established.** `terminal_computed_write_bounds9` proves all three boundary bounds and primitive success for every WRITE occurrence of the actual full ASQ8 combined log. The bound uses the fold of the literal preceding log, including all earlier CPIs and WRITEs. **AS8I/AS8C/AS8D predecessor reconstruction remains open.** |
| 4. All-handler composition | **Open.** No all-handler preservation or committed-root conclusion is supplied as a premise or theorem. |

`rootWrites_checked9` covers all three root-page variants. In AppendOne, the filled-count WRITE is checked on the root WRITE's post-state. The terminal theorem goes further: it reconstructs the created marker length from the original creation boundary and copy visibility, transports entry reads across the actual creation/verifier/settlement prefix, then checks lane, page and marker WRITEs. The prefix is proved to contain no WRITEs; therefore `AllWriteBounds9` covers every WRITE in the full computed terminal log. There is no extra shortcut, intermediate-state borrow, or whole-log preservation hypothesis in this theorem. It reuses P1-ACC round 33's proof of the physical prefix stability and length reconstruction, with the same primitive interpretations.

Bounds are not marker-target exclusion. In particular, the terminal theorem does not conclude that lane/page targets cannot alias an arbitrary previously existing marker; that address/type exclusion still belongs in the final preservation composition.

## Why the proposed payer route does not close

At the frozen brief pin `ea976ef67b6`, `programs/aspis-pool/src/nullifier.rs:146-161` calls `Pubkey::create_with_seed`. The planning comment at lines 287-294 says there is no curve test and no bump. The emitted X20 definition at `AspisX2/Funs.lean:14108` calls the same external constructor. Input hashes and source positions are in [STATE-ROUND9-INPUTS.json](STATE-ROUND9-INPUTS.json).

The compiled provenance theorem below has no custody or owner premise. It neither proves that a signing key for a marker is available nor constructs an actual successful root that spends from one. It is **not a marker-mutation witness**, and the brief's source-witness stop condition has not fired. The distinction is that the supplied PDA-only custody row does not justify the required seeded-address claim. A constructor that lacks an off-curve check cannot silently be assigned the no-private-key property of a PDA. The unchanged `ExistingMarker8` predicate itself contains no address-authentication/off-curve condition either.

Round 8's payer-owner lemma remains a possible different route: a successful payer check plus EntryOwner8 and an existing Pool-owned marker forces the System program ID to equal `program`. To finish that route, derive the selected executable Pool occurrence's distinction from System from the existing implementation/occurrence interface. This round has not supplied it, and does not add it as a new premise. No extension of RUNTIME-CUSTODY21 to seeded addresses is proposed or adopted here.

## Exact compiler statements

All final typed statements, helper outputs and final axiom inventories are preserved verbatim in [STATE-ROUND9-CHECKS.md](STATE-ROUND9-CHECKS.md). The principal #check outputs follow unchanged. In the terminal output, local notation `solana` is exactly `AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1`.

```text
AspisRefine.State.Fold9.marker_address_is_seeded9 : ∀ (program master : solana_pubkey.Pubkey)
  (encoding seed : Aeneas.Std.Array Aeneas.Std.U8 32#usize) (address : solana_pubkey.Pubkey)
  (h :
    AspisX2.nullifier.pool_v1_pair_forest_nullifier_marker_address program master encoding =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (address, seed))),
  ∃ text,
    AspisX2.solana_pubkey.Pubkey.create_with_seed master text program =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok address)
```

```text
@AspisRefine.State.Fold9.deposit_computed_token_indices9 : ∀ {R : Type}
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (r after : R) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize)
  (p : AspisX2.vault.LegacyDepositTransferPlanV1) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (computed :
    AspisRefine.State.Log5.settle_deposit_transfer_v1Trace inst r accounts start p initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out)),
  ∃ mint source authority vaultAccount program sourceAfter vaultAfter,
    accounts.index_usize (start.wrapping_add 1#usize) = Aeneas.Std.Result.ok source ∧
      accounts.index_usize (start.wrapping_add 3#usize) = Aeneas.Std.Result.ok vaultAccount ∧
        inst.invoke_copy_two_v1 r p.instruction
              (Aeneas.Std.Array.make 5#usize [source, mint, vaultAccount, authority, program] ⋯).to_slice 0#usize
              2#usize =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (sourceAfter, vaultAfter), after) ∧
          out =
            initial ++
              [AspisRefine.Pool.Combined30.Entry.pool
                  (AspisRefine.Pool.Logged28.CallRecord.invoke_copy_two_v1 r after p.instruction
                    (Aeneas.Std.Array.make 5#usize [source, mint, vaultAccount, authority, program] ⋯).to_slice 0#usize
                    2#usize (Aeneas.Std.core.result.Result.Ok (sourceAfter, vaultAfter)))]
```

```text
@AspisRefine.State.Fold9.withdrawal_computed_token_indices9 : ∀ {R : Type}
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (r after : R) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize)
  (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1) (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (computed :
    AspisRefine.Pool.Combined30.settleTrace inst r accounts master start (Option.some p) initial =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out)),
  ∃ mint vaultAccount destination authority program poolBytes vaultAfter destAfter,
    accounts.index_usize (start.wrapping_add 1#usize) = Aeneas.Std.Result.ok vaultAccount ∧
      accounts.index_usize (start.wrapping_add 2#usize) = Aeneas.Std.Result.ok destination ∧
        inst.invoke_signed_copy_two_v1 r p.instruction
              (Aeneas.Std.Array.make 5#usize [vaultAccount, mint, destination, authority, program] ⋯).to_slice
              (AspisRefine.Pool.terminalSettlementSeeds poolBytes p) 0#usize 2#usize =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (vaultAfter, destAfter), after) ∧
          out =
            initial ++
              [AspisRefine.Pool.Combined30.Entry.pool
                  (AspisRefine.Pool.Logged28.CallRecord.invoke_signed_copy_two_v1 r after p.instruction
                    (Aeneas.Std.Array.make 5#usize [vaultAccount, mint, destination, authority, program] ⋯).to_slice
                    (AspisRefine.Pool.terminalSettlementSeeds poolBytes p) 0#usize 2#usize
                    (Aeneas.Std.core.result.Result.Ok (vaultAfter, destAfter)))]
```

The unfolded conclusion, as printed:

```text
def AspisRefine.State.Fold9.AllWriteBounds9 : {R : Type} →
  (u : AspisX2.InvocationPostState) →
    (s : AspisX2.SignedInvocationPostState) →
      (v : AspisX2.InvocationPostState) →
        (post : AspisX2.WriteDataPostState) →
          (before : AspisX2.PhysicalAccountState) → (log : List (AspisRefine.Pool.Combined30.Entry R)) → Prop :=
fun {R} u s v post before log =>
  ∀ (prior tail : List (AspisRefine.Pool.Combined30.Entry R)) (a : AspisX2.solana_account_info.AccountInfo)
    (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
    (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
    log = prior ++ AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer :: tail →
      answer = Aeneas.Std.core.result.Result.Ok () ∧
        ↑start ≤ ↑stop ∧
          ↑stop - ↑start = (↑bytes).length ∧
            ↑stop ≤ (↑(AspisRefine.Pool.Faithful31.fold u s v post before prior a.key).copied_data.deref).length ∧
              AspisX2.account_write.write_account_data_v1 a start stop bytes =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
```

```text
AspisRefine.State.Fold9.terminal_computed_write_bounds9 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (createExecute : AspisX2.SignedCopyOneSemantics)
  (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  (unsigned : AspisX2.InvocationPostState) (signed : AspisX2.SignedInvocationPostState)
  (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
  (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
  (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
  (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
  (invoke : AspisX2.InvocationSemantics) (verifier : AspisX2.InvocationPostState)
  (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier) (execute : AspisX2.SignedCopyTwoSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  (frame : AspisContracts.RuntimeCpi.poolFrame execute signed) (writePost : AspisX2.WriteDataPostState)
  (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost) (before : AspisX2.PhysicalAccountState)
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent)
  (runtime after : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (out : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (h :
    AspisRefine.Pool.Combined30.run solana program accounts data slot rent runtime [] =
      Aeneas.Std.Result.ok ((Aeneas.Std.core.result.Result.Ok (), after), out)),
  ∃ inputs layout verified image created prior suffix,
    AspisRefine.Pool.Combined30.terminalWrites accounts layout inputs.lane verified image created prior =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out) ∧
      out = prior ++ suffix ∧
        (prior.all fun e => !e.isWrite) = Bool.true ∧
          AspisRefine.State.Fold9.CheckedWrites9 writePost
              (AspisRefine.Pool.Faithful31.fold unsigned signed verifier writePost before prior) suffix ∧
            AspisRefine.State.Fold9.AllWriteBounds9 unsigned signed verifier writePost before out
```

## Premise statuses

- **No new trust premise or axiom.** The 18 reused SDK, borrow, clone, invocation, copy-visibility/frame and checked-WRITE definitions are printed in full in [STATE-ROUND9-PREMISES.md](STATE-ROUND9-PREMISES.md). All binders retain the same supplied primitive interpretations as P1-ACC round 33.
- **RuntimeFaithfulPool6: adopted**, unchanged and unused in these source/log theorems. Applying it is still owed after proving all-handler fold preservation.
- **RUNTIME-CUSTODY21: adopted**, unchanged prose statement “PDA signatures come only from the owning program.” No stronger seeded-address rule is assumed.
- **EntryOwner8: named unadopted hypothesis.** P1-ACC round 34 is landed and proposes the physical-owner-equals-AccountInfo-owner equation, the symmetric form of round 8's existing definition. It remains unadopted. It is unused in these new results.
- **RuntimeAtomic6: named unadopted hypothesis, with the owner.** It is unused. This round makes no unconditional rollback claim.
- Successful source evaluations and root-page local guard/length observations are explicit local inputs, not adopted trust rows. Generic `CheckedWrites9` helpers take checked bounds; the full terminal theorem **derives** those bounds from source plus existing contracts. No preservation premise is hidden in that predicate.

No new runtime row was introduced, so no new satisfier/violator pair is asserted. Existing model/row tests stand on their historical receipts. Joint validity for a complete actual validator execution is not established by these source/log results.

## Validation and exact receipts

Only new/changed Lean source snapshots ran, through the unchanged STATE-ROUND7-compile.sh, fv_slot, X20, Lean 4.36.0-rc2, 60-second budget, default 8 GiB cap, zero swap. Final source snapshots have clean exit 0 and no sorryAx. All 29 attempts, including 22 failed distinct snapshots, are retained in [STATE-ROUND9-COMPILES.json](STATE-ROUND9-COMPILES.json). Failed Lean elaborations' automatically reported sorryAx are not final theorem inventories.

| Module | Final attempt | SHA256 | Wall | Peak RSS KiB |
| --- | --- | --- | --- | --- |
| AspisStateSeededMarker9 | STATE1-r9-seeded-03 | `1c4b2676635c7914d3fc66bba4e9a8992d0f4b655b0f52a3a9e128165c0896bb` | 0:02.62 | 4666524 |
| AspisStateSystemSigner9 | STATE1-r9-signer-04 | `81bc503db72792cb3b27a3e596d520021f0a2f007b97a32253b442ef7ff0902b` | 0:03.41 | 4678048 |
| AspisStateTerminalBounds9 | STATE1-r9-terminal-12 | `33e3b5cfc3f7df5d082474188974fb51ba6a59116c3ca080588d38a73ab29212` | 0:04.35 | 4736040 |
| AspisStateTokenExtraction9 | STATE1-r9-token-03 | `3aef24c0c490d9b995b83fab957c94c0d4d0089336efde504b608eb9109ecf2d` | 0:06.87 | 4752348 |
| AspisStateTokenLogs9 | STATE1-r9-tokenlogs-02 | `eafac9bcfd37d61b3c47af1a3b3121795efc8b38dd9cc0a5b913674cacd0ef5a` | 0:06.44 | 4693444 |
| AspisStateTokenStage9 | STATE1-r9-tokenstage-02 | `858cd97c5458182c178d7975c8bcd6781cb1f4cfb1214e52fc03f1ee77f5756b` | 0:02.61 | 4555096 |
| AspisStateWriteBounds9 | STATE1-r9-bounds-03 | `064986623bc47bd7bbfa200f1ff36385552f76bad5bf55055653d1550202d698` | 0:03.94 | 4694012 |

[STATE-ROUND9-REUSE.json](STATE-ROUND9-REUSE.json) freshly hashes 1,159 unchanged repository import sources against prior successful receipts. This is a focused compile against existing X20 objects, not a coherent full replay. The first metadata-validation pass identified missing older receipt chains for additional round-33 imports; rounds 7-12 supplied them without recompilation. The record validator rejected planted wrong hashes, sorryAx and nonliteral LEAN_PATH, then accepted the final records. Every attempt records literal expanded LEAN_PATH in both fields and the command.

[STATE-ROUND9-AXIOMS.json](STATE-ROUND9-AXIOMS.json) records final declaration inventories. All 59 distinct names already occur in STATE round 6 or P1-ACC round 32/33 inventories after optional AspisX2 qualification. This does not discharge emitted externals. No package replay, emission, Rust/SBF build, wallet operation or key cleanup ran. Host source writes stayed in W/state-1; fv_slot wrote its normal receipts.

## Precise remaining work

1. Resolve System payer exclusion for the **actual seeded marker construction** without pretending it is an off-curve PDA. Either derive the selected Pool/System program distinction from the existing occurrence facts and use the owner-check route, or establish another justified route within the existing adopted rows. Neither a blanket non-signer premise nor a cryptographic no-key premise has been inserted.
2. Extract AS8I's InitializeAccount3 occurrence from its actual logging runtime, with root accounts 10 (vault), 9 (mint) and 11 (token program), and derive fresh-vault exclusion. The completed deposit/withdrawal results connect plans, root indices, parses and exact transfer log entries, but are stage results; source-handler/dispatcher composition still has to consume them.
3. Reconstruct AS8I/AS8C/AS8D copied/read lengths at every actual WRITE predecessor and prove the account type/address exclusions. ASQ8 now has every WRITE bound on its full computed log; it still needs target exclusion for arbitrary old markers, alongside fresh marker/payer exclusion.
4. Compose the source-derived System, token, verifier and WRITE cases over each actual handler log, then dispatch and apply adopted RuntimeFaithfulPool6 to RootSuccess. Do not replace this step with a generic “all entries preserve markers” premise.

Still explicitly out of scope: new-marker MARKER-SIZE work (P1-ACC), sequence induction, NULLIFIER composition, one-note/one-nullifier extraction/binding, vault conservation/CUSTODY-TRACE20 and deposit correctness. No successful-root marker mutation witness has been compiled. The complete marker-preservation target remains open.
