# Aspis trust inventory additions (Stream A lead, 2026-11-12)

Status: rows for the Aspis pin, added by the lead under the owner's decisions of 2026-11-04 (runtime class), 2026-11-10 (only std/SDK/runtime items may be rows) and 2026-11-12 (account write boundary: SDK/std rows instantiated at listed call sites, carried as named hypotheses). Nothing proved; target not yet established. Instantiation lists cite the on-chain workers' records (future-version 8c7fec164cf, evidence/aspis-extraction-20261112/onchain/README-stage2b.md). The Pool program's list is pending and will be appended.

## Row: AccountWriteBoundary (instantiation of S2TrustedSdkBorrow + TrustedStd, carried by RuntimePersistence)

Class: SDK/std rows at listed call sites. Not an Aspis trust row: each listed function's body is one SDK borrow and one assignment or fill, no arithmetic, no branch on data, no read; the grammar check (Pool worker's tool, planted negatives) is the evidence that this is a fact. Carried as a named hypothesis in the trust-inventory structure of the top theorem; never a Lean `axiom`.

Contract shape (per call): after the call, the account's data equals the old data with the stated bytes at the stated offset (or the stated fill), or its lamports equal the stated value; every other field of that account and every other account are unchanged; a failed borrow is an error return with nothing changed.

Instantiations, verifier program (programs/r1-cost-probe/src/r1_pool_adapter.rs at aspis-next 8ba85f1946b):
| function | lines | operation | contract | callers | order |
|---|---|---|---|---|---|
| write_zero_data(account) | 5 | try_borrow_mut_data; data.fill(0) | data := all zero bytes, same length; else unchanged | close_checkpoint (line 1053) | 1st write |
| write_lamports(account, lamports) | 5 | try_borrow_mut_lamports; **handle = lamports | lamports := v | close_checkpoint (lines 1054, 1055) | 2nd, 3rd writes |

Grammar note: write_zero_data's written value is the literal 0 over the whole slice (a constant fill, not a parameter). Accepted as a grammar case "fill with a literal over the whole borrowed slice"; `<[u8]>::fill` cannot panic. The sum written by the third call is computed before any write with the frozen overflow check, in translated code.

Gates recorded by the worker: write-route gate over the LLBC (no other call of a mutable handle), bodiless-Aspis gate (exactly these two), no account read after the first write, frozen write order, differential test on 240 cases comparing complete data and lamports of every account including rejections. Owed: the grammar checker run with planted negatives (tool not yet committed); the devnet rejection case.

## Row: RuntimeSha256Value (existing; realisation updated for Aspis)

SolanaDigest::digest_into is the only target_os site reached from the entry (target-os.tsv, 78 sites in four crates). SBF realisation: the sol_sha256 syscall called directly (three lines, the only unsafe block); host realisation: solana_sha256_hasher::hashv. Both realise H; the reply value is trusted as SHA-256 of the ordered request slices. Conditions: the call site passes the write-boundary grammar check (one syscall, slices and output buffer are parameters, no logic); the fidelity run compares every Merkle parent and transcript digest host against SBF on the recorded transcripts.

## Row: CoreIteratorAny (new, same class as CoreSliceIteratorModel HM-B)

Iterator::any over core::slice::ChunksExact<'_, u8> (merkle_verdict: chunks_exact(8).any). Semantics: the Rust core library at the extraction toolchain, for this instantiation. Kept as a bodiless external because every rewrite adds a check per element. Discharge: the Aeneas library definition of 0d21a9ec if it has one (X3's probe table decides), else the row stays with the exact call site.

## Row: CoreArraySliceOps (existing HM-D; member confirmed)

core::array::map at eleven sites (several in the Poseidon evaluation). Already a member of HM-D ("Array::map, slice/array PartialEq, slice windows, slice first, RangeFull"); the eleven call sites are listed in std-external-callers.tsv. Same discharge route as above.

## Constants

Program ids and the loader id are emitted as calls that compute the value. Rule "constants by value, checked by hash": the manifest carries the evaluated value from the build, and the fidelity run checks the emitted computation reproduces it.

## Compute

Rewrite round against the frozen program on the two recorded payments: +1,234 CU each (+0.10 percent), all from expand_values (one added range check per value). Within the round gate (soft stop at 1 percent on the heaviest worst case, 5 percent per function). The ELFs carry no function symbols, so the per-function delta is the per-item instruction count from the measurement build plus replays, not a symbol-level diff; the gate reads that as the measure.

## Externals re-classed against the native-library emission (8c7fec164cf)

Rule (zk-73, agreed): against the Aeneas 0d21a9ec library, the generated external template declares as axioms exactly what the library does not define; every other std item the emission uses is a library definition and leaves the trust list. Result for the verifier program (ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv): 23 std items remain external and keep rows (HM-B members: array IntoIter into_iter/next; HM-C members: Option branch/copied, Result clone/unwrap_or_else; HM-D members: array map, array eq/ne, slice first/starts_with; CoreIteratorAny: Iterator::any, slice Iter::any; TrustedStd: black_box, Range clone, str::as_bytes, str::from_utf8 (new member), error/iterator types; allocator: Vec try_reserve_exact/into_boxed_slice; S2TrustedSdkBorrow: RefCell/Ref/Rc and Ref::deref). Gone after the rewrite round: Rev<I>::fold, alloc::fmt::format with String::deref. The X1-era items not in this list (Iterator::fold variants, ChunksExactMut, RangeInclusive, Option and_then/eq, Result is_err, array IntoIter fold, Box try_from, chunks_exact_mut) are now library definitions of 0d21a9ec and are no longer trust items. Two items new since the rewrite need their use named: core::str::from_utf8 in close_checkpoint (line 1039) and str::as_bytes in program_id (the constant-by-value computation).

## Named uses (from the source at aspis-next 8ba85f1946b; both present in the frozen text, visible now because close_checkpoint translates)

- core::str::from_utf8, close_checkpoint (r1_pool_adapter.rs 1042-1043; frozen 1042): decodes the checkpoint account's derivation seed from the close instruction's data[2..] after pool_route::is_close_checkpoint; on the ACCEPT path of the close instruction (rent recovery, not payment acceptance); result passed to Pubkey::create_with_seed(base.key, seed, program_id), which must equal the checkpoint key. Row TrustedStd member str::from_utf8 with a two-directional contract: Ok with a str whose bytes are exactly the input when the input is valid UTF-8, Err otherwise (mapped to InvalidInstructionData before any write). The account-to-base binding rests on create_with_seed (SDK/runtime row: hash of base key, seed bytes, owner; rejects seeds over 32 bytes inside the SDK item) plus this byte identity. The payment verification path does not call from_utf8.
- str::as_bytes, deployment_ids::program_id (deployment_ids.rs 55): compile-time decoding of the two program identifiers from the build environment strings; constant by value; the manifest carries the evaluated values and the fidelity run checks the emitted computation reproduces them. Not on any run-time path.

## AccountWriteBoundary: Pool program instantiation (future-version 69ff8c62363, aspis-next d78cbfaa403)

| function | lines | form | contract | callers |
|---|---|---|---|---|
| account_write.rs::write_account_data_v1(account, start, end, bytes) | 9 | 2 (copy of a parameter slice at parameter bounds) | after Ok: data = old data with bytes at start..end; every other field and account unchanged; failed borrow returns the borrow error, nothing changed; precondition start <= end, end - start = bytes.len(), end <= data_len | the four handlers, writes in frozen order per write-boundary.md |

The Pool has no direct lamports write (lamports move only through System and Token program invocations). Grammar checker (strict token matcher over the three forms) passes this function and the verifier program's two and rejects six planted negatives. Single route passes on source and emission (other mutable-borrow sites are legacy pair_processor code behind a feature flag with no emitted definition). Handler state comparison: 1,083 recorded handler calls (22 accepted, 1,061 rejected), every account's data and lamports before and after byte-identical between frozen and rewritten trees.

Lead decisions: (1) the range precondition moves to the pure caller as an explicit error (not a possible panic inside the boundary), so the boundary's contract is total on its precondition and the precondition is discharged in translated code; the rejection class changes from abort to error for inputs that cannot occur on the frozen path (offsets are computed from decoded layouts), to be noted in the round record and accepted by the mutant and replay gates. (2) "No read after the first write" must be checked by the control-flow tool over the emission, not by reading; the two textual flags are to be closed by that tool. (3) New runtime row RuntimeStackHeight for runtime_stack_height_v1 (one-line wrapper of the stack-height syscall; SBF realisation the syscall; host realisation to be stated explicitly, with the CPI-depth assumption it carries). (4) Rent (SDK type with an f64 field, opaque by flag): name its use; if on the path, an HM-A member with the exact method and the value it returns in the deployed runtime.

Compute, recorded payments, Pool worker's tree: transfer 1,232,920 to 1,231,515 (minus 1,405); withdrawal 1,239,440 to 1,239,577 (plus 137). Within the round gate. Deposit, checkpoint and initialize not measured: to be measured on the merged commit.

## Pool program externals (W/x7/runs/4dceeaab48e/pool/externals.tsv, 69 rows; current for aspis-next head), mapped 2026-11-14

Full map: ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv. By row: S2TrustedSdkBorrow 9 (AccountInfo read side, RefCell/Ref/Rc); SdkInstructionBuilders 9 (new, HM-A class); CoreOptionResultCombinators (HM-C) 8; SdkTypeModels (HM-A) 7; SdkConstant 7 (loader ids, system and native loader ids, legacy SPL Token id, stack-height constant: by value, checked by hash); CoreArraySliceOps (HM-D) 6; RuntimeRent 4 (new); CoreSliceIteratorModel (HM-B) 3 (new member: slice Chunks in poseidon2::hash_fields); SdkAddressDerivation 3 (new); allocator + TrustedStd 2; RuntimeCpi 2 (new); RuntimeReturnData 2; TrustedStd 2 (str::from_utf8, Utf8Error); RuntimeSha256Value 1; RuntimeClockSlotBinding 1; AccountWriteBoundary 1; RuntimeStackHeight 1 (new); FLAG 1 (MaybeUninit type: name where it enters).

New rows (lead may add, same classes as accepted rows; to be reported to the owner):
- RuntimeCpi: the System program and the SPL Token program, invoked with invoke/invoke_signed, execute their published instruction semantics; the contract is stated on the encoded instruction bytes (from SdkInstructionBuilders) and the account state after. The owner accepted SPL Token transfer as a runtime-class trust row on 2026-11-11; System create_account / assign / allocate / transfer and their seeded forms are the same class.
- SdkInstructionBuilders: solana-system-interface and AccountMeta constructors produce the exact instruction bytes and account metas of the pinned SDK version. Pure data; a later step may replace them with emitted definitions if the translator accepts them.
- SdkAddressDerivation: find_program_address / create_program_address / create_with_seed compute the address as SHA-256 of the stated bytes, with the off-curve rule for program addresses (syscall on SBF, SDK code on host).
- RuntimeRent: the rent sysvar's parameters of the deployed cluster, carried by value in the manifest; minimum_balance and is_exempt as SDK arithmetic over them. Uses to be named.
- RuntimeStackHeight: as recorded 2026-11-12.

To name before the rows close: str::from_utf8 in nullifier::pool_v1_pair_forest_marker_seed_str_v1 (nullifier.rs:134): which bytes are decoded, and whether they are always valid UTF-8 on the accept path (an Err must be a rejection before any write); MaybeUninit (type only): where it enters.

## From the Pool follow-up record (future-version evidence/aspis-extraction-20261112/pool/followup/README.md, X2d)

- RuntimeStackHeight, closed: host realisation is the constant TRANSACTION_LEVEL_STACK_HEIGHT = 1 (solana-instruction 2.3.3 lib.rs:290); SBF realisation the sol_get_stack_height syscall (invocation depth); it feeds require_transaction_level_invocation_v1 (processor.rs 797-803, CpiInvocationForbidden). Direction of transfer, recorded in the row: the host value admits every invocation depth the chain admits at depth 1, so the host program's accepted set contains the deployed one at that check. Statements of the form "accepted implies P" transfer from the emission to the deployed program; statements about rejection at this check do not. The soundness headline is of the first kind.
- RuntimeRent: six executed uses at d78cbfaa403 (Rent::get at dispatch, minimum_balance(n).max(1), is_exempt; lengths 384, 768, 165, 192, 8,256, 208); value (128+n) x 5,080 lamports at the PIN2 run, solana-rent 2.2.1 formulas. Re-keying to the head requested from zk-db.
- Range checks moved into the pure callers (lead decision 2026-11-12): done for all four handlers, each with the error the frozen handler returns for a malformed account of the same kind, and an argument per write why no input the frozen program accepts reaches it.
- Four-handler compute (Pool consumed, incl. CPIs; LiteSVM): initialize 103,898 frozen / 104,946 now; deposit 1,070,123 / 933,284; checkpoint 1,152,932 / 1,003,063; settlement transfer 1,232,920 / 1,231,676; withdrawal 1,239,440 / 1,239,730. Heaviest measured case 1,239,730, below the freeze reference 1,262,410. Absolute initialize and deposit figures are LiteSVM's (its bundled SPL Token differs slightly from devnet's), columns compare with each other.

## Named uses closed (Pool), 2026-11-14

- str::from_utf8 at nullifier.rs:134 (pool_v1_pair_forest_marker_seed_str_v1): decodes the 32-byte marker seed produced by pack_pool_v1_pair_forest_marker_seed_v1 (nullifier.rs:53-71), which writes every byte as `(word >> ..) & 0x7f`, so every byte is below 0x80 and the input is ASCII. Both call sites take the seed from that pack: nullifier.rs:153-156 directly, and processor.rs:601 through PlannedPairForestNullifierMarkerV1, whose only constructor (plan_pair_forest_nullifier_marker_consumption_v1) takes `seed` from pool_v1_pair_forest_nullifier_marker_address, i.e. from the pack (checked by the lead in the source at aspis-next 0e08c52c3ca). Row: TrustedStd member str::from_utf8 with the contract "a byte array whose bytes are all below 0x80 decodes Ok to the same bytes". The Err branch is unreachable on every path; the row does not rest on its error position (at processor.rs:601 an error would follow earlier settlement writes).
- MaybeUninit (Pool): a type declared by the translator (TypesExternal_Template.lean:41) and referenced by no emitted definition (grep over the Pool emission). It comes from aspis_core::r0::heap::uninit, used only on verifier-side paths in loaded crates. No row. Verifier side: heap::uninit is not reachable from the verifier entry (X1, 2026-11-12) and the 4dceeaab48e verifier emission references neither heap::uninit nor MaybeUninit; no row.

## RuntimeRent closed (zk-db re-key to aspis-next 0e08c52c3ca, source read, 2026-11-14)

No Rent use changed between d78cbfaa403 and the head (only pair_forest.rs changed, no line mentioning Rent, minimum_balance or is_exempt). Executed uses: Rent::get at dispatch for all four handlers (processor.rs 668/682/696/711) and in create_or_allocate_pda (319); minimum_balance(n).max(1) at processor.rs 346 (n = 384, 768, 165, 192, 8,256) and 412 (n = 208); is_exempt at pair_forest.rs 421 (n = 384, 768, 8,256, 192) and processor.rs 611 (n = 208). Excluded: processor.rs 727 (opt-in audit feature, off by default) and test code.
Row contract: the rent sysvar's parameters of the deployed cluster (lamports_per_byte_year, exemption_threshold) are carried by value in the manifest; minimum_balance(n) = (((128 + n) * lamports_per_byte_year) as f64 * exemption_threshold) as u64 and is_exempt(b, n) = b >= minimum_balance(n) (solana-rent 2.2.1 lib.rs 93-102). The f64 step is SDK code and is why the Rent type is opaque in the emission; the row carries the computed minimum balances for the six lengths by value (at the PIN2 run (128+n) x 5,080 lamports), so no floating-point semantics enter the proofs. Open: confirm the cluster rent parameters at the pin's deployment, recorded with the manifest.

## Verifier program: SDK and runtime externals mapped (2026-11-14; prompted by zk-73's gate ix rule C)

The verifier's earlier map (r2) listed std items only; its SDK and runtime items are now mapped in their own file, ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv (from W/x7/runs/4dceeaab48e/verifier/externals.tsv), so no verifier row borrows from the Pool map. Two items had no row:
- solana_account_info::AccountInfo::try_lamports (close_checkpoint, r1_pool_adapter.rs 1044-1052: `base.try_lamports()?.checked_add(checkpoint.try_lamports()?)`, the sum taken before the three writes): S2TrustedSdkBorrow, read side (borrow of the lamports RefCell, value read; a failed borrow returns Err before any write).
- solana_msg::sol_log (lib.rs:55, error path): new runtime row RuntimeLog: writes to the transaction log only; no effect on account state, return data or the instruction result; nothing in the model observes it. Same class as RuntimeReturnData; reported to the owner with the other new rows.
