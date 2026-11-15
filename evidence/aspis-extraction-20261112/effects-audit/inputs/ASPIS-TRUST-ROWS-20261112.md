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

## Corrections after the source check of 2026-11-14 (Stream C reviewer, pinned crates from Cargo.lock at a2e8a2a9e20; 32 supported, 9 partial, 4 not supported of 45)

Governing rule, stated once: every external's contract is the behaviour of the DEPLOYED Solana runtime (SBF program, validator, agave 4.2.1 crates as the reference reading). Host stubs (sol_invoke_signed, sysvars, return data, stack height) are not realisations of the contract; a host-build test is no evidence for any external's contract, and no proof may use host stub behaviour. Where an Aspis host cfg branch exists (stack height), it is recorded as such.

Rows corrected:
- RuntimeCpi. Realiser: the validator, not the SDK (solana-cpi 2.2.1 lib.rs:300-326 only calls sol_invoke_signed_rust; the account refresh is solana-program-runtime cpi.rs:1234). Contract after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state; key, is_signer, is_writable, executable and rent_epoch are unchanged; read-only accounts are untouched. The callee's semantics (System create_account/assign/allocate/transfer and seeded forms, SPL Token instructions) are part of the row and are checkable against no SDK crate: they rest on the program versions deployed on the cluster, recorded in the manifest. The CPI read-back boundary (R2F) copies exactly the refreshed fields (owner, lamports, data).
- RuntimeRent. The 5,080 lamports per byte is the devnet cluster sysvar value recorded at the PIN2 run and in X2d's post-states (for example 336 x 5,080 = 1,706,880 for the marker), not the SDK default (3,480 x 2.0 = 6,960). The row carries the recorded cluster value by manifest; the deployment of the pin re-records it.
- RuntimeStackHeight. Host realisation: Aspis's own cfg branch (processor.rs 786-795) returns the constant 1; the SDK's host get_stack_height returns 0. Since runtime_stack_height_v1 is opaque in the emission, the host branch does not enter the proofs; the direction of transfer recorded earlier stands (the emission must not be used for rejection facts at that check).
- SdkAddressDerivation (create_with_seed). It is SDK code on both targets (only the inner hashv differs); it has two rejections, seed longer than 32 bytes and owner ending in "ProgramDerivedAddress" (IllegalOwner, solana-pubkey 2.4.0 lib.rs:531-537); both are part of the contract.
- S2TrustedSdkBorrow, accessors. lamports(), data_len(), data_is_empty() use RefCell::borrow and abort (panic) on a conflicting mutable borrow; they do not return Err. Contract: return the value, or abort the instruction. Obligation added: at each call site no mutable borrow of that account is outstanding (with the write and read-back boundaries confining mutable borrows to their bodies, this is a check over call sites; not yet done). AccountInfo::clone is an Rc clone sharing the borrow cells.
- CoreSliceIteratorModel, slice::chunks: precondition chunk size != 0 (panics otherwise); the Poseidon call site passes a constant.
- RuntimeReturnData: contract is the SBF runtime's (host set is a no-op, host get returns None).
- Rent::get, Clock::get: contract is the SBF sysvar read (host stubs return Err(UnsupportedSysvar)).
- SdkInstructionBuilders: they allocate and call bincode::serialize(..).unwrap(); contract: produce the stated instruction bytes and metas, or abort on allocation failure. "Pure data" withdrawn.
- Allocator + TrustedStd, Vec::into_boxed_slice: calls shrink_to_fit; any reallocation is the allocator's (AllocatorABICompilerSourceToELF).

Supported as stated (selection): solana-rent minimum_balance / is_exempt formulas; TRANSACTION_LEVEL_STACK_HEIGHT = 1 and the SBF stack height = instruction stack length; create_with_seed hashing base || seed || owner after the length check; try_borrow / try_borrow_mut failure returns Err(AccountBorrowFailed) leaving the flag untouched.
Not yet checked: program-id and loader-id values against the manifest; whether any Pool caller holds a mutable borrow when a panicking accessor runs; the marker-seed ASCII argument (checked by the lead in source, not by the reviewer).

## Obligation discharged by check: no panicking accessor under an outstanding mutable borrow (Stream C, aspis-next cfcb11d3f2a, 2026-11-14)

At the deployed features (verifier `aspis` = pool-adapter + one-tx; Pool r1-split-checkpoint + pair-forest-source-invariant-audit + pair-forest-source-result-invariant-audit) no call of lamports(), data_len() or data_is_empty() can run while a mutable borrow of the same account or an alias is outstanding. The only three mutable-borrow sites are the write-boundary bodies (account_write.rs:20 write_account_data_v1; r1_pool_adapter.rs:1094 write_zero_data, :1103 write_lamports), which contain no accessor calls and no account-taking callees; their guards drop on return; callers read data_len() before the call; close_checkpoint uses try_lamports() (Err, not panic). Alias guard: require_unique_accounts (processor.rs:157) runs before the boundary writes in all four deployed Pool handlers; close_checkpoint has no uniqueness check, but create_with_seed rules out checkpoint == base and its writes are sequential and self-contained. The claim is stated "at the deployed features": non-deployed code violates it (verifier lifecycle and measurement entries without one-tx/pool-adapter; Pool pair_processor.rs:543-548 under pair-afterstate-evidence), none of it in the emission. To redo for the CPI read-back bodies when R2F lands. A source check, not a proof.

## Verifier std map rebuilt from the emission's own externals table (2026-11-15)

zk-73 found core::option FromResidual::from_residual (Option `?`) without a row; a full check found one more, Box<[T]> -> Box<[T; N]> TryFrom. Cause: the r2 map was built from the std-external-callers list at 8c7fec164cf, which omitted items with no direct Aspis caller. ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv is rebuilt from W/x7/runs/4dceeaab48e/verifier/externals.tsv itself (every std row, functions and types; 0 unmapped) and supersedes r2 for the verifier. New members: Option from_residual under HM-C; Box try_from under allocator + TrustedStd (Ok iff the slice length is N, same allocation; Err returns the box unchanged). Rule from now on: every program map is generated from that program's externals.tsv, never from a caller list; zk-73's gate ix-c2 checks it independently.

Correction (2026-11-15): the superseded r2 verifier map missed THREE std items, not two: Option from_residual, Box try_from, and core::option PartialEq<Option<T>>::eq (no Aspis caller in the LLBC, so the caller list omitted it; my own check matched it to a differently-named row by its short name). Found by zk-73's independent coverage check C2 (fv_emit_gate_extmap.py, run against d5be496dbdf as the historical control). The rebuilt map ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv covers all three; C2 passes both programs (verifier 50 rows, Pool 69, exact matches) at 4dceeaab48e, d78cbfaa403 and the head against research 0ab843154e4, with rules C and D passing.

## Round 2f (aspis/r2f-cpi-read-20261114 17ac974ab2e): CPI read-back boundaries and the moved-read clause (2026-11-15)

New instantiations, Pool program, programs/aspis-pool/src/account_write.rs, opaque by name in the emission:
- invoke_copy_v1, invoke_copy_two_v1, invoke_signed_copy_two_v1: each makes exactly one invoke / invoke_signed, then copies out by value the owner, lamports and data of accounts passed to that call, by index; the call's error is returned unchanged (no copy on error). Rows: RuntimeCpi (post-state of each passed writable, non-executable account = callee's owner, lamports, data length and bytes) + S2TrustedSdkBorrow (read side). Grammar form 4: one call, then N read borrows of named passed accounts, returned as values; no check, no branch on data. Per-site list (handler, call, accounts copied) to be appended when the lane delivers it.
RuntimeCpi, added clause (the "form V" moved reads): a read moved to before the first CPI of a handler is equal to the read after it when the runtime fact holds for that account: a CPI changes no account it is not passed as writable (read-only and unpassed accounts are untouched), and it never changes key, is_signer, is_writable or executable of any account (validator refresh: lamports, owner, data length, data only, for writable non-executable passed accounts; source check of 2026-11-14 against solana-program-runtime cpi.rs). Each moved read must be listed with the reason it holds (account not passed, passed read-only, or field never refreshed); the lane's table and gate step check every moved read against this clause mechanically. A moved read that does not fall under one of the three reasons is a fidelity defect, not a trust row.
RuntimeCpi, added clause (successive calls on one account; answer to Stream C's R2F-fix review, sc-r2ffixreview-20261115 initialize.md item 3, 2026-11-15): when one handler passes the same account writable to calls c1..cn in order, the pre-state of that account at call ck is the post-state given by the contract of c(k-1), and at c1 the value in place before c1. It is never a value read before an earlier call. The post-state of a call is stated against that pre-state. Instance: in initialize the vault is passed writable to the vault creation (System create, infos [payer, vault, system]) and then to InitializeAccount3 (infos [vault, mint, token]). The InitializeAccount3 contract takes as the vault's pre-state the creation's post-state (owner = SPL Token, lamports = the creation amount, data = 165 zero bytes), not the pre-creation System-owned empty account. The invoke_copy_v1 copy (processor.rs:1015) equals InitializeAccount3's post-state on that input. The AccountInfo the code passes to the second call is an Rc clone that shares the lamports and data cells, so at the deployed runtime that clone holds the creation's post-state. The model has to thread the account state through the calls in source order. A Lean contract or abstraction function that feeds the pre-creation value into the second call does not describe the execution: that is a model-fidelity defect, the model-side form of the stale-read finding F2, and not a trust row.
Pool map: the three functions are added as RuntimeCpi + S2TrustedSdkBorrow rows below; the Pool map is regenerated from the 2f emission's externals.tsv when its path is sent, per the rule that maps are generated from each program's own table.
Borrow-overlap rerun on round 2f (Stream C, 17ac974ab2e, source and SDK reading, 2026-11-15): no finding at the deployed features. The three CPI read boundaries take only shared borrows (try_borrow_data, then lamports() and owner by value); the only deployed RefMut remains write_account_data_v1, whose body calls nothing. lamports() inside a boundary runs while a data Ref is held, but on a different RefCell, and the Pool has no mutable lamports borrow. The SDK's invoke_signed guards (try_borrow_mut_* per writable account) drop before the call. No deployed caller holds a Ref or RefMut across a boundary; require_unique_accounts still runs before the first boundary and write in all four handlers. The comment at account_write.rs:30-33 overstates (true only of deployed handlers); passed to zk-73 for the comment batch.

## S2TrustedSdkBorrow, entry clause (row id S2-ENTRY) and obligation O-BORROW (2026-11-15; asked by zk-73 for Stream C's Pool whole-handler differential tests, streamc/pooltests-20261115)

Before this entry the rows did not state the borrow state at handler entry. Line 107 and the 2026-11-14 check cover the accessors under a mutable borrow, and line 114 covers try_borrow failure. The entry state is added here, in the accepted SDK class.

S2-ENTRY (SDK row: solana-program-entrypoint 2.3.0 as locked at 43f80fd9d67, lib.rs:413-426 and 470-480; Pool entry via `entrypoint!(process_instruction)`, processor.rs:62). Contract at the call of process_instruction:
- each non-duplicate AccountInfo has its own freshly created Rc<RefCell<..>> for lamports and data, with no borrow outstanding;
- a duplicate entry (dup marker) is an Rc clone of the earlier AccountInfo, so it shares both cells.
So at handler entry no borrow of any account cell is outstanding, and two AccountInfos share cells exactly when they are the same account.

What S2-ENTRY does not say: it does not say that every try_borrow_data / try_borrow_mut_data in a deployed handler succeeds. That is a property of the Pool's own code: its borrow scoping, and the rejection of duplicate accounts before any write. Under the owner decision of 2026-11-10 it cannot be a trust row. It is obligation O-BORROW, to be proved after the pin.

O-BORROW. In every deployed Pool handler, started in the S2-ENTRY state, no try_borrow(_mut)_data or try_borrow_mut_lamports returns AccountBorrowFailed, and no accessor aborts. The intended discharge uses three facts:
- S2-ENTRY;
- mutable borrows are confined to the write-boundary bodies, and shared borrows to the read-back bodies, with every guard dropped on return (the check of 2026-11-14 and the 2f rerun at 78383eb0b99, to redo at the pin head);
- duplicates are rejected before the first borrow that could alias. require_unique_accounts (processor.rs:395) is called at pair_forest.rs:1268, 1791, 2909 and 3519 at 43f80fd9d67. Correction, same day: that is all four Pool handlers. zk-73 confirmed the lines, and the lead checked the enclosing functions at 43f80fd9d67:
- 1268 is in plan_deposit_transfer_v1 (deposit; first mutable borrow at 1346);
- 1791 is in plan_pair_forest_spend_layout_v1 (settlement, which includes the terminal withdrawal; first at 2585);
- 2909 is in process_pair_forest_initialize_with_runtime_v1 (initialize; first at 3346, write_account_data_v1);
- 3519 is in process_pair_forest_checkpoint_with_runtime_v1 (checkpoint; first at 3628).
In each handler the check comes before the first mutable borrow. The frozen 3d700effcab has initialize's check at 2002, and its first try_borrow_mut_data at 2114.
close_checkpoint is the verifier program's handler (r1_pool_adapter), not a Pool handler. O-BORROW covers it too, through the create_with_seed and sequential-write argument at line 119.
The borrow-confinement check is on zk-73's final-head gate list, and is to be redone at the pin head.

Consequence for the model: with O-BORROW proved, the model does not carry borrow state. Each borrow external refines to its success branch on the deployed entry domain.

Consequence for the tests: Stream C's five non-equivalence classes (W1, S1, D1, C1, I1) each need a borrow held across the handler call. That input is outside the S2-ENTRY domain. They are recorded as outside the deployed entry, not as findings. They stay in the test record as evidence that the frozen and head programs differ off that domain, and they become findings if O-BORROW fails. Nothing proved; target not yet established.

## Library model-fidelity notes (Aeneas native library 0d21a9ec): definitions that differ from Rust (2026-11-15)

LF-1, Vec.insert is stricter than Rust. Found by zk-73's lane Y2, cases c04 and c05, record y2-libwrites/ on future-version. The lead read the text at backends/lean/Aeneas/Std/Alloc/Vec.lean:182-190, host copy tp3-xp/aeneas-src.
- The Lean definition requires i < length and otherwise fails with arrayOutOfBounds.
- Rust's Vec::insert accepts i == len (it appends) and panics only for i > len.
- So at i == len the model fails where Rust succeeds.
The model's failure is not Rust's panic, and must never be read as one.

Direction. The usual reading is that "the failure set is a superset, so a theorem is only weaker". That holds for statements about the model alone. It is not the direction a refinement needs:
- Soundness transfers "Rust accepts → P" from "model accepts → P" only if every accepted Rust run is an accepted model run.
- A Rust run that reaches Vec.insert at i == len and goes on to accept has no accepted model counterpart. A theorem about the model then says nothing about that run.
- So a reached Vec.insert at i == len breaks the refinement. It does not just weaken it. (Compare RuntimeStackHeight, whose recorded direction is the safe one.)

Reach at 80a44547ef4:
- Neither on-chain emission reaches Vec.insert. No on-chain external names Cell, which is the silent-loss case Y2 found.
- Y2's gate (x) passes for both programs: 40 mutable-borrow library definition-case pairs keep their write. It also confirms TryFrom &mut [u64] → &mut [u64; 416] (case a12), the E2 keep.
- So LF-1 does not affect the on-chain obligations at this head. Gate (x) and this note are to be redone at every pin move.

The client is affected. The prover's sorted_unique_indices relies on insert at len, so the client emission fails where the Rust succeeds. For privacy that is a fidelity defect of the client model. It is to be fixed either by the client lane (zk-72; a source form that does not insert at len, or a corrected library definition under the library-patch rules) or by a proof that the call site never has i == len. It cannot be fixed by a trust row. Nothing proved; target not yet established.

LF-2, allocation failure is not modelled; one note for every allocating operation. Source: zk-72's library-model audit, framed by zk-73, checked by the lead.
- Vec.with_capacity ignores its argument: 6 verifier uses, 6 Pool. Vec push and growth, to_vec, Box::new, into_boxed_slice and the SDK builders likewise succeed in the model wherever the heap would be exhausted.
- In Rust on SBF, capacity overflow panics, and allocator exhaustion (the bump heap returns null) aborts through handle_alloc_error.
- Direction: model runs contain Rust runs, the same direction as RuntimeStackHeight. Statements of the form "Rust accepts → P" transfer. Statements about rejection or abort at an allocation site do not.
- The AllocatorABICompilerSourceToELF row and the SdkInstructionBuilders contract ("or abort on allocation failure") already say Rust may abort. This note states the model-side consequence for all of them at once.
- Availability, meaning whether a deployed instruction runs out of heap, is a measured obligation outside the proof. Stream C's H1 (initialize high-water) belongs there.

LF-3, Enumerate's count uses a checked +. IteratorEnumerate.next increments the count with checked addition, so the model fails where Rust (overflow checks off, rustc_inherit_overflow_checks) wraps. That is the direction that breaks refinement, so it needs a discharge.
- Uses at 80a44547ef4: verifier 5, Pool 9.
- The lead checked every inner iterator in both emissions. All are slice-backed: core.slice.iter.Iter or ChunksExact, 4 + 6 in the verifier and 18 in the Pool, counting the definition and the loop forms.
- Discharge. The increment happens only after the inner iterator yields an item, so the count before it is less than the number of items yielded, which is at most the slice length, which is at most Usize.max. So count + 1 <= Usize.max.
- This is one generic lemma over the HM-B slice-iterator model (the iterator yields at most len items), not one obligation per site. Sites with a non-slice inner iterator, of which there are none now, would need their own bound. The site list is redone at every pin move.

LF-4, the Usize width. Aeneas Std defines Usize and Isize with System.Platform.numBits (Scalar/Core.lean:53, 63), which is 32 or 64 and which the kernel cannot reduce.
- Statements are either proved width-generic or take the named hypothesis PlatformWord64 : System.Platform.numBits = 64. That is the SBF target fact (64-bit pointers), in the compiler and target class (AllocatorABICompilerSourceToELF).
- It is never a Lean axiom, never discharged by native evaluation (no ofReduceBool), and is listed in the axioms audit of every top statement that uses it.
- The hypothesis is consistent: numBits is specified as 32 or 64.

Arithmetic, matched against S1.
- In function bodies, + - * << >> are emitted as wrapping_* (overflow checks off). That is the operation set the S1 list classifies.
- / and % use the checked instances. They fail on a zero divisor exactly where Rust panics. There is no signed division or remainder on-chain, so the MIN / -1 case does not arise.
- Signed arithmetic on-chain is limited to I32 loop counters and two I64 fields. Their wrapping sites are among S1's rows; a gap here would be an S1 defect.
- Shift amounts are masked by wrapping_shl and wrapping_shr, as in release Rust; the narrowing casts are in shift-cast-bounds.tsv.
Nothing proved; target not yet established.
