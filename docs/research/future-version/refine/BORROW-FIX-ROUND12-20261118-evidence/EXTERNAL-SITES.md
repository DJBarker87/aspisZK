# ExistingSamePage external-site table

This is a source inspection of the candidate one-unit, eight-info execution, not a proved reached-call trace. The common tuple is `a`, master is `a 0`, lane `a 1`, current page `a 2`, mint `a 3`, source `a 4`, depositor `a 5`, vault `a 6`, Token program `a 7`. Settlement infos are `[a 4,a 3,a 6,a 5,a 7]`. Distinct keys remain the round-10 domain. No fresh-page branch is selected.

`M` denotes a 384-byte emitted master encoding, `L` a 768-byte emitted encoding of a validated index-1 lane, and `P` an 8256-byte page with filled=2 and the lane root at slot 1. The master, lane, commitment, root and prefix encodings are defined emitted result terms; their joint SDK realization is still open. `S1,V0` denote the 165-byte source/vault entry images; `S0,V1` their copy-return images. `C` is the emitted transfer instruction. `A` is the emitted page-append payload; its root bytes are a canonical encoder result and its filled bytes are the emitted U16 encoding term.

Source references are to `../../x21env/joint/src/AspisX2/Funs.lean`, installed pin 25693841f3e. A repeated argument in this table always means the same pure external under the same interpretation.

## Environment-dependent observations

| Emitted function | Site and arguments, in handler order | Required result |
|---|---|---|
| `AccountInfo.try_borrow_data` | load / `decode_master_account`: `a 0` | `.ok (.Ok gM,releaseM)` |
| `Ref...deref` | that master guard `gM` | `.ok (Array.to_slice M)` |
| `AccountInfo.try_borrow_data` | load / `stored_lane_bump`: `a 1` | `.ok (.Ok gL,releaseL)` |
| `Ref...deref` | `gL`, reading stored bump at byte 72 | `.ok (Array.to_slice L)` |
| `AccountInfo.try_borrow_data` | load / stored-bump branch of `decode_lane_account`: again `a 1` | the SAME guard/release result |
| `Ref...deref` | again `gL`, for the full lane decoder | the SAME `L` |
| `AccountInfo.try_borrow_data` | select / `validate_lane_current_page`: `a 2` | `.ok (.Ok gP,releaseP)` |
| `Ref...deref` | `gP`, for header/canonical-root/retained-root validation | `.ok (Array.to_slice P)` |
| `AccountInfo.try_borrow_data` | plan / mint parser: `a 3` | `.ok (.Ok gMint,releaseMint)` |
| `Ref...deref` | `gMint` | 82-byte initialized mint encoding with chosen decimals |
| `AccountInfo.try_borrow_data` | plan / source parser: `a 4` | round-10 successful source guard/release |
| `Ref...deref` | source guard | `S1`, amount 1 |
| `AccountInfo.try_borrow_data` | plan / vault parser: `a 6` | round-10 successful vault guard/release |
| `Ref...deref` | vault guard | `V0`, amount 0 |
| `AccountInfo...clone` | settle / `exact_transfer_account_infos_v1`: `a 4`, then `a 3`, then `a 6`, then `a 5`, then `a 7` | respectively the same five infos and their supplied backwards functions |
| `account_write.invoke_copy_two_v1` | settle: `C`, settlement slice, `0#usize`, `2#usize` | `.ok (.Ok (S0copy,V1copy))`; source amount 0, vault amount 1 |
| `AccountInfo.try_borrow_data` | writes / `account_data_len_v1`: again `a 1` | the SAME lane guard/release |
| `Ref...deref` | again `gL`, used only for its length | the SAME `L`, length 768 |
| `AccountInfo.try_borrow_data` | writes / `created_or_account_data_len_v1 none`: again `a 2` | the SAME page guard/release |
| `Ref...deref` | again `gP`, used only for its length | the SAME `P`, length 8256 |
| `account_write.write_account_data_v1` | first write: `a 1`, 0, 768, `inputs.next_lane_image.to_slice` | `.ok (.Ok ())` |
| same external | second write: `a 2`, `A.root_start=128`, `A.root_end=160`, `A.root_bytes.to_slice` | `.ok (.Ok ())` |
| same external | third write: `a 2`, `A.filled_start=56`, `A.filled_end=58`, `A.filled_bytes.to_slice` | `.ok (.Ok ())` |
| `processor.runtime_stack_height_v1` | NOT called by this handler; round-10 dispatcher observation has no arguments | `.ok (1#usize)` retained from round 10 |
| `TRANSACTION_LEVEL_STACK_HEIGHT` | NOT called by this handler; round-10 fixed observation | `.ok (1#usize)` retained from round 10 |
| `AccountInfo.data_len`, `data_is_empty`, `impl.lamports` | no selected-handler call on this branch; round-10 metadata observations, each `a j` | length/emptiness/balance of that info's carried cell, as in round 10 |

The Token validation after the copy calls `parse_legacy_token_account_v1` on `S0copy.copied_data.deref` and `V1copy.copied_data.deref`. Vec deref is defined, not the opaque Ref guard deref. It does not call `try_borrow_data (a 4)` or `(a 6)` again. The lane/page length reads both occur before the first write. `write_root_page_v1` performs two writes and no read between them. Thus these sites do not supply an equal-argument/different-required-byte pair. This source observation does not prove satisfiability.

## Argument-determined SDK observations

Let `bytes(k)` be the chosen 32-byte observation of key `k`, and let `bM,bL,bP,bV,bA` be successful SDK bump results. Seed slices below preserve the emitted order.

| Emitted function | Every selected call-site argument family | Required result |
|---|---|---|
| `Pubkey.create_program_address` | master load: `[MASTER_SEED, master.identity.asset_mint.to_slice, [bM]]`, Pool program | `.ok (.Ok (a 0).key)` |
| same external | lane load: `[LANE_SEED, bytes((a 0).key), [computedLaneId], [bL]]`, Pool program | `.ok (.Ok (a 1).key)` |
| `Pubkey.find_program_address` | page select: `[ROOT_PAGE_SEED, bytes((a 1).key), le64(0)]`, Pool program | `.ok ((a 2).key,bP)` |
| same external | transfer plan: `[VAULT_TOKEN_ACCOUNT_SEED, bytes((a 0).key)]`, Pool program | `.ok ((a 6).key,bV)` |
| same external | transfer plan: `[VAULT_AUTHORITY_SEED, bytes((a 0).key)]`, Pool program | `.ok (vaultAuthority,bA)` |
| `Pubkey...as_ref` | lane address and both vault derivations: `(a 0).key`; page address: `(a 1).key` | each key's SAME 32 bytes as its `to_bytes` observation |
| `Pubkey.to_bytes` | master self-binding: `(a 0).key`; lane master-binding: again `(a 0).key`; transfer token identity: fixed Token id | respectively master.identity.pool, lane.master (the SAME master bytes), master.identity.token_program |
| `Pubkey.new_from_array` | plan / `account_key_or_zero` at indices 8 through 17: `Array.repeat 32#usize (0#u8)` | the SAME zero-byte key at all ten sites; those positions are outside the count used by uniqueness |
| same external | page header's bytes `[8,40)`; transfer identity.asset_mint; source and vault token parser bytes `[0,32)`, `[32,64)`; repeated for the two returned copy images | respectively `(a 1).key`; `(a 3).key`; mint `(a 3).key` and source authority `(a 5).key` / vaultAuthority; the SAME bindings in the copy images |
| `Pubkey...eq` through defined ne wrappers | program ownership checks: master/lane/page owner against Pool, mint/source/vault owner against Token; each required token-program check `(a 7).key` against Token | `.ok true` on each equal pair |
| same external | key-uniqueness comparisons in `require_unique_accounts` (28 pairs `i<j` in 0..7) and every `exact_five_accounts` call (10 pairs in its supplied order) | `.ok false` on every distinct pair |
| same external | master PDA key, lane PDA key, page PDA key; page header pool key against `(a 1).key`; expected mint against `(a 3).key`; parsed source/vault mint against expected mint; parsed source authority against `(a 5).key`; vault key against derived vault; parsed vault authority against derived authority | `.ok true` on each successful-path pair |
| same external | post-copy validation: five role keys against plan.{mint,source,authority,vault}, Token key against fixed Token id; both parsed mints against plan.mint; parsed source authority against plan.authority | `.ok true` on each successful-path pair |
| `AccountMeta.new` | builder: `(sourceKey,false)`, `(vaultKey,false)` | writable=true, signer=false metas |
| `AccountMeta.new_readonly` | builder: `(mintKey,false)`, `(sourceAuthorityKey,true)` | writable=false metas, respective signer flags |
| `solana_sdk_ids.bpf_loader.id` | plan / `supported_program_loader`, no arguments; choose the Token account owner to be this supported loader | successful loader key; its equality with `(a 7).owner` is true, so later loader alternatives are not reached |
| `Pubkey.from_str_const` | the exact fixed legacy Token program literal inside `LEGACY_SPL_TOKEN_PROGRAM_ID`, at its repeated evaluations | the SAME Token key |

Mint/source/vault option fields in this candidate are absent with zero payloads; their `parse_coption_pubkey` calls do not construct an additional key. No System-program builder, Rent read, allocation CPI or fresh-page copy is reached on ExistingSamePage.

## Opaque core observations

| Emitted function | Arguments at selected sites | Required result / row |
|---|---|---|
| `Slice...PartialEqArray.ne` | instruction magic/reserved slices, master magic/format-binding/reserved slices, lane magic/format-binding/reserved slices, page magic and reserved slices | length-sensitive byte inequality, `.ok false` for the selected valid images; CoreArraySliceOps |
| `Slice...PartialEqArray.eq` | no additional successful-path byte test needed beyond the same row's equality projection carried in Fixed10 | exact byte equality when used; CoreArraySliceOps |
| `Option.unwrap_or_default` | lane decoder: `some bL`, DefaultU8 | `.ok bL`; CoreOptionResultCombinators |
| `Result.is_ok_and` | master and lane stored-bump create-address results, corresponding key-equality closure | `.ok true`; CoreOptionResultCombinators and SdkTypeModels |
| `Result.and_then` | single-output result, emitted leaf-digest closure | actual emitted closure result; CoreOptionResultCombinators |
| `Result.is_err` | page canonical-root validation on each retained root's digest-decoder result | `.ok false`; CoreOptionResultCombinators |
| `Result.ok` | not called on this selected deposit branch; included by the inherited Fixed10 predicate | existing CoreOptionResultCombinators contract only |
| `Slice.chunks` on M31 | each nonempty note-hash input at RATE=8 | logical iterator over that SAME input, positive chunk size; CoreSliceIteratorModel |
| `Chunks.next` on M31 | the successive iterators of that hash input | successive chunks of at most 8, then none; CoreSliceIteratorModel |
| `Slice.chunks` on U8 and `Chunks.next` on U8 | no selected deposit call; these declarations enter the master theorem closure through inherited Fixed10 | existing poolChunks10 successful projection only |

Defined array-array comparisons, Slice indexing, arithmetic, Vec operations and tree-parent compression are not additional opaque SDK observations. The per-goal dependency audit identifies which closed or row-relative computation target reaches opaque functions. The closure of a branch-containing helper is not a substitute for this selected-path table.
