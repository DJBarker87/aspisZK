Status: target not yet established

These are source allocation schedules and SBF measurements, not proofs. LF-2 remains an availability obligation. The accounting is for the deployed feature lists, successful instruction paths, and the SDK/runtime versions recorded with the builds. It counts bytes irreversibly consumed by the bump allocator, including old blocks left by reallocations and alignment. It does not count the runtime's account-input region, stack, or a callee's separate heap as caller heap.

The source pin is R2I-B head d634ff96a62d499a5d9553e1fef4983efbc4b9ef. The crates are identical to 677d4b17d78c19f2841d8f564bea8f485e5591d4. The Pool changes from that base only at the verifier CPI/return boundary and in tests (`results/base-to-head.diff`). The supplied LLBC is f75314f33946a170d44430cc4575102a6a034b53. Its sole production delta to this head is removal of the verifier output's 792-byte `to_vec`; see `results/r2ib.diff`. No new emission was made for d634.

`results/graph/` records the LLBC closure from the entry, including an over-approximation over implementations of each trait method. This is essential: a graph of direct `Fun` calls alone misses Pool dispatch, CPI methods, and closures. Every opaque SDK/boundary leaf was expanded against the source below. `source-candidates.tsv` retains syntax candidates, including inactive cfg arms and nonallocating clones; it is not itself the size inventory. `inventory.tsv` supplies the classification, size formula, source location and LLBC path. No allocation-failure behavior is added to Lean.

For layout `(s,a)`, the next consumed offset is `ceil((offset+s)/a)*a` because the heap top is aligned and allocation proceeds downward. Deallocation does nothing; default `GlobalAlloc::realloc` calls alloc and copies. A vector capacity increase therefore consumes the new capacity in addition to all old capacities. Nominal headroom is limit minus consumed offset. Eight bytes at the bottom hold the allocator cursor; usable headroom is eight bytes smaller. This convention agrees with R2G and Stream C.

## Verifier

A successful settlement has exactly seven distinct accounts. The SDK entrypoint allocates a `Vec<AccountInfo>` of `48*n` bytes and two Rc/RefCell blocks of 32 and 40 bytes per unique account: `48*n+72*u`, hence 840. AccountInfo clone increases Rc counts and allocates nothing.

The owned snapshot at `r1_pool_adapter_owned.rs:29-34`, called seven times from `stage2:640-647`, admits only decoder lengths. Maximum copies, in order, are `[55815+688,384,192,768,256,320,1768]`, sum 60,191. The 55,815-byte packed proof is fixed by `one_tx::format::PROOF_BYTES`; v2 registry/entry lengths give the maximum. Arbitrarily large account data is not copied.

Authentication and statement reconstruction allocate these flat boxes once each: master 304, checkpoint 176, lane 720, live snapshot 752, candidate afterstate 680, common statement 1,576, terminal statement enum 1,792. Both payment variants have the same enum layout. Their alignment is eight. This totals 6,000 layout bytes; the first box adds one alignment byte after the snapshots.

`stage2_owned -> verify_unobserved -> verify_hooked` then allocates:

| Call path suffix / source | Layout bytes | Multiplicity / reason |
|---|---:|---|
| `prepare_packed`, one_tx.rs:977 | 14,759 | `7015+16*426+29*32`; semantic expansion and y1 |
| `r1_semantic::public_transcript -> Public::public_bytes`, pair_forest_semantic_terminal.rs:2217-2245 | 4,088 | capacities `8+16+32+64+128+256+512+1024+2048`; every old block survives growth |
| `r1_semantic::claims`, r1_semantic.rs:44-48 | 1,392 | `3*29*16`, exact reserve; into_boxed_slice/array conversion retains the block |
| `terminal_qm31 -> composition_parts -> Selectors::boxed_at_point`, pair_forest_copy_terminal.rs:169-170 | 1,280 | `(64+16)*16` |
| `evaluate_with_selectors`, same file:965 | 1,648 | `103*16`, deployed selector tensor scratch |
| `Prepared::new -> second_alpha`, verifier.rs:81 | 256 | capacity `32+224`; no growth |
| `Prepared::new`, verifier.rs:101 | 588 | flat Prepared box, alignment four |
| `QueryGeometry::for_range`, verifier.rs:191-214 | 1,848 | `22*4+4*(22*5*4)` for line_z, flat, prefix, inverse, grouped inverse |
| `fold_sums -> coefficients`, one_tx.rs:165-167 | 3,872 | `22*(6+4+1)*16` |
| `fold_sums -> base_lanes_tight`, one_tx.rs:484,492 | 4,992 | `26*16*8+26*4*16` |
| `final_sumcheck_checks -> Weights::new -> box_from_parts`, weights.rs:203 | 2,116 | `16*(5*5*4+3*10+2)+4` |

The public serialization contains fixed 20-node frontiers and fixed-width fields. Transfer and withdrawal lengths both remain below 2,048; branches only omit fixed fields. It starts with push into an empty byte Vec, and all earlier growth capacities above are counted. No String/format allocation occurs on a successful verifier path.

Deduplication does not introduce a variable allocation here. `merged_keys` returns `[u64;22]`; `merged_tree` has fixed arrays for 22 indices and 22 digests. The initial distinct count is in 1..22, and the folded distinct count is in 1..initial, because there are exactly 22 transcript queries and folded indices are query/4. Tree traversal reduces that count in place. Proof node slots are fixed `[296,296,254]*32` bytes within the borrowed proof. Thus every distinct count has the same heap schedule. No collect used by the prover-side packing functions is reachable at these features.

All layout bytes total 103,870, with six alignment bytes: **103,876 of 262,144**, nominal headroom **158,268** (usable 158,260). The complete ordered schedule is in `results/bound-layouts.tsv`; it exactly matches the successful transfer and withdrawal allocation traces. `emit_result:1007` in f753 allocated 792 additional bytes, removed by R2I-B; d634 returns the fixed array and the setter allocates nothing.

Checkpoint close has exactly two account infos. Its seed is a borrowed UTF-8 slice, at most 32 bytes; the seed hash and data zeroing use no heap on SBF. Maximum is the SDK entry's **240 bytes**, nominal headroom **261,904**. Checkpoint data size does not drive allocation. No task wallet was used to exercise it; LiteSVM public fixtures supply synthetic signing flags with signature verification disabled.

## Pool and SDK expansion

A successful initialize has 14 unique accounts; checkpoint 12; deposit at most 11; settlement at most 18 (withdrawal plus page rollover). `require_exact_account_count` and `require_unique_accounts` prevent arbitrary extra accounts on a successful path. Input account data is borrowed except for the listed post-CPI copies. Legacy token parsers require exact 165-byte account images; creation requests specify fixed lengths. The payer's arbitrarily large data is never copied; only its owner is returned across initialize's CPI boundary.

SDK `Instruction::new_with_bincode` serializes into an exactly sized byte Vec. Each AccountMeta is 34 bytes. `solana-cpi:308` clones both instruction vectors before constructing StableInstruction; the stable wrapper moves them without another allocation. The caller's instructions, their clones and seed Strings are all counted. Rc clones of the stack arrays of AccountInfo allocate nothing. Seed arrays are stack slices; PDA derivation/hashv are SBF syscalls, no heap allocations.

Let `I(m,b)=2*(34*m+b)`: instruction metas/data plus invoke's clone. A zero-balance PDA creation consumes `I(2,52)=240`. A positive, underfunded PDA takes Transfer, Allocate, Assign, consuming `I(2,12)+I(1,12)+I(1,36)=392`. A fully prefunded one omits Transfer and consumes 232; an already precreated program account needs none. Copies of newly created data are additional. These branch costs do not depend on the lamport amount or bump-search count. All layouts in these operations align to one, so maximizing each branch independently maximizes the sum.

For a marker with seed length s, the WithSeed constructors also allocate a seed String. CreateAccountWithSeed consumes `102+s+(92+s)+102+(92+s)+208 = 596+3*s = 692 at s=32`. AllocateWithSeed serializes `84+s`, AssignWithSeed `76+s`, each with two metas and its cloned vector, plus its own seed String. The maximum positive-underfunded path is `160 + (136+s+2*(84+s)) + (136+s+2*(76+s)) + 208 = 960+6*s = 1152`. The deployed B1 marker packs exactly 32 seed bytes, so s=32. The ordered layouts, rather than subtraction between aligned totals, are used for final bounds.

`account_write.rs:73,100,105,128,153,182,187` copy only the accounts their callers read: newly created master 384; lane 768; checkpoint 192; history page 8,256; marker 208; token source/destination 165 each. There is no whole-payer copy. The runtime's successful System allocate/create establishes each copied new length. `get_return_data` (solana-cpi:375-395) has a 1,024-byte stack buffer and allocates a Vec of returned length: 792 on successful settlement. An oversized return is a rejected path, not part of these schedules. Box conversions of exact-capacity vectors reuse storage.

| Handler | Worst source schedule | Bound | Nominal headroom |
|---|---|---:|---:|
| initialize | entry 1,680 + initialization box 200 + master 304 + master image 384 + image pointer Vec 64 + eight `(lane 720 + image 768)` + nine PDA creations/copies `(9*392 +384+8*768)` + vault creation 392 + InitializeAccount3 `(33+68)*2+165` | **25,351** | **7,417** |
| checkpoint | entry 1,440 + master 304 + eight lane states 5,760 + maximum creation 392 + returned checkpoint image 192 | **8,088** | **24,680** |
| deposit | entry 1,320 + master 304 + note commitment vector 72 + two lane boxes 1,440 + image 768 + token instruction 146 + page creation 392 + page copy 8,256 + token instruction clone 146 + two token copies 330 | **13,174** | **19,594** |
| settlement | entry 2,160; request/master/checkpoint/lane boxes `312+304+176+720`; withdrawal instruction 146; marker maximum 1,152; request bytes 320; 7 metas and clone 476; request clone 320; returned bytes 792; decoded result box 784; common/statement `1576+1792`; next lane/image `720+768`; final result image 792; token instruction clone/copies `146+330`; alignment four | **13,788** | **18,980** |

The settlement page must already be a correctly sized, program-owned zero page at genesis/rollover; it is not created by settlement, so no extra 8,256-byte CPI copy occurs there. The deposit branch does create a page when needed. All four schedules are mutually exclusive; do not add them together. All successful path loops that allocate are fixed-size (eight lanes, 20 frontier nodes, 22 queries). `results/bounds.tsv` separates layout bytes from alignment.

This source accounting places all successful shapes below their allocator lengths. It is an informal engineering bound, conditional on the pinned SBF compiler/SDK/runtime behavior at the named boundaries; it is not a Lean heap bound or a source-to-model proof. It does not establish the total cost of arbitrary rejected inputs, transaction-wide nested allocation, or compute availability.
