# BORROW-FIX round 73 — eight checkpoint branches and roots

Status: target not yet established. Item 31 remains suspended. These are local emitted-source helper results, not a successful checkpoint handler execution or a source-to-model security theorem. The full statements, with every binder and hypothesis, are in [STATEMENTS.md](BORROW-FIX-ROUND73-20261118-evidence/STATEMENTS.md).

## Established

- [`spec_returns73`](../lean/refine/AspisCheckpointEight73.lean:15) converts a total Aeneas result specification to a successful return with its postcondition. Its sole hypothesis is that specification; it is a generic local result.
- [`checkpoint_eight73`](../lean/refine/AspisCheckpointEight73.lean:24) applies `checkpoint_branch70` to the eight actual ordered branches and rewrites `checkpoint_chain72` to the boxed-conversion tail. The resulting vector contains precisely the eight supplied lane states in order. It does not assert that the tail succeeds. The proof never unfolds the lane decoder.
- [`checkpoint_tail73`](../lean/refine/AspisCheckpointTail73.lean:10) joins `checkpoint_box66` to the emitted tail: on eight elements and a successful allocator observation, the box conversion returns the same elements and the emitted `map_err` returns the successful array. `map_err` reduces directly on this success branch; it needs no additional external contract here.
- [`checkpoint_decoder73`](../lean/refine/AspisCheckpointDecoder73.lean:14) joins those results with `checkpoint_expanded72`: the emitted decoder returns the ordered eight-state array. [`checkpoint_decoder_roots73`](../lean/refine/AspisCheckpointDecoderRoots73.lean:14) additionally applies `checkpoint_roots65` to that same returned array, obtaining `each_ref` and the ordered tree roots. This uses the item-33 adopted array rows.

For each lane, the hypotheses are the round-67 positive bounded index, canonical root and nodes, frontier shape and empty-root identity; the round-70 indexed account read, account metadata, borrow and guard-read observations, PDA observation, and lane image. Common hypotheses are `Fixed10`, the nonzero master bytes and its `to_bytes` observation. The eight trees and bumps are arbitrary subject to those explicit conditions. The decoder theorem additionally takes the two adopted AllocatorABICompilerSourceToELF + TrustedStd contracts and the allocator-success observation `boxSuccess` for vectors with those eight elements. The roots theorem takes the adopted item-33 `arrayEachRef59` and `arrayMapPool59` contracts. These hypotheses are not shown jointly inhabited by one twelve-account table. The generic result specification in `spec_returns73` is a premise of a generic logic helper; it is not a checkpoint witness premise.

The accepted axiom outputs appear in [COMPILES.json](BORROW-FIX-ROUND73-20261118-evidence/COMPILES.json). The logical axioms are `propext`, `Classical.choice`, and `Quot.sound`. The printed emitted constants map as follows: `Pubkey` and create/find/new/to_bytes/eq/as_ref to SdkTypeModels; `Rc`, `Ref`, `RefCell`, `try_borrow_data`, and `Ref.deref` to S2TrustedSdkBorrow; slice-array eq/ne and array each_ref/map to CoreArraySliceOps; option/result operations to CoreOptionResultCombinators; slice chunks, Chunks and next to CoreSliceIteratorModel; account-meta constructors to SdkInstructionBuilders; boxed-array try_from and Vec.into_boxed_slice to AllocatorABICompilerSourceToELF + TrustedStd. No new axiom is introduced.

## Item 31 scope

No item-31 witness is established. `joint_load64` is V1 and remains conditional on a successful checkpoint run, its account/image and `ObsLoad19` observations, and the other stated validity premises. The composed later withdrawal stages, a single account table, and the deposit-lane image link are not proved here. No new withdrawal lane, index, amount, or later-stage observation scope is claimed.

## Stopping point

Stopped in item 1 after the decoder and roots join. The concrete twelve-account checkpoint run, compatible indexed reads and SDK observations, planning and successful checkpoint writes remain to be constructed. In particular the source handler still calls instruction decoding, uniqueness and payer checks, master decoding, checkpoint planning, fresh-PDA preparation, account creation or reuse, zeroed-length checking, and writes; their successful composition has not been established here. The emitted `map_err` success branch is defined, and no missing contract for it was found. No claim is made that all remaining handler externals have contracts. Item 2 and item 3 were not reached. Item 32 adopts row R; no derivation from it is made here. No counterexample is claimed.

X21 pin `25693841f3e`; [ordered search path](BORROW-FIX-ROUND73-20261118-evidence/LEAN-PATH.txt), [compile receipts](BORROW-FIX-ROUND73-20261118-evidence/COMPILES.json). All four final source-matching compiles exit 0 in separate eight-GiB, zero-swap scopes, reusing earlier objects. Failed elaboration attempts are retained in the ledger. Attempt `BFIX73-eight-07` accidentally repeated the unchanged failed source from attempt 06 after a local edit script failed; it provides no new proof evidence. Raw logs remain in the lane's host receipt directory. No background job remains.

landing check exits 0.

Status: target not yet established.
