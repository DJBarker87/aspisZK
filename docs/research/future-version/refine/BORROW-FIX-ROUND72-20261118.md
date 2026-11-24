# BORROW-FIX round 72 — expanded checkpoint decoder factoring

Status: target not yet established. Item 31 remains suspended. The consumer is `joint_load64`, followed by `tx_class60_withdrawalV1`; neither receives a new successful execution in this round.

## Established

[`checkpoint_expanded72`](../lean/refine/AspisCheckpointExpanded72.lean:49) is a local source-helper equality. Its complete statement is:

```lean
theorem checkpoint_expanded72 (pool master : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) :
    pair_forest.decode_checkpoint_lanes_box_v1 pool master accounts =
      checkpoint_chain72 pool master accounts
```

`checkpoint_chain72` is defined in the same file: it runs `branch70` at indices and lane IDs 0 through 7, in order, propagates each error, and retains the emitted boxed conversion and `map_err` tail. The equality covers successful and failing inputs. The three parameters select arbitrary values; the theorem has no hypotheses. It establishes neither decoder success nor a source-to-model refinement. Its proof factors the branches by bind associativity and case analysis without unfolding the lane decoder. It does not apply `checkpoint_branch70` or `checkpoint_continue71` to establish eight successful branches.

The final axiom output is in the [receipts](BORROW-FIX-ROUND72-20261118-evidence/COMPILES.json). The logical axioms are `propext`, `Classical.choice`, and `Quot.sound`. The printed Pool externals belong to SdkTypeModels (`Pubkey` and its address, bytes, equality and `as_ref` operations), S2TrustedSdkBorrow (`Rc`, `Ref`, `RefCell`, `try_borrow_data`, `Ref.deref`), CoreArraySliceOps (slice-array `ne`), CoreOptionResultCombinators (`unwrap_or_default`, `is_ok_and`), and the adopted AllocatorABICompilerSourceToELF + TrustedStd class (`Vec.into_boxed_slice`, boxed-array `try_from`). The equality does not invoke contracts for their behaviour. Owner items 32 and 33 adopt row R and the array `each_ref` and `map` rows respectively; neither is used here.

## Item 31 scope

No item-31 witness is established. `joint_load64` is a V1 load-stage theorem conditional on a successful checkpoint run and its observation premises. This round establishes no common account table or deposit-lane image link, and makes no new claim about a withdrawal lane, index, amounts, or later-stage observations.

## Stopping point

Stopped in item 1 after factoring the actual eight expanded branches. Applying `checkpoint_branch70` eight times with indexed reads and compatible observations, joining `checkpoint_box66` and `checkpoint_roots65`, and constructing a source-shaped successful checkpoint run remain open. The boxed conversion retains its allocator-success observation. The emitted `Result.map_err` at the conversion tail still needs its applicable contract or a direct reduction checked when that tail is joined; no missing contract is asserted without that check. Item 2's composed withdrawal witness and item 3's item-32 site derivations and `history65` were not reached. No counterexample is claimed.

The X21 pin is `25693841f3e`. The [ordered search path](BORROW-FIX-ROUND72-20261118-evidence/LEAN-PATH.txt) and [compile receipts](BORROW-FIX-ROUND72-20261118-evidence/COMPILES.json) record seven distinct source attempts in separate eight-GiB, zero-swap scopes. The first six failed elaboration; each following attempt changed the source. The final source-matching attempt exits 0. Earlier round-70 and round-71 objects were reused; no unchanged compile was repeated. No background job remains.

landing check exits 0.

Status: target not yet established.
