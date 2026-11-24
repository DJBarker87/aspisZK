# BORROW-FIX round 75 — checkpoint table observations

Status: target not yet established. Item 31 remains suspended. This is partial work on item 1; the successful checkpoint handler and the composed withdrawal witness are not established. Items 2 and 3 were not reached.

## Adoption and scope

The [joined statement census](../JOIN-STATEMENT-CENSUS-20261118.md:111) lists the exact `AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne` external as “**INSTANCE OF ADOPTED CLASS (D:600; R:3)**”, and quotes its class wording: “The Lean definitions of Array::map, slice/array PartialEq, slice windows, slice first and the RangeFull slice-index operations are the Rust core semantics at the same toolchain, for the instantiations used;”. The round-74 `poolSharedSliceArrayNe74` contract concerns this shared-reference inequality. The two results below do not use that contract.

[Compile receipts](BORROW-FIX-ROUND75-20261118-evidence/COMPILES.json) and [ordered search path](BORROW-FIX-ROUND75-20261118-evidence/LEAN-PATH.txt) record the two focused X21 compiles; pin `25693841f3e`. The source base was `5d03473e0378010d4656ce0762c07fd95ddfac90`. The reused runner printed its older revision marker `21e3612dd6b71828cf6e4c5082d300baaf45f7c2`; it was not updated for these attempts. The source hashes in the receipts match the compiled files. Each attempt used its own eight-GiB, zero-swap scope; no limits were raised. Earlier objects were reused; no manifest replay was run.

## Established local source helpers

`checkpoint_payer75` establishes the emitted payer/System precheck for accounts 10 and 11, under the explicit flags, owner and key equations, SDK id observations and the Pubkey equality row in its statement. These are branch and environment observations, not a demonstration that all observations for a complete run are jointly consistent. `checkpoint_lane_views75` establishes the eight ordered index equations for the lane slice constructed in round 74; its only parameter is the account table. It can supply the index premises of `checkpoint_decoder_roots73`, but the decoder is not applied here. Neither theorem is a source-to-model refinement or a successful handler witness.

Full statements:

`AspisCheckpointPayer75.lean:10`

```lean
theorem checkpoint_payer75 (a : Fin 12 → solana_account_info.AccountInfo)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (system nativeLoader : solana_pubkey.Pubkey)
    (signer : (a 10).is_signer = true) (writable : (a 10).is_writable = true)
    (notExecutable : (a 10).executable = false) (payerOwner : (a 10).owner = system)
    (systemKey : (a 11).key = system) (systemOwner : (a 11).owner = nativeLoader)
    (systemExecutable : (a 11).executable = true)
    (systemSigner : (a 11).is_signer = false) (systemWritable : (a 11).is_writable = false)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader) :
    processor.require_payer_and_system_program (a 10) (a 11) = .ok (.Ok ())
```

`AspisCheckpointLaneViews75.lean:9`

```lean
theorem checkpoint_lane_views75 (a : Fin 12 → solana_account_info.AccountInfo) :
    Slice.index_usize (checkpointLanes74 a) 0#usize = .ok (a 1) ∧
    Slice.index_usize (checkpointLanes74 a) 1#usize = .ok (a 2) ∧
    Slice.index_usize (checkpointLanes74 a) 2#usize = .ok (a 3) ∧
    Slice.index_usize (checkpointLanes74 a) 3#usize = .ok (a 4) ∧
    Slice.index_usize (checkpointLanes74 a) 4#usize = .ok (a 5) ∧
    Slice.index_usize (checkpointLanes74 a) 5#usize = .ok (a 6) ∧
    Slice.index_usize (checkpointLanes74 a) 6#usize = .ok (a 7) ∧
    Slice.index_usize (checkpointLanes74 a) 7#usize = .ok (a 8)
```

The axioms outputs are in the receipts. `solana_pubkey.Pubkey`, its equality and the two SDK id declarations are pinned SDK externals under SdkTypeModels; `alloc.rc.Rc` and `core.cell.RefCell` are pinned externals under S2TrustedSdkBorrow. The remaining axioms are `propext`, `Classical.choice`, and `Quot.sound`. No new axiom is declared.

## Item 31 scope

No item-31 witness is established. `joint_load64` still requires a successful checkpoint run and its stated observations and validity premises. The table's master and lane observations, planning, creation or reuse, writes, and observation compatibility have not been joined. In particular the withdrawal has not been composed with a real checkpoint run over one table. The suspension remains in place.

## Stopping point

Stopped in item 1 after the payer/System precheck and ordered lane views. The next work is to apply `checkpoint_decoder_roots73` to these views under the same table's lane observations, establish master decoding and a successful plan, then account creation or reuse and writes, and apply `checkpoint_run_stored60`. Item 32 adopts runtime row R, and item 33 adopts the array rows. Neither `AtSuccessfulSites26` nor `AtSitesCk59` was derived, and history was not built. No counterexample is claimed.

Status: target not yet established.

landing check exits 0.
