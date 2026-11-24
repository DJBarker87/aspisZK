# BORROW-FIX round 110

[withdraw_entry_from_checkpoint110](../lean/refine/AspisWithdrawEntryPreprocess110.lean#L12) is a local physical-state helper. Its full quantified statement is in the source. For two threaded transactions it identifies an indexed withdrawal entry cell with the checkpoint transaction's after-state data at the same key. It uses the withdrawal's sole-root transaction threading and runtime preprocessing to exclude a nonce data change at a Pool-owned account. It does not construct either transaction, the withdrawal observations, or a withdrawal witness.

The hypotheses are: `system`, `pool`, the two transactions, root, cells, accounts, index and account select the invocation and physical state; `preprocess` is the runtime fee/nonce preprocessing contract; `different` distinguishes the Pool from System; `rootEnumeration`, `soleRoot` and `threading` are the withdrawal transaction assembly; `transactions` threads the two transaction endpoints; `owner` identifies the entry account as Pool-owned; `entry` is the adopted runtime input-deserialization observation; and `index` locates the account in that invocation. These facts do not by themselves prove joint satisfiability. The separate cells for the two invocations avoid assuming a shared mutable cell.

The [receipt](BORROW-FIX-ROUND110-20261118-evidence/COMPILES.json) records the focused X21 compile. The logical axioms are `propext`, `Classical.choice` and `Quot.sound`; `solana_pubkey.Pubkey` is SdkTypeModels, `alloc.rc.Rc` and `core.cell.RefCell` are S2TrustedSdkBorrow, and `solana_sdk_ids.system_program.id` is SdkConstant. The path-list hash identifies the committed X21 path list. No unchanged compile was repeated. Item 32 adopts row R; item 33 adopts the Array each_ref and map rows used by the checkpoint construction.

The result must still be instantiated at both planned images from `checkpoint_run_endpoint109`, and connected to the round-60 withdrawal images, lane and anchor bridges, and the withdrawal's actual entry observations. The checkpoint and withdrawal classes must then be assembled and `sequence_solvency58` applied. A joint-satisfiability audit remains open; the helper does not establish that the checkpoint write observations and withdrawal observations coexist. Item 31 remains suspended: no composed withdrawal witness has been established.

landing check exits 0.

Status: target not yet established.
