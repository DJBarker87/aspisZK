# BORROW-FIX round 128

[`checkpoint_withdraw_keys128`](../lean/refine/AspisCheckpointWithdrawKeys128.lean#L10) is a local source-helper theorem. Its [full statement](BORROW-FIX-ROUND128-20261118-evidence/STATEMENT.md) shows that the byte table returned by the withdrawal witness agrees at indices 0, 11 and 15 with the bytes observed for those three raw account keys. It uses deterministic equality of successful `Pubkey.to_bytes` results and the existing facts that the account constructors preserve keys. It does not establish that those keys are the checkpoint master, mint or token program, nor does it instantiate the endpoint or withdrawal witnesses.

The arguments `pool`, `token`, `loader`, `system`, `nativeLoader`, `registryKey`, `raw`, `bytes`, `master`, `mint` and `tokenBytes` are values. `returned` is the key-byte observation supplied by `checkpoint_withdraw_class125`; `masterRead`, `mintRead` and `tokenRead` are observations of the respective raw keys. No joint satisfier for these observations is established here. Owner item 32 is the adopted call-site rule; item 33 adopts the array rows. Neither is used by this helper.

The focused [compile receipt](BORROW-FIX-ROUND128-20261118-evidence/COMPILES.json) records exit 0, wall time, peak RSS, swap, cap, source revision, source hash, ordered X21 path and axiom audit. It reused the existing X21 overlay and dependencies. The source revision is the merged parent; the new file is identified by its hash. The emitted external constants in the audit are `solana_pubkey.Pubkey` and `solana_pubkey.Pubkey.to_bytes` (SdkTypeModels), `alloc.rc.Rc` and `core.cell.RefCell` (S2TrustedSdkBorrow); the remaining axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Item 31 scope

The requested construction has not been established. The round 123 endpoint and round 125 withdrawal witness must still be instantiated together, with common keys, selected lane, bump, root and images, discharging the round 127 premises. Both `TxClass58` memberships, the `sequence_solvency58` application and a concrete real-shaped joint satisfier remain open. Item 31 remains suspended.

Next: use the returned key-byte equations with actual shared account identities, then apply `checkpoint_selected_images127` to the same endpoint and withdrawal witness before constructing the two transaction classes.

landing check exits 0.

Status: target not yet established.
