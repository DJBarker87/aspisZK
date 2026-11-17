import AspisVaultAmountEffect3
/-! Adopted SPL-LEGACY-EXEC21, verbatim:

For the measured, deployed legacy Tokenkeg program, its successful instructions
have the SPL Token state-transition semantics. In particular, for an existing,
initialized, non-native token account whose token authority is the canonical
Pool PDA (not a multisig or the system/incinerator special owner), a strict
decrease in its amount at a token instruction is a Transfer/TransferChecked or
Burn/BurnChecked from that account. Authority validation succeeds for its
owner or its recorded delegate; for the delegate, the delegated allowance must
cover the amount. For this non-multisig authority, validation requires the
runtime signer privilege. Transfer to a distinct destination of the same mint
subtracts the encoded amount from source and adds it to destination, with
checked arithmetic; self-transfer does not create a strict debit. An error
rolls back that instruction's changes. Token data cannot be changed directly
by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
image must be linked to these semantics at release.

Source reference: solana-program/token, commit
3d53b934b90d5b5d5716553fbcbf63aa20a07c70, program/src/processor.rs:
Transfer/Checked 227-341; MintTo/Checked 521-582; Burn/Checked 586-667;
CloseAccount 671-709 plus Solana delete_account 1041-1045 (resize to zero).
InitializeMint/2 27-80, InitializeAccount/2/3 83-171,
InitializeMultisig/2 173-224, Approve/Checked 344-391, Revoke 395-419,
SetAuthority 423-517, Freeze/Thaw 713-753, SyncNative 757-784,
GetAccountDataSize 789-801, InitializeImmutableOwner 805-813,
AmountToUiAmount 818-833, UiAmountToAmount 837-852.
All 25 legacy wire tags and their domains are enumerated in the Round 3 record.

Keyed facade: the Prop definition lives in AspisVaultAmountEffect3, inside
namespace AspisX2 with the emitted names, above the contracts directory to
avoid read-only X21 re-key overlays shadowing a new contracts directory.
This is a raw successful-instruction projection, not a physical deployment
instance, new axiom, assumed D/W/U equality, custody exclusion or G2 result.
-/
#print AspisContracts.SPL_LEGACY_EXEC21.amountEffect3
#print axioms AspisContracts.SPL_LEGACY_EXEC21.amountEffect3
