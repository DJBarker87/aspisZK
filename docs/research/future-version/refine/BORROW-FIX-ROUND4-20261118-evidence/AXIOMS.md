# Round 4 executed axioms audit

Exact stdout is in COMPILES.json. There is **no final solvency theorem**:
Layer2Statement4 is a Prop-valued definition, not a theorem proof. Its axioms
report certifies that this proposed statement contains no emitted function;
it does not certify that its premises are satisfiable or that it is true.

Layer2Statement4: propext, Classical.choice, Quot.sound, and these emitted TYPE
constants only:

| Type | Trust row / X21 declaration |
|---|---|
| solana_pubkey.Pubkey | SdkTypeModels; AspisShared/TypesExternal.lean:27 |
| alloc.rc.Rc | S2TrustedSdkBorrow; AspisX2/TypesExternal.lean:64 |
| core.cell.RefCell | S2TrustedSdkBorrow; AspisX2/TypesExternal.lean:29 |

Rc/RefCell enter only through AccountInfo in the old Execution21 carrier.
Their functions do not enter the physical statement. No copies are read.

ChangingTransfer4, changing_transfer_requires_distinct4,
changing_witness_requires_two_keys4, singleton_carrier_stop4 each print:
propext, Classical.choice, Quot.sound, solana_pubkey.Pubkey. There are no
emitted function constants and no other external type constants in these
four audits. No new axiom, sorryAx, ofReduceBool or native_decide occurs.

The singleton theorem has its singleton equation as an explicit diagnostic
hypothesis. It does NOT prove that actual Pubkeys are singleton, or prove
unconditionally that ChangingTransfer4 is false. The type-interface finding
is the absence of a proof of key cardinality from the permitted declarations,
not a kernel-checked impossibility theorem for all possible extensions.
